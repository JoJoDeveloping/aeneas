import Iris.Instances.Lib.Token
import Proofs.MiniRust.Iris.ITreeBase
import Proofs.MiniRust.Iris.ParConcGhost

/-!
# MiniRust Custom Concurrency Effect, Operational `EHandler`, Logical `IHandler`, & Adequacy

Implements MiniRust's native multi-threaded concurrency semantics directly on top of
`IrisITree.Core` (without HeapLang `concE`):

1. **Effect (`miniRustConcE M`)**: `yield`, `block`, `spawn`, `join`, `lockCreate`,
   `lockAcquire`, `lockRelease`, `finishBottomFrame`.
2. **Operational State & `EHandler` (`MiniRustConcState`, `miniRustConcEH`)**:
   faithfully mirrors `SchedulerPool.handleConcReq` and `Machine.step` scheduling,
   asserting `req.tid = (s.curr : Int)` in every operational transition.
3. **Mask-native Logical Handler (`miniRustConcH`) & `EHandlerAdequate` (`miniRustConcEH_adequate`)**:
   uses `ParkTag` (`normal`, `fromJoin`, `fromLock`) so parked threads keep fixed modal
   predicates across waking, linked to `ThreadStatusGS` and `ParLockGS`.
4. **High-level invariants & `WPi` rules**: `join_inv`, `join_handle`, `finish_oblig`,
   `par_lock_claim_woken`, and `wpi_conc_*` rules for every concurrency primitive.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.ITree (ITreeF Effect Subeffect)
open Specr MiniRust

/-! ## 1. MiniRust Concurrency Effect (`miniRustConcE`) -/

section ConcEffect

/-- Return value of `MiniRustConcReq.spawn`, distinguishing parent and newly spawned child. -/
inductive SpawnResult : Type where
  | parent (tid : ThreadId)
  | child (tid : ThreadId)
  deriving Repr, BEq, DecidableEq

/-- Native MiniRust concurrency requests emitted by a thread running with identifier `tid`. -/
inductive MiniRustConcReq (M : Type) [Memory M] : Type where
  | yield (tid : ThreadId)
  | block (tid : ThreadId) (st : ThreadState)
  | spawn (tid : ThreadId)
  | join (tid : ThreadId) (target : ThreadId)
  | lockCreate (tid : ThreadId)
  | lockAcquire (tid : ThreadId) (lockId : LockId)
  | lockRelease (tid : ThreadId) (lockId : LockId)
  | finishBottomFrame (tid : ThreadId)

/-- Extract the emitting thread's identifier from a `MiniRustConcReq`. -/
def MiniRustConcReq.tid {M : Type} [Memory M] : MiniRustConcReq M → ThreadId
  | .yield tid => tid
  | .block tid _ => tid
  | .spawn tid => tid
  | .join tid _ => tid
  | .lockCreate tid => tid
  | .lockAcquire tid _ => tid
  | .lockRelease tid _ => tid
  | .finishBottomFrame tid => tid

/-- Response type for each `MiniRustConcReq`. -/
@[reducible]
def MiniRustConcResp {M : Type} [Memory M] : MiniRustConcReq M → Type
  | .yield _ => Unit
  | .block _ _ => Option Unit
  | .spawn _ => SpawnResult
  | .join _ _ => Except TerminationInfo Bool
  | .lockCreate _ => LockId
  | .lockAcquire _ _ => Except TerminationInfo Bool
  | .lockRelease _ _ => Except TerminationInfo Unit
  | .finishBottomFrame _ => Except TerminationInfo (Option Unit)

/-- Custom MiniRust concurrency `ITree.Effect.{0}`. -/
@[implicit_reducible]
def miniRustConcE (M : Type) [Memory M] : ITree.Effect.{0} where
  I := MiniRustConcReq M
  O := MiniRustConcResp

unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) where
  |- (@miniRustConcE M inst).O (.yield tid) ≟ Unit
unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) (st : ThreadState) where
  |- (@miniRustConcE M inst).O (.block tid st) ≟ Option Unit
unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) where
  |- (@miniRustConcE M inst).O (.spawn tid) ≟ SpawnResult
unif_hint (M : Type) (inst : Memory M) (tid target : ThreadId) where
  |- (@miniRustConcE M inst).O (.join tid target) ≟ Except TerminationInfo Bool
unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) where
  |- (@miniRustConcE M inst).O (.lockCreate tid) ≟ LockId
unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) (lockId : LockId) where
  |- (@miniRustConcE M inst).O (.lockAcquire tid lockId) ≟ Except TerminationInfo Bool
unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) (lockId : LockId) where
  |- (@miniRustConcE M inst).O (.lockRelease tid lockId) ≟ Except TerminationInfo Unit
unif_hint (M : Type) (inst : Memory M) (tid : ThreadId) where
  |- (@miniRustConcE M inst).O (.finishBottomFrame tid) ≟ Except TerminationInfo (Option Unit)

end ConcEffect

/-! ## 2. Operational Concurrency State & `EHandler` (`MiniRustConcState`, `miniRustConcEH`) -/

section ConcOperational

/-- Operational state of the MiniRust concurrency handler: active thread index `curr`,
thread pool storing `(ThreadState, Option T)` (with `none` at `curr` and terminated slots),
and system lock states `locks`. -/
structure MiniRustConcState (M : Type) [Memory M] (T : Type) where
  curr : Nat
  pool : List (ThreadState × Option T)
  locks : List LockState
  curr_in_pool : curr < pool.length
  curr_is_none : (pool[curr]).2 = none
  curr_is_enabled : (pool[curr]).1 = .Enabled

/-- Initial single-thread concurrency state (thread `0` running, no locks). -/
def MiniRustConcState.init {M : Type} [Memory M] {T : Type} : MiniRustConcState M T where
  curr := 0
  pool := [(.Enabled, none)]
  locks := []
  curr_in_pool := Nat.zero_lt_one
  curr_is_none := rfl
  curr_is_enabled := rfl

/-- Wake all pool entries blocked on joining `finished`, preserving their parked continuations. -/
def wakeJoinersPool {T : Type} (finished : ThreadId) :
    List (ThreadState × Option T) → List (ThreadState × Option T)
  | [] => []
  | (st, t) :: rest =>
    (if st == .BlockedOnJoin finished then .Enabled else st, t) :: wakeJoinersPool finished rest

@[simp] theorem wakeJoinersPool_length {T : Type} (finished : ThreadId) :
    ∀ (l : List (ThreadState × Option T)),
      (wakeJoinersPool finished l).length = l.length
  | [] => rfl
  | (_, _) :: rest => by
    simp only [wakeJoinersPool, List.length_cons, wakeJoinersPool_length finished rest]

theorem wakeJoinersPool_getElem {T : Type} (finished : ThreadId) :
    ∀ (l : List (ThreadState × Option T)) (i : Nat) (hi : i < l.length),
      (wakeJoinersPool finished l)[i]'(by rw [wakeJoinersPool_length]; exact hi) =
        (if (l[i]'hi).1 == .BlockedOnJoin finished then .Enabled else (l[i]'hi).1, (l[i]'hi).2)
  | [], _, hi => by cases hi
  | (_, _) :: _, 0, _ => rfl
  | (_, _) :: rest, i + 1, hi => by
    exact wakeJoinersPool_getElem finished rest i (Nat.lt_of_succ_lt_succ hi)

/-- Project a MiniRust `ThreadState` to the coarse two-state ghost `ThreadStatus`. -/
def stateToStatus (st : ThreadState) : ThreadStatus :=
  if st == .Terminated then .Terminated else .Running

@[simp] theorem stateToStatus_enabled : stateToStatus .Enabled = .Running := rfl
@[simp] theorem stateToStatus_blockedOnJoin (t : ThreadId) :
    stateToStatus (.BlockedOnJoin t) = .Running := rfl
@[simp] theorem stateToStatus_blockedOnLock (l : LockId) :
    stateToStatus (.BlockedOnLock l) = .Running := rfl
@[simp] theorem stateToStatus_terminated : stateToStatus .Terminated = .Terminated := rfl

/-- Project every thread slot in `pool` to its coarse ghost `ThreadStatus`. -/
def poolStatuses {T : Type} (pool : List (ThreadState × Option T)) : List ThreadStatus :=
  pool.map (fun p => stateToStatus p.1)

@[simp] theorem poolStatuses_length {T : Type} (pool : List (ThreadState × Option T)) :
    (poolStatuses pool).length = pool.length := by
  simp [poolStatuses]

private theorem threadState_beq_iff (a b : ThreadState) : (a == b) = true ↔ a = b := by
  cases a with
  | Enabled =>
    cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | BlockedOnJoin x =>
    cases b with
    | BlockedOnJoin y =>
      change (x == y) = true ↔ ThreadState.BlockedOnJoin x = ThreadState.BlockedOnJoin y
      rw [beq_iff_eq]
      exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | BlockedOnLock x =>
    cases b with
    | BlockedOnLock y =>
      change (x == y) = true ↔ ThreadState.BlockedOnLock x = ThreadState.BlockedOnLock y
      rw [beq_iff_eq]
      exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | Terminated =>
    cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

theorem poolStatuses_push_enabled {T : Type} (pool : List (ThreadState × Option T)) (opt : Option T) :
    poolStatuses (pool ++ [(.Enabled, opt)]) = poolStatuses pool ++ [.Running] := by
  simp only [poolStatuses, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem poolStatuses_set {T : Type} (pool : List (ThreadState × Option T))
    (i : Nat) (st : ThreadState) (opt : Option T) :
    poolStatuses (pool.set i (st, opt)) = (poolStatuses pool).set i (stateToStatus st) := by
  simp [poolStatuses, List.map_set]

theorem poolStatuses_wakeJoiners {T : Type} (finished : ThreadId) :
    ∀ (pool : List (ThreadState × Option T)),
      poolStatuses (wakeJoinersPool finished pool) = poolStatuses pool
  | [] => rfl
  | (st, t) :: rest => by
    unfold wakeJoinersPool poolStatuses
    simp only [List.map_cons]
    congr 1
    · by_cases h : (st == .BlockedOnJoin finished) = true
      · have hst : st = .BlockedOnJoin finished := (threadState_beq_iff _ _).mp h
        subst hst
        simp only [h, ↓reduceIte]
        rfl
      · simp [h]
    · exact poolStatuses_wakeJoiners finished rest

/-- Operational `EHandler` for `miniRustConcE M`, faithfully matching `SchedulerPool.handleConcReq`
and `Machine.step` nondeterministic thread scheduling. Every request asserts `req.tid = (s.curr : Int)`. -/
def miniRustConcEH (M : Type) [Memory M] {GE : ITree.Effect.{0}} {GR : Type} :
    ITree.Exec.EHandler (miniRustConcE M) GE GR (MiniRustConcState M (ITree.ITree GE GR)) where
  handle req s k p :=
    match req with
    | .yield tid =>
      tid = (s.curr : Int) ∧
      let pool' := s.pool.set s.curr (.Enabled, some (k ()))
      ∃ (i : Nat) (t' : ITree.ITree GE GR) (hi : i < pool'.length),
        pool'[i] = (.Enabled, some t') ∧
        p t' {
          curr := i
          pool := pool'.set i (.Enabled, none)
          locks := s.locks
          curr_in_pool := by simpa [List.length_set] using hi
          curr_is_none := by simp [List.getElem_set_self]
          curr_is_enabled := by simp [List.getElem_set_self]
        }
    | .block tid st =>
      tid = (s.curr : Int) ∧
      let pool' := s.pool.set s.curr (st, some (k (some ())))
      (∃ (i : Nat) (t' : ITree.ITree GE GR) (hi : i < pool'.length),
        pool'[i] = (.Enabled, some t') ∧
        p t' {
          curr := i
          pool := pool'.set i (.Enabled, none)
          locks := s.locks
          curr_in_pool := by simpa [List.length_set] using hi
          curr_is_none := by simp [List.getElem_set_self]
          curr_is_enabled := by simp [List.getElem_set_self]
        }) ∨
      ((∀ (i : Nat) (hi : i < pool'.length), (pool'[i]).1 ≠ .Enabled) ∧ p (k none) s)
    | .spawn tid =>
      tid = (s.curr : Int) ∧
      let newTid : ThreadId := (s.pool.length : Int)
      p (k (.parent newTid)) {
        curr := s.curr
        pool := s.pool ++ [(.Enabled, some (k (.child newTid)))]
        locks := s.locks
        curr_in_pool := by have := s.curr_in_pool; simp; omega
        curr_is_none := by
          rw [List.getElem_append_left s.curr_in_pool]
          exact s.curr_is_none
        curr_is_enabled := by
          rw [List.getElem_append_left s.curr_in_pool]
          exact s.curr_is_enabled
      }
    | .join tid target =>
      tid = (s.curr : Int) ∧
      match SpecList.get? s.pool target with
      | none => p (k (.error (.Ub "`Join` intrinsic: join non existing thread"))) s
      | some (st, _) =>
        match st with
        | .Terminated => p (k (.ok true)) s
        | _ => p (k (.ok false)) s
    | .lockCreate tid =>
      tid = (s.curr : Int) ∧
      p (k (s.locks.length : Int)) { s with locks := s.locks ++ [.Unlocked] }
    | .lockAcquire tid lockId =>
      tid = (s.curr : Int) ∧
      match SpecList.get? s.locks lockId with
      | none => p (k (.error (.Ub "acquiring non-existing lock"))) s
      | some .Unlocked =>
        p (k (.ok true)) { s with locks := s.locks.set lockId.toNat (.LockedBy tid) }
      | some (.LockedBy _) =>
        p (k (.ok false)) s
    | .lockRelease tid lockId =>
      tid = (s.curr : Int) ∧
      match SpecList.get? s.locks lockId with
      | none => p (k (.error (.Ub "releasing non-existing lock"))) s
      | some .Unlocked => p (k (.error (.Ub "releasing non-acquired lock"))) s
      | some (.LockedBy owner) =>
        if owner != tid then
          p (k (.error (.Ub "releasing non-acquired lock"))) s
        else if s.pool.any (fun slot => slot.1 == .BlockedOnLock lockId) then
          ∃ (acq : Nat) (hacq : acq < s.pool.length)
            (hblk : (s.pool[acq]).1 = .BlockedOnLock lockId),
            p (k (.ok ())) {
              curr := s.curr
              pool := s.pool.set acq (.Enabled, (s.pool[acq]).2)
              locks := s.locks.set lockId.toNat (.LockedBy (acq : Int))
              curr_in_pool := by simpa [List.length_set] using s.curr_in_pool
              curr_is_none := by
                have hne : acq ≠ s.curr := by
                  intro heq; subst heq; rw [s.curr_is_enabled] at hblk; cases hblk
                rw [List.getElem_set_ne hne]; exact s.curr_is_none
              curr_is_enabled := by
                have hne : acq ≠ s.curr := by
                  intro heq; subst heq; rw [s.curr_is_enabled] at hblk; cases hblk
                rw [List.getElem_set_ne hne]; exact s.curr_is_enabled
            }
        else
          p (k (.ok ())) { s with locks := s.locks.set lockId.toNat .Unlocked }
    | .finishBottomFrame tid =>
      tid = (s.curr : Int) ∧
      if tid == 0 then
        p (k (.error (.Ub "the start function must not return"))) s
      else
        let pool1 := s.pool.set s.curr (.Terminated, none)
        let pool_wake := wakeJoinersPool tid pool1
        (∃ (i : Nat) (t' : ITree.ITree GE GR) (hi : i < pool_wake.length),
          pool_wake[i] = (.Enabled, some t') ∧
          p t' {
            curr := i
            pool := pool_wake.set i (.Enabled, none)
            locks := s.locks
            curr_in_pool := by simpa [List.length_set] using hi
            curr_is_none := by simp [List.getElem_set_self]
            curr_is_enabled := by simp [List.getElem_set_self]
          }) ∨
        ((∀ (i : Nat) (hi : i < pool_wake.length), (pool_wake[i]).1 ≠ .Enabled) ∧ p (k (.ok none)) s)
  handle_mono := by
    intro req s k p q h hpq
    cases req with
    | yield tid =>
      rcases h with ⟨hcurr, i, t', hi, hget, hp⟩
      exact ⟨hcurr, i, t', hi, hget, hpq _ _ hp⟩
    | block tid st =>
      rcases h with ⟨hcurr, ⟨i, t', hi, hget, hp⟩ | ⟨hdead, hp⟩⟩
      · exact ⟨hcurr, Or.inl ⟨i, t', hi, hget, hpq _ _ hp⟩⟩
      · exact ⟨hcurr, Or.inr ⟨hdead, hpq _ _ hp⟩⟩
    | spawn tid =>
      rcases h with ⟨hcurr, hp⟩
      exact ⟨hcurr, hpq _ _ hp⟩
    | join tid target =>
      rcases h with ⟨hcurr, hbody⟩
      refine ⟨hcurr, ?_⟩
      cases hget : SpecList.get? s.pool target with
      | none => rw [hget] at hbody; exact hpq _ _ hbody
      | some slot =>
        rw [hget] at hbody
        rcases slot with ⟨st, opt⟩
        cases st <;> exact hpq _ _ hbody
    | lockCreate tid =>
      rcases h with ⟨hcurr, hp⟩
      exact ⟨hcurr, hpq _ _ hp⟩
    | lockAcquire tid lockId =>
      rcases h with ⟨hcurr, hbody⟩
      refine ⟨hcurr, ?_⟩
      cases hget : SpecList.get? s.locks lockId with
      | none => rw [hget] at hbody; exact hpq _ _ hbody
      | some lk =>
        rw [hget] at hbody
        cases lk <;> exact hpq _ _ hbody
    | lockRelease tid lockId =>
      rcases h with ⟨hcurr, hbody⟩
      refine ⟨hcurr, ?_⟩
      cases hget : SpecList.get? s.locks lockId with
      | none => rw [hget] at hbody; exact hpq _ _ hbody
      | some lk =>
        rw [hget] at hbody
        cases lk with
        | Unlocked => exact hpq _ _ hbody
        | LockedBy owner =>
          dsimp only at hbody ⊢
          by_cases hne : (owner != tid) = true
          · simp only [hne] at hbody ⊢
            exact hpq _ _ hbody
          · simp only [hne] at hbody ⊢
            by_cases hany : (s.pool.any (fun slot => slot.1 == .BlockedOnLock lockId)) = true
            · simp only [hany] at hbody ⊢
              rcases hbody with ⟨acq, hacq, hblk, hp⟩
              exact ⟨acq, hacq, hblk, hpq _ _ hp⟩
            · simp only [hany] at hbody ⊢
              exact hpq _ _ hbody
    | finishBottomFrame tid =>
      rcases h with ⟨hcurr, hbody⟩
      refine ⟨hcurr, ?_⟩
      by_cases hz : (tid == 0) = true
      · simp only [hz] at hbody ⊢
        exact hpq _ _ hbody
      · simp only [hz] at hbody ⊢
        rcases hbody with ⟨i, t', hi, hget, hp⟩ | ⟨hdead, hp⟩
        · exact Or.inl ⟨i, t', hi, hget, hpq _ _ hp⟩
        · exact Or.inr ⟨hdead, hpq _ _ hp⟩

end ConcOperational

/-! ## 3. Mask-Native Logical Handler (`miniRustConcH`) & `EHandlerAdequate` -/

section ConcLogicalHandler

/-- Logical park tag attached to each slot in `MiniRustConcState.pool` so parked threads keep
a fixed modal predicate in `Ms` across waking (`lockRelease`, `finishBottomFrame`). -/
inductive ParkTag (GF : BundledGFunctors) : Type where
  | normal
  | fromJoin (target : ThreadId)
  | fromLock (lid : LockId) (Q : IProp GF)

/-- Modal predicate stored in `Ms : ListPerm ((ITree GE GR → IProp GF) → IProp GF)` for a parked
thread `t` with park tag `tag`. -/
def parkModal {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [ThreadStatusGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (tag : ParkTag GF) (t : ITree.ITree GE GR) :
    (ITree.ITree GE GR → IProp GF) → IProp GF :=
  match tag with
  | .normal => fun P => iprop(|={⊤, ∅}=> P t)
  | .fromJoin target => fun P => iprop(thread_terminated target.toNat -∗ |={⊤, ∅}=> P t)
  | .fromLock _ Q => fun P => iprop(Q -∗ |={⊤, ∅}=> P t)

/-- Extract the optional modal predicate for a single zipped `(poolSlot, tag)` entry.
Notice this depends ONLY on `slot.1.2` and `slot.2`, NOT on `slot.1.1 : ThreadState`. -/
def slotModal {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [ThreadStatusGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (entry : (ThreadState × Option (ITree.ITree GE GR)) × ParkTag GF) :
    Option ((ITree.ITree GE GR → IProp GF) → IProp GF) :=
  entry.1.2.map (parkModal entry.2)

/-- Multiset of pending thread modals corresponding to `(pool, tags)`. -/
def pendingModals {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [ThreadStatusGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (pool : List (ThreadState × Option (ITree.ITree GE GR)))
    (tags : List (ParkTag GF)) :
    ListPerm ((ITree.ITree GE GR → IProp GF) → IProp GF) :=
  ListPerm.ofList ((pool.zip tags).filterMap slotModal)

private theorem list_set_filterMap_perm {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (old new : α)
    (hi : i < xs.length) (hx : xs[i] = old) :
    ((old :: xs.set i new).filterMap f).Perm ((new :: xs).filterMap f) := by
  suffices h : List.Perm (xs[i] :: xs.set i new) (new :: xs) from hx ▸ h.filterMap f
  exact List.set_set_perm («as» := new :: xs) (i := 0) (j := i + 1) (by grind) (by grind)

private theorem zip_set_eq {α β : Type} (xs : List α) (ys : List β) (i : Nat) (a : α) (b : β) :
    (xs.set i a).zip (ys.set i b) = (xs.zip ys).set i (a, b) := by
  induction xs generalizing ys i with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      cases i with
      | zero => simp
      | succ i => simp [ih]

private theorem pendingModals_set_none_to_some {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF))
    (hlen : tags.length = pool.length)
    (i : Nat) (hi : i < pool.length) (hnone : (pool[i]).2 = none)
    (st' : ThreadState) (t' : ITree.ITree GE GR) (tag' : ParkTag GF) :
    pendingModals (pool.set i (st', some t')) (tags.set i tag') =
      {parkModal tag' t'} ⊎ pendingModals pool tags := by
  unfold pendingModals
  rw [zip_set_eq]
  have hlen_zip : i < (pool.zip tags).length := by simp [hlen, hi]
  have hget : (pool.zip tags)[i]'hlen_zip = (pool[i]'hi, tags[i]'(by omega)) := by
    simp
  have hperm := list_set_filterMap_perm slotModal (pool.zip tags) i
    (pool[i]'hi, tags[i]'(by omega)) ((st', some t'), tag') hlen_zip hget
  simp only [List.filterMap_cons, slotModal, hnone, Option.map_none, Option.map_some] at hperm
  exact Quotient.sound hperm

private theorem pendingModals_set_some_to_none {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF))
    (hlen : tags.length = pool.length)
    (i : Nat) (hi : i < pool.length) (t' : ITree.ITree GE GR) (hsome : (pool[i]).2 = some t')
    (st' : ThreadState) (tag' : ParkTag GF) :
    {parkModal (tags[i]'(by omega)) t'} ⊎
        pendingModals (pool.set i (st', none)) (tags.set i tag') =
      pendingModals pool tags := by
  unfold pendingModals
  rw [zip_set_eq]
  have hlen_zip : i < (pool.zip tags).length := by simp [hlen, hi]
  have hget : (pool.zip tags)[i]'hlen_zip = (pool[i]'hi, tags[i]'(by omega)) := by
    simp
  have hperm := list_set_filterMap_perm slotModal (pool.zip tags) i
    (pool[i]'hi, tags[i]'(by omega)) ((st', none), tag') hlen_zip hget
  simp only [List.filterMap_cons, slotModal, hsome, Option.map_none, Option.map_some] at hperm
  exact Quotient.sound hperm

private theorem pendingModals_set_none_to_none {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF))
    (hlen : tags.length = pool.length)
    (i : Nat) (hi : i < pool.length) (hnone : (pool[i]).2 = none)
    (st' : ThreadState) (tag' : ParkTag GF) :
    pendingModals (pool.set i (st', none)) (tags.set i tag') =
      pendingModals pool tags := by
  unfold pendingModals
  rw [zip_set_eq]
  have hlen_zip : i < (pool.zip tags).length := by simp [hlen, hi]
  have hget : (pool.zip tags)[i]'hlen_zip = (pool[i]'hi, tags[i]'(by omega)) := by
    simp
  have hperm := list_set_filterMap_perm slotModal (pool.zip tags) i
    (pool[i]'hi, tags[i]'(by omega)) ((st', none), tag') hlen_zip hget
  simp only [List.filterMap_cons, slotModal, hnone, Option.map_none] at hperm
  exact Quotient.sound hperm

private theorem pendingModals_set_state {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF))
    (hlen : tags.length = pool.length)
    (i : Nat) (hi : i < pool.length) (st' : ThreadState) :
    pendingModals (pool.set i (st', (pool[i]'hi).2)) tags = pendingModals pool tags := by
  have htags : tags.set i (tags[i]'(by omega)) = tags := List.set_getElem_self (by omega)
  unfold pendingModals
  rw (occs := [1]) [← htags]
  rw [zip_set_eq]
  have hlen_zip : i < (pool.zip tags).length := by simp [hlen, hi]
  have hget : (pool.zip tags)[i]'hlen_zip = (pool[i]'hi, tags[i]'(by omega)) := by
    simp
  have hperm := list_set_filterMap_perm slotModal (pool.zip tags) i
    (pool[i]'hi, tags[i]'(by omega)) ((st', (pool[i]'hi).2), tags[i]'(by omega)) hlen_zip hget
  cases hopt : (pool[i]'hi).2 with
  | none =>
    simp only [List.filterMap_cons, slotModal, hopt, Option.map_none] at hperm
    exact Quotient.sound hperm
  | some t =>
    simp only [List.filterMap_cons, slotModal, hopt, Option.map_some] at hperm
    exact Quotient.sound (List.Perm.cons_inv hperm)

private theorem filterMap_wakeJoiners {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (finished : ThreadId) :
    ∀ (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF)),
      ((wakeJoinersPool finished pool).zip tags).filterMap slotModal =
        (pool.zip tags).filterMap slotModal
  | [], _ => rfl
  | (_, _) :: _, [] => rfl
  | (st, opt) :: rest, tag :: tags => by
    simp only [wakeJoinersPool, List.zip_cons_cons, List.filterMap_cons, slotModal]
    cases opt <;> simp [filterMap_wakeJoiners finished rest tags]

private theorem pendingModals_wakeJoiners {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (finished : ThreadId)
    (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF)) :
    pendingModals (wakeJoinersPool finished pool) tags = pendingModals pool tags := by
  unfold pendingModals
  rw [filterMap_wakeJoiners]

private theorem pendingModals_push {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] {GE : ITree.Effect.{0}} {GR : Type}
    (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF))
    (hlen : tags.length = pool.length)
    (st : ThreadState) (t : ITree.ITree GE GR) (tag : ParkTag GF) :
    pendingModals (pool ++ [(st, some t)]) (tags ++ [tag]) =
      pendingModals pool tags ⊎ {parkModal tag t} := by
  unfold pendingModals
  have hzip : (pool ++ [(st, some t)]).zip (tags ++ [tag]) =
      pool.zip tags ++ [((st, some t), tag)] :=
    List.zip_append (by omega)
  rw [hzip, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, slotModal, Option.map_some]
  rfl

/-- Claiming view shift stored for a thread blocked/woken on lock `lid`, allowing the scheduler
to atomically execute `par_lock_claim` at mask `⊤` when resuming thread `j`. -/
def lockClaimVS {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ParLockGS GF]
    (lid : LockId) (tid : ThreadId) (Q : IProp GF) : IProp GF :=
  iprop(par_lock_woken lid.toNat tid -∗
    ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
      (par_lock_interp physLocks ∗ Q))

/-- Per-slot logical invariant tying thread slot `j`, its `(ThreadState, Option T)`, and its
`ParkTag GF` to `ThreadStatusGS` and `ParLockGS`. -/
def concSlotInv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (j : Nat) (slot : ThreadState × Option (ITree.ITree GE GR)) (tag : ParkTag GF) : IProp GF :=
  match slot.1 with
  | .Terminated =>
    iprop(⌜slot.2 = none⌝ ∗ thread_terminated j)
  | .Enabled =>
    iprop(thread_status j (.own (Qp.half 1)) .Running ∗
      match slot.2 with
      | none => emp
      | some _ =>
        match tag with
        | .normal => emp
        | .fromJoin target => thread_terminated target.toNat
        | .fromLock lid Q =>
          par_lock_woken lid.toNat (j : Int) ∗ lockClaimVS lid (j : Int) Q)
  | .BlockedOnJoin target =>
    iprop(thread_status j (.own (Qp.half 1)) .Running ∗
      ⌜tag = .fromJoin target ∧ slot.2.isSome⌝)
  | .BlockedOnLock lid =>
    iprop(thread_status j (.own (Qp.half 1)) .Running ∗
      ∃ (Q : IProp GF), ⌜tag = .fromLock lid Q ∧ slot.2.isSome⌝ ∗ lockClaimVS lid (j : Int) Q)

/-- Separating conjunction of `concSlotInv` across all slots starting at index `j`. -/
def concSlotsInv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (j : Nat) :
    List (ThreadState × Option (ITree.ITree GE GR)) → List (ParkTag GF) → IProp GF
  | [], [] => iprop(emp)
  | slot :: rest, tag :: tags =>
    iprop(concSlotInv j slot tag ∗ concSlotsInv (j + 1) rest tags)
  | _, _ => iprop(False)

private theorem concSlotsInv_push {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (slot : ThreadState × Option (ITree.ITree GE GR)) (tag : ParkTag GF) :
    ∀ (j : Nat) (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF)),
      tags.length = pool.length →
      concSlotsInv (GF := GF) j (pool ++ [slot]) (tags ++ [tag]) ⊣⊢
        concSlotsInv (GF := GF) j pool tags ∗ concSlotInv (GF := GF) (j + pool.length) slot tag
  | j, [], [], _ => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, concSlotsInv]
    exact sep_emp.trans emp_sep.symm
  | j, s0 :: rest, t0 :: tags, hlen => by
    have hlen' : tags.length = rest.length := by simp at hlen; omega
    have ih := concSlotsInv_push slot tag (j + 1) rest tags hlen'
    simp only [List.cons_append, List.length_cons, concSlotsInv]
    rw [show j + (rest.length + 1) = (j + 1) + rest.length by omega]
    isplit
    · iintro ⟨H0, Hrest⟩
      ihave ⟨H1, Hlast⟩ := ih.mp $$ Hrest
      isplitl [H0 H1]
      · isplitl [H0] <;> iassumption
      · iexact Hlast
    · iintro ⟨⟨H0, H1⟩, Hlast⟩
      isplitl [H0]; · iexact H0
      iapply ih.mpr
      isplitl [H1] <;> iassumption
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

private theorem concSlotsInv_split {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type} :
    ∀ (j idx : Nat)
      (pool : List (ThreadState × Option (ITree.ITree GE GR)))
      (tags : List (ParkTag GF))
      (_hj : j ≤ idx) (hlt : idx - j < pool.length) (hlen : tags.length = pool.length),
      concSlotsInv (GF := GF) j pool tags ⊣⊢
        concSlotInv (GF := GF) idx (pool[idx - j]'hlt) (tags[idx - j]'(by omega)) ∗
        (∀ slot' tag', concSlotInv (GF := GF) idx slot' tag' -∗
          concSlotsInv (GF := GF) j (pool.set (idx - j) slot') (tags.set (idx - j) tag'))
  | _, _, [], _, _, hlt, _ => by simp at hlt
  | _, _, _ :: _, [], _, _, hlen => by simp at hlen
  | j, idx, s0 :: rest, t0 :: tags, hj, hlt, hlen => by
    by_cases heq : j = idx
    · subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero, List.set_cons_zero, concSlotsInv]
      isplit
      · iintro ⟨H0, Hrest⟩
        isplitl [H0]; · iexact H0
        iintro %slot' %tag' Hnew
        isplitl [Hnew] <;> iassumption
      · iintro ⟨H0, Hback⟩
        iapply Hback $$ H0
    · have hj1 : j + 1 ≤ idx := by omega
      have hsub : idx - j = (idx - (j + 1)) + 1 := by omega
      have hlt' : idx - (j + 1) < rest.length := by simp at hlt; omega
      have hlen' : tags.length = rest.length := by simp at hlen; omega
      have ih := concSlotsInv_split (GF := GF) (j + 1) idx rest tags hj1 hlt' hlen'
      isplit
      · dsimp only [concSlotsInv]
        iintro ⟨H0, Hrest⟩
        simp only [List.getElem_cons_succ, hsub] at ih ⊢
        ihave ⟨Hslot, Hback⟩ := ih.mp $$ Hrest
        isplitl [Hslot]; · iexact Hslot
        iintro %slot' %tag' Hnew
        dsimp only [concSlotsInv, List.set_cons_succ]
        isplitl [H0]; · iexact H0
        iapply Hback $$ Hnew
      · simp only [List.getElem_cons_succ, hsub]
        iintro ⟨Hslot, Hback⟩
        have heq_goal : concSlotsInv (GF := GF) j (s0 :: rest) (t0 :: tags) =
            concSlotsInv (GF := GF) j
              ((s0 :: rest).set (idx - (j + 1) + 1) (rest[idx - (j + 1)]'hlt'))
              ((t0 :: tags).set (idx - (j + 1) + 1) (tags[idx - (j + 1)]'(by omega))) := by
          rw [List.set_cons_succ, List.set_getElem_self, List.set_cons_succ, List.set_getElem_self]
        iapply (BIBase.BiEntails.of_eq heq_goal).mpr
        iapply Hback $$ Hslot

private theorem concSlotsInv_wakeJoiners {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type} (finished : ThreadId) :
    ∀ (j : Nat) (pool : List (ThreadState × Option (ITree.ITree GE GR))) (tags : List (ParkTag GF)),
      thread_terminated finished.toNat -∗
      concSlotsInv (GF := GF) j pool tags -∗
      concSlotsInv (GF := GF) j (wakeJoinersPool finished pool) tags
  | _, [], [] => by
    dsimp only [wakeJoinersPool]
    iintro _ H; iexact H
  | _, [], _ :: _ => by
    iintro _ ⟨⟩
  | _, _ :: _, [] => by
    iintro _ ⟨⟩
  | j, (st, opt) :: rest, tag :: tags => by
    dsimp only [wakeJoinersPool, concSlotsInv]
    iintro #Hterm ⟨H0, Hrest⟩
    isplitl [H0]
    · by_cases h : (st == .BlockedOnJoin finished) = true
      · have hst : st = .BlockedOnJoin finished := (threadState_beq_iff _ _).mp h
        subst hst
        simp only [h, ↓reduceIte]
        icases (show concSlotInv (GF := GF) j (.BlockedOnJoin finished, opt) tag ⊢
            iprop(thread_status j (.own (Qp.half 1)) .Running ∗
              ⌜tag = .fromJoin finished ∧ opt.isSome⌝) from .rfl)
          $$ H0 with ⟨Hhalf, %htag, %hsome⟩
        subst htag
        cases opt with
        | none => simp at hsome
        | some t =>
          dsimp only [concSlotInv]
          isplitl [Hhalf]; · iexact Hhalf
          iexact Hterm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        iexact H0
    · iapply concSlotsInv_wakeJoiners finished (j + 1) rest tags $$ Hterm Hrest

/-- State + pending-thread-pool invariant for `EHandlerAdequate (miniRustConcH M) (miniRustConcEH M)`. -/
def concInv {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (s : MiniRustConcState M (ITree.ITree GE GR))
    (Ms : ListPerm ((ITree.ITree GE GR → IProp GF) → IProp GF)) : IProp GF :=
  iprop(∃ (tags : List (ParkTag GF)),
    ⌜tags.length = s.pool.length ∧ Ms = pendingModals s.pool tags⌝ ∗
    thread_status_auth (poolStatuses s.pool) ∗
    par_lock_interp s.locks ∗
    concSlotsInv 0 s.pool tags)

/-- Allocate ghost state and establish `concInv MiniRustConcState.init ∅`. -/
theorem concInv_init {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusPreG GF] [ParLockPreG GF]
    {GE : ITree.Effect.{0}} {GR : Type} :
    ⊢@{IProp GF} |==> ∃ (Gts : ThreadStatusGS GF) (Glk : ParLockGS GF),
      @concInv M _ hlc GF _ Gts Glk GE GR MiniRustConcState.init ∅ ∗
      @thread_count GF Gts 1 ∗
      @thread_status GF Gts 0 (.own (Qp.half 1)) .Running ∗
      @par_lock_count GF Glk 0 := by
  istart
  imod (thread_status_init (GF := GF)) with ⟨%Gts, Hts_auth, Hts0, Hcnt⟩
  imod (par_lock_init (GF := GF)) with ⟨%Glk, Hlk_interp, Hlk_cnt⟩
  iexists Gts, Glk
  imodintro
  have hsplit := (letI := Gts.status_pre;
    (ghost_map_elem_fractional (GF := GF) (H := SeqLockMapF)
      Gts.thread_status_name 0 ThreadStatus.Running).fractional (Qp.half 1) (Qp.half 1))
  rw [Qp.half_add_half] at hsplit
  ihave ⟨Hhalf1, Hhalf2⟩ :
      iprop(@thread_status GF Gts 0 (.own (Qp.half 1)) .Running ∗
            @thread_status GF Gts 0 (.own (Qp.half 1)) .Running) $$ [Hts0]
  · unfold thread_status; iapply hsplit.mp $$ Hts0
  isplitl [Hts_auth Hlk_interp Hhalf1]
  · unfold concInv
    iexists [ParkTag.normal]
    have hinit_st : poolStatuses (MiniRustConcState.init (M := M) (T := ITree.ITree GE GR)).pool =
        [ThreadStatus.Running] := rfl
    dsimp only [MiniRustConcState.init]
    isplit
    · ipureintro
      exact ⟨rfl, rfl⟩
    · isplitl [Hts_auth]
      · rw [show poolStatuses [(.Enabled, (none : Option (ITree.ITree GE GR)))] =
            [ThreadStatus.Running] from hinit_st]
        iexact Hts_auth
      isplitl [Hlk_interp]; · iexact Hlk_interp
      dsimp only [concSlotsInv, concSlotInv]
      isplitl [Hhalf1]
      · isplitl [Hhalf1]; · iexact Hhalf1
        itrivial
      · itrivial
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hhalf2] <;> iassumption

/-- Mask-native logical `IrisITree.IHandler` for `miniRustConcE M`. -/
def miniRustConcH (M : Type) [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF] :
    IrisITree.IHandler (IProp GF) (miniRustConcE M) where
  ihandle
    | .yield _, Φ, _ =>
      iprop(|={∅, ⊤}=> |={⊤, ∅}=> Φ ())
    | .block tid st, Φ, _ =>
      match st with
      | .Enabled =>
        iprop(|={∅, ⊤}=> (|={⊤, ∅}=> Φ (some ())) ∧ (|={⊤, ∅}=> Φ none))
      | .BlockedOnJoin target =>
        iprop(|={∅, ⊤}=>
          (thread_terminated target.toNat -∗ |={⊤, ∅}=> Φ (some ())) ∧
          (|={⊤, ∅}=> Φ none))
      | .BlockedOnLock lid =>
        iprop(|={∅, ⊤}=>
          (∃ (Q : IProp GF),
            lockClaimVS lid tid Q ∗
            (Q -∗ |={⊤, ∅}=> Φ (some ()))) ∧
          (|={⊤, ∅}=> Φ none))
      | .Terminated =>
        iprop(False)
    | .spawn _, Φ, Φs =>
      iprop(∃ (n : Nat), thread_count n ∗
        (⌜0 < n⌝ -∗ thread_count (n + 1) -∗
          thread_status n (.own (Qp.half 1)) .Running ={∅}=∗
          (Φ (.parent (n : Int)) ∗ |={⊤, ∅}=> Φs (.child (n : Int)))))
    | .join _ target, Φ, _ =>
      iprop(⌜0 ≤ target⌝ ∗ ∃ (dq : DFrac) (st : ThreadStatus),
        thread_status target.toNat dq st ∗
        (thread_status target.toNat dq st -∗
          ∀ done : Bool,
            (match done with | true => thread_terminated target.toNat | false => emp) -∗
              Φ (.ok done)))
    | .lockCreate _, Φ, _ =>
      iprop(∃ (n : Nat), par_lock_count n ∗
        (par_lock_count (n + 1) -∗ par_lock_logical n .Unlocked -∗ Φ (n : Int)))
    | .lockAcquire tid lockId, Φ, _ =>
      iprop(⌜0 ≤ lockId⌝ ∗ ∃ (st : LockState),
        par_lock_logical lockId.toNat st ∗
        match st with
        | .Unlocked =>
          ∀ acq : Bool,
            (match acq with
             | true => par_lock_logical lockId.toNat (.LockedBy tid) ∗ par_lock_owner lockId.toNat tid
             | false => par_lock_logical lockId.toNat .Unlocked) -∗
              Φ (.ok acq)
        | .LockedBy _ =>
          par_lock_logical lockId.toNat st -∗ Φ (.ok false))
    | .lockRelease tid lockId, Φ, _ =>
      iprop(⌜0 ≤ lockId⌝ ∗ par_lock_owner lockId.toNat tid ∗
        ∃ (st : LockState), par_lock_logical lockId.toNat st ∗
          (par_lock_logical lockId.toNat .Unlocked -∗ Φ (.ok ())))
    | .finishBottomFrame tid, Φ, _ =>
      iprop(⌜tid ≠ 0⌝ ∗
        ((thread_status tid.toNat (.own (Qp.half 1)) .Running ∗
          (thread_terminated tid.toNat ={∅, ⊤}=∗ True)) ∧
         Φ (.ok none)))
  ihandle_mono i Φ Φ' Φs Φs' := by
    iintro HΦ #HΦs H
    cases i with
    | yield _ =>
      dsimp only
      imod H
      imodintro
      imod H
      imodintro
      iapply HΦ $$ H
    | block tid st =>
      cases st with
      | Enabled =>
        dsimp only
        imod H
        imodintro
        isplit
        · icases H with ⟨Hl, -⟩
          imod Hl; imodintro; iapply HΦ $$ Hl
        · icases H with ⟨-, Hr⟩
          imod Hr; imodintro; iapply HΦ $$ Hr
      | BlockedOnJoin target =>
        dsimp only
        imod H
        imodintro
        isplit
        · icases H with ⟨Hl, -⟩
          iintro Hterm
          imod Hl $$ Hterm with Hk
          imodintro
          iapply HΦ $$ Hk
        · icases H with ⟨-, Hr⟩
          imod Hr; imodintro; iapply HΦ $$ Hr
      | BlockedOnLock lid =>
        dsimp only
        imod H
        imodintro
        isplit
        · icases H with ⟨⟨%Q, Hcl, Hk⟩, -⟩
          iexists Q
          isplitl [Hcl]; · iexact Hcl
          iintro HQ
          imod Hk $$ HQ with Hret
          imodintro
          iapply HΦ $$ Hret
        · icases H with ⟨-, Hr⟩
          imod Hr; imodintro; iapply HΦ $$ Hr
      | Terminated =>
        dsimp only
        icases H with ⟨⟩
    | spawn _ =>
      dsimp only
      icases H with ⟨%n, Hcnt, Hk⟩
      iexists n
      isplitl [Hcnt]; · iexact Hcnt
      iintro %hgt Hcnt' Hhalf
      imod Hk $$ %hgt Hcnt' Hhalf with ⟨Hpar, Hch⟩
      imodintro
      isplitl [HΦ Hpar]
      · iapply HΦ $$ Hpar
      · imod Hch
        imodintro
        iapply HΦs $$ Hch
    | join _ target =>
      dsimp only
      icases H with ⟨%h0, %dq, %st, Hts, Hk⟩
      isplit; · ipureintro; exact h0
      iexists dq, st
      isplitl [Hts]; · iexact Hts
      iintro Hts' %done Hterm
      iapply HΦ
      iapply Hk $$ Hts' %done Hterm
    | lockCreate _ =>
      dsimp only
      icases H with ⟨%n, Hcnt, Hk⟩
      iexists n
      isplitl [Hcnt]; · iexact Hcnt
      iintro Hcnt' Hlog
      iapply HΦ
      iapply Hk $$ Hcnt' Hlog
    | lockAcquire tid lockId =>
      dsimp only
      icases H with ⟨%h0, %st, Hlog, Hk⟩
      isplit; · ipureintro; exact h0
      iexists st
      isplitl [Hlog]; · iexact Hlog
      cases st with
      | Unlocked =>
        iintro %acq Hres
        iapply HΦ
        iapply Hk $$ %acq Hres
      | LockedBy _ =>
        iintro Hlog'
        iapply HΦ
        iapply Hk $$ Hlog'
    | lockRelease tid lockId =>
      dsimp only
      icases H with ⟨%h0, Hown, %st, Hlog, Hk⟩
      isplit; · ipureintro; exact h0
      isplitl [Hown]; · iexact Hown
      iexists st
      isplitl [Hlog]; · iexact Hlog
      iintro Hlog'
      iapply HΦ
      iapply Hk $$ Hlog'
    | finishBottomFrame tid =>
      dsimp only
      icases H with ⟨%hne, Hconj⟩
      isplit; · ipureintro; exact hne
      isplit
      · icases Hconj with ⟨Hl, -⟩
        iexact Hl
      · icases Hconj with ⟨-, Hr⟩
        iapply HΦ $$ Hr

/-- Shared helper for thread-switching steps (`yield`, `block`, `finishBottomFrame`):
at mask `⊤`, given a pool `pool'` and tag list `tags'` where slot `i` holds `(.Enabled, some t')`,
extracts `parkModal tags'[i] t'` (running `lockClaimVS` at mask `⊤` when `tags'[i] = .fromLock`),
updates slot `i` to `(.Enabled, none)`, and produces the `EHandlerAdequate` postcondition. -/
private theorem resume_enabled_slot {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    {G : ITree.ITree GE GR → IProp GF}
    {Ms Msn : ListPerm ((ITree.ITree GE GR → IProp GF) → IProp GF)}
    {C : ITree.ITree GE GR → MiniRustConcState M (ITree.ITree GE GR) → Prop}
    (pool' : List (ThreadState × Option (ITree.ITree GE GR)))
    (tags' : List (ParkTag GF))
    (locks : List LockState)
    (hlen : tags'.length = pool'.length)
    (hpend : pendingModals pool' tags' = Msn ⊎ Ms)
    (i : Nat) (t' : ITree.ITree GE GR) (hi : i < pool'.length)
    (hget : pool'[i] = (.Enabled, some t'))
    (HC : C t' {
      curr := i
      pool := pool'.set i (.Enabled, none)
      locks := locks
      curr_in_pool := by simpa [List.length_set] using hi
      curr_is_none := by simp [List.getElem_set_self]
      curr_is_enabled := by simp [List.getElem_set_self]
    }) :
    ⊢@{IProp GF}
      ([∗mset] M ∈ Msn, M G) -∗
      thread_status_auth (poolStatuses pool') -∗
      par_lock_interp locks -∗
      concSlotsInv 0 pool' tags' ={⊤, ∅}=∗
      ∃ t s' M' Ms' Msn', <affine> ⌜C t s'⌝ ∗
        <affine> ⌜{M'} ⊎ Ms' = Msn' ⊎ Ms⌝ ∗
        ([∗mset] M ∈ Msn', M G) ∗
        concInv s' Ms' ∗
        (∀ P, M' P ={∅}=∗ P t) := by
  iintro HMsn Hts_auth Hlk_interp Hslots
  have hsplit := (concSlotsInv_split (GF := GF) 0 i pool' tags' (Nat.zero_le i) (by simpa) hlen).mp
  simp only [Nat.sub_zero, hget] at hsplit
  let s' : MiniRustConcState M (ITree.ITree GE GR) := {
    curr := i
    pool := pool'.set i (.Enabled, none)
    locks := locks
    curr_in_pool := by simpa [List.length_set] using hi
    curr_is_none := by simp [List.getElem_set_self]
    curr_is_enabled := by simp [List.getElem_set_self]
  }
  let tags'' := tags'.set i ParkTag.normal
  have hstat_eq : poolStatuses (pool'.set i (.Enabled, none)) = poolStatuses pool' := by
    rw [poolStatuses_set]
    have hst1 : (pool'[i]).1 = .Enabled := congrArg Prod.fst hget
    have hst_elem : (poolStatuses pool')[i]'(by simpa using hi) = stateToStatus .Enabled := by
      simp [poolStatuses, hst1]
    rw [← hst_elem, List.set_getElem_self]
  have hperm_eq : {parkModal (tags'[i]'(by omega)) t'} ⊎ pendingModals (pool'.set i (.Enabled, none)) tags'' =
      Msn ⊎ Ms := by
    rw [← hpend]
    exact pendingModals_set_some_to_none pool' tags' hlen i hi t'
      (congrArg Prod.snd hget) .Enabled ParkTag.normal
  cases htag_i : tags'[i]'(by omega) with
  | normal =>
    rw [htag_i] at hsplit
    dsimp only [concSlotInv] at hsplit
    ihave ⟨⟨Hhalf_i, _⟩, Hback⟩ := hsplit $$ Hslots
    iapply fupd_mask_intro (by simp)
    iintro Hemp
    iexists t', s', parkModal ParkTag.normal t', pendingModals s'.pool tags'', Msn
    isplit; · ipureintro; exact HC
    isplit; · ipureintro; rw [← htag_i]; exact hperm_eq
    isplitl [HMsn]; · iexact HMsn
    isplitl [Hts_auth Hlk_interp Hhalf_i Hback]
    · unfold concInv
      iexists tags''
      isplit; · ipureintro; exact ⟨by simp [s', tags'', hlen], rfl⟩
      isplitl [Hts_auth]; · dsimp only [s']; rw [hstat_eq]; iexact Hts_auth
      isplitl [Hlk_interp]; · iexact Hlk_interp
      iapply Hback $$ %(.Enabled, none) %ParkTag.normal [Hhalf_i]
      dsimp only [concSlotInv]
      isplitl [Hhalf_i]; · iexact Hhalf_i
      itrivial
    · dsimp only [parkModal]
      iintro %P HP
      imod Hemp
      imod HP
      imodintro
      iexact HP
  | fromJoin target =>
    rw [htag_i] at hsplit
    dsimp only [concSlotInv] at hsplit
    ihave ⟨⟨Hhalf_i, #Hterm⟩, Hback⟩ := hsplit $$ Hslots
    iapply fupd_mask_intro (by simp)
    iintro Hemp
    iexists t', s', parkModal (.fromJoin target) t', pendingModals s'.pool tags'', Msn
    isplit; · ipureintro; exact HC
    isplit; · ipureintro; rw [← htag_i]; exact hperm_eq
    isplitl [HMsn]; · iexact HMsn
    isplitl [Hts_auth Hlk_interp Hhalf_i Hback]
    · unfold concInv
      iexists tags''
      isplit; · ipureintro; exact ⟨by simp [s', tags'', hlen], rfl⟩
      isplitl [Hts_auth]; · dsimp only [s']; rw [hstat_eq]; iexact Hts_auth
      isplitl [Hlk_interp]; · iexact Hlk_interp
      iapply Hback $$ %(.Enabled, none) %ParkTag.normal [Hhalf_i]
      dsimp only [concSlotInv]
      isplitl [Hhalf_i]; · iexact Hhalf_i
      itrivial
    · dsimp only [parkModal]
      iintro %P HP
      imod Hemp
      imod HP $$ Hterm with HP'
      imodintro
      iexact HP'
  | fromLock lid Q =>
    rw [htag_i] at hsplit
    dsimp only [concSlotInv, lockClaimVS] at hsplit
    ihave ⟨⟨Hhalf_i, Hwok, Hclaim⟩, Hback⟩ := hsplit $$ Hslots
    imod Hclaim $$ Hwok %locks Hlk_interp with ⟨Hlk_interp', HQ⟩
    iapply fupd_mask_intro (by simp)
    iintro Hemp
    iexists t', s', parkModal (.fromLock lid Q) t', pendingModals s'.pool tags'', Msn
    isplit; · ipureintro; exact HC
    isplit; · ipureintro; rw [← htag_i]; exact hperm_eq
    isplitl [HMsn]; · iexact HMsn
    isplitl [Hts_auth Hlk_interp' Hhalf_i Hback]
    · unfold concInv
      iexists tags''
      isplit; · ipureintro; exact ⟨by simp [s', tags'', hlen], rfl⟩
      isplitl [Hts_auth]; · dsimp only [s']; rw [hstat_eq]; iexact Hts_auth
      isplitl [Hlk_interp']; · iexact Hlk_interp'
      iapply Hback $$ %(.Enabled, none) %ParkTag.normal [Hhalf_i]
      dsimp only [concSlotInv]
      isplitl [Hhalf_i]; · iexact Hhalf_i
      itrivial
    · dsimp only [parkModal]
      iintro %P HP
      imod Hemp
      imod HP $$ HQ with HP'
      imodintro
      iexact HP'

/-- Split out the currently executing slot `s.curr` (`(.Enabled, none)`) from `concSlotsInv`. -/
private theorem concSlotsInv_split_curr {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type}
    (s : MiniRustConcState M (ITree.ITree GE GR))
    (tags : List (ParkTag GF)) (hlen : tags.length = s.pool.length) :
    concSlotsInv (GF := GF) 0 s.pool tags ⊢
      thread_status s.curr (.own (Qp.half 1)) .Running ∗
      (∀ slot' tag', concSlotInv (GF := GF) s.curr slot' tag' -∗
        concSlotsInv (GF := GF) 0 (s.pool.set s.curr slot') (tags.set s.curr tag')) := by
  have hcur_eq : s.pool[s.curr]'s.curr_in_pool = (.Enabled, none) := by
    cases h : s.pool[s.curr]'s.curr_in_pool with
    | mk st0 opt0 =>
      have h1 : st0 = .Enabled := by simpa [h] using s.curr_is_enabled
      have h2 : opt0 = none := by simpa [h] using s.curr_is_none
      rw [h1, h2]
  have hsplit := (concSlotsInv_split (GF := GF) 0 s.curr s.pool tags
    (Nat.zero_le s.curr) (by simpa using s.curr_in_pool) hlen).mp
  have hcur_inv : concSlotInv (GF := GF) s.curr (s.pool[s.curr - 0]'(by simpa using s.curr_in_pool))
      (tags[s.curr - 0]'(by have := s.curr_in_pool; omega)) =
      iprop(thread_status s.curr (.own (Qp.half 1)) .Running ∗ emp) := by
    simp only [Nat.sub_zero, hcur_eq, concSlotInv]
  rw [hcur_inv] at hsplit
  simp only [Nat.sub_zero] at hsplit
  iintro Hslots
  ihave ⟨⟨Hhalf, _⟩, Hback⟩ := hsplit $$ Hslots
  isplitl [Hhalf] <;> iassumption

/-- Full `EHandlerAdequate` linking `miniRustConcH M` to `miniRustConcEH M`. -/
instance miniRustConcEH_adequate (M : Type) [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    {GE : ITree.Effect.{0}} {GR : Type} :
    EHandlerAdequate (PROP := IProp GF)
      (miniRustConcH M) (miniRustConcEH M (GE := GE) (GR := GR)) where
  inv := concInv
  adequate := by
    intro G req s Ms C k Hhandle
    rw (occs := [1]) [concInv]
    cases req with
    | yield tid =>
      rcases Hhandle with ⟨hcurr, i, t', hi, hget, HC⟩
      dsimp only [miniRustConcH]
      iintro >Hyield ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      ihave ⟨Hhalf_cur, Hcur_back⟩ := concSlotsInv_split_curr s tags hlen $$ Hslots
      let pool' := s.pool.set s.curr (.Enabled, some (k ()))
      let tags' := tags.set s.curr ParkTag.normal
      ihave Hslots' : concSlotsInv (GF := GF) 0 pool' tags' $$ [Hhalf_cur Hcur_back]
      · iapply Hcur_back $$ %(.Enabled, some (k ())) %ParkTag.normal [Hhalf_cur]
        dsimp only [concSlotInv]
        isplitl [Hhalf_cur]; · iexact Hhalf_cur
        itrivial
      have hstat' : poolStatuses pool' = poolStatuses s.pool := by
        dsimp only [pool']
        rw [poolStatuses_set]
        have hst_elem : (poolStatuses s.pool)[s.curr]'(by simpa using s.curr_in_pool) =
            stateToStatus .Enabled := by
          simp [poolStatuses, s.curr_is_enabled]
        rw [← hst_elem, List.set_getElem_self]
      have hpend' : pendingModals pool' tags' = {parkModal ParkTag.normal (k ())} ⊎ Ms := by
        rw [hMs]
        exact pendingModals_set_none_to_some s.pool tags hlen s.curr s.curr_in_pool s.curr_is_none
          .Enabled (k ()) ParkTag.normal
      iapply (resume_enabled_slot (G := G) (Ms := Ms) (Msn := {parkModal ParkTag.normal (k ())})
        (C := C) pool' tags' s.locks (by simp [pool', tags', hlen]) hpend' i t' hi hget HC)
        $$ [Hyield] [Hts_auth] Hlk_interp Hslots'
      · rw [BigSepMS.bigSepMS_singleton.to_eq]
        dsimp only [parkModal]
        iexact Hyield
      · rw [hstat']; iexact Hts_auth

    | block tid st =>
      rcases Hhandle with ⟨hcurr, hbranch⟩
      cases st with
      | Terminated =>
        dsimp only [miniRustConcH]
        iintro ⟨⟩
      | Enabled =>
        dsimp only [miniRustConcH]
        iintro >Hconj ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
        rcases hbranch with ⟨i, t', hi, hget, HC⟩ | ⟨_, HC⟩
        · icases Hconj with ⟨Hpark, -⟩
          ihave ⟨Hhalf_cur, Hcur_back⟩ := concSlotsInv_split_curr s tags hlen $$ Hslots
          let pool' := s.pool.set s.curr (.Enabled, some (k (some ())))
          let tags' := tags.set s.curr ParkTag.normal
          ihave Hslots' : concSlotsInv (GF := GF) 0 pool' tags' $$ [Hhalf_cur Hcur_back]
          · iapply Hcur_back $$ %(.Enabled, some (k (some ()))) %ParkTag.normal [Hhalf_cur]
            dsimp only [concSlotInv]
            isplitl [Hhalf_cur]; · iexact Hhalf_cur
            itrivial
          have hstat' : poolStatuses pool' = poolStatuses s.pool := by
            dsimp only [pool']
            rw [poolStatuses_set]
            have hst_elem : (poolStatuses s.pool)[s.curr]'(by simpa using s.curr_in_pool) =
                stateToStatus .Enabled := by
              simp [poolStatuses, s.curr_is_enabled]
            rw [← hst_elem, List.set_getElem_self]
          have hpend' : pendingModals pool' tags' = {parkModal ParkTag.normal (k (some ()))} ⊎ Ms := by
            rw [hMs]
            exact pendingModals_set_none_to_some s.pool tags hlen s.curr s.curr_in_pool s.curr_is_none
              .Enabled (k (some ())) ParkTag.normal
          iapply (resume_enabled_slot (G := G) (Ms := Ms) (Msn := {parkModal ParkTag.normal (k (some ()))})
            (C := C) pool' tags' s.locks (by simp [pool', tags', hlen]) hpend' i t' hi hget HC)
            $$ [Hpark] [Hts_auth] Hlk_interp Hslots'
          · rw [BigSepMS.bigSepMS_singleton.to_eq]
            dsimp only [parkModal]
            iexact Hpark
          · rw [hstat']; iexact Hts_auth
        · icases Hconj with ⟨-, Hnone⟩
          imod Hnone
          imodintro
          iexists k none, s, (fun P => P (k none)), Ms, {fun P => P (k none)}
          rw [BigSepMS.bigSepMS_singleton.to_eq]
          isplit; · ipureintro; exact HC
          isplit; · ipureintro; rfl
          isplitl [Hnone]; · iexact Hnone
          isplitl [Hts_auth Hlk_interp Hslots]
          · unfold concInv
            iexists tags
            isplit; · ipureintro; exact ⟨hlen, hMs⟩
            isplitl [Hts_auth]; · iexact Hts_auth
            isplitl [Hlk_interp]; · iexact Hlk_interp
            iexact Hslots
          · iintro %_ $ !> //
      | BlockedOnJoin target =>
        dsimp only [miniRustConcH]
        iintro >Hconj ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
        rcases hbranch with ⟨i, t', hi, hget, HC⟩ | ⟨_, HC⟩
        · icases Hconj with ⟨Hpark, -⟩
          ihave ⟨Hhalf_cur, Hcur_back⟩ := concSlotsInv_split_curr s tags hlen $$ Hslots
          let pool' := s.pool.set s.curr (.BlockedOnJoin target, some (k (some ())))
          let tags' := tags.set s.curr (.fromJoin target)
          ihave Hslots' : concSlotsInv (GF := GF) 0 pool' tags' $$ [Hhalf_cur Hcur_back]
          · iapply Hcur_back $$ %(.BlockedOnJoin target, some (k (some ()))) %(.fromJoin target) [Hhalf_cur]
            dsimp only [concSlotInv]
            isplitl [Hhalf_cur]; · iexact Hhalf_cur
            ipureintro; exact ⟨rfl, rfl⟩
          have hstat' : poolStatuses pool' = poolStatuses s.pool := by
            dsimp only [pool']
            rw [poolStatuses_set]
            have hst_elem : (poolStatuses s.pool)[s.curr]'(by simpa using s.curr_in_pool) =
                stateToStatus (.BlockedOnJoin target) := by
              simp [poolStatuses, s.curr_is_enabled]
            rw [← hst_elem, List.set_getElem_self]
          have hpend' : pendingModals pool' tags' =
              {parkModal (.fromJoin target) (k (some ()))} ⊎ Ms := by
            rw [hMs]
            exact pendingModals_set_none_to_some s.pool tags hlen s.curr s.curr_in_pool s.curr_is_none
              (.BlockedOnJoin target) (k (some ())) (.fromJoin target)
          iapply (resume_enabled_slot (G := G) (Ms := Ms)
            (Msn := {parkModal (.fromJoin target) (k (some ()))})
            (C := C) pool' tags' s.locks (by simp [pool', tags', hlen]) hpend' i t' hi hget HC)
            $$ [Hpark] [Hts_auth] Hlk_interp Hslots'
          · rw [BigSepMS.bigSepMS_singleton.to_eq]
            dsimp only [parkModal]
            iexact Hpark
          · rw [hstat']; iexact Hts_auth
        · icases Hconj with ⟨-, Hnone⟩
          imod Hnone
          imodintro
          iexists k none, s, (fun P => P (k none)), Ms, {fun P => P (k none)}
          rw [BigSepMS.bigSepMS_singleton.to_eq]
          isplit; · ipureintro; exact HC
          isplit; · ipureintro; rfl
          isplitl [Hnone]; · iexact Hnone
          isplitl [Hts_auth Hlk_interp Hslots]
          · unfold concInv
            iexists tags
            isplit; · ipureintro; exact ⟨hlen, hMs⟩
            isplitl [Hts_auth]; · iexact Hts_auth
            isplitl [Hlk_interp]; · iexact Hlk_interp
            iexact Hslots
          · iintro %_ $ !> //
      | BlockedOnLock lid =>
        dsimp only [miniRustConcH]
        iintro >Hconj ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
        rcases hbranch with ⟨i, t', hi, hget, HC⟩ | ⟨_, HC⟩
        · icases Hconj with ⟨⟨%Q, Hclaim, Hpark⟩, -⟩
          ihave ⟨Hhalf_cur, Hcur_back⟩ := concSlotsInv_split_curr s tags hlen $$ Hslots
          let pool' := s.pool.set s.curr (.BlockedOnLock lid, some (k (some ())))
          let tags' := tags.set s.curr (.fromLock lid Q)
          ihave Hslots' : concSlotsInv (GF := GF) 0 pool' tags' $$ [Hhalf_cur Hclaim Hcur_back]
          · iapply Hcur_back $$ %(.BlockedOnLock lid, some (k (some ()))) %(.fromLock lid Q)
              [Hhalf_cur Hclaim]
            dsimp only [concSlotInv]
            isplitl [Hhalf_cur]; · iexact Hhalf_cur
            iexists Q
            isplit; · ipureintro; exact ⟨rfl, rfl⟩
            rw [← hcurr]
            iexact Hclaim
          have hstat' : poolStatuses pool' = poolStatuses s.pool := by
            dsimp only [pool']
            rw [poolStatuses_set]
            have hst_elem : (poolStatuses s.pool)[s.curr]'(by simpa using s.curr_in_pool) =
                stateToStatus (.BlockedOnLock lid) := by
              simp [poolStatuses, s.curr_is_enabled]
            rw [← hst_elem, List.set_getElem_self]
          have hpend' : pendingModals pool' tags' =
              {parkModal (.fromLock lid Q) (k (some ()))} ⊎ Ms := by
            rw [hMs]
            exact pendingModals_set_none_to_some s.pool tags hlen s.curr s.curr_in_pool s.curr_is_none
              (.BlockedOnLock lid) (k (some ())) (.fromLock lid Q)
          iapply (resume_enabled_slot (G := G) (Ms := Ms)
            (Msn := {parkModal (.fromLock lid Q) (k (some ()))})
            (C := C) pool' tags' s.locks (by simp [pool', tags', hlen]) hpend' i t' hi hget HC)
            $$ [Hpark] [Hts_auth] Hlk_interp Hslots'
          · rw [BigSepMS.bigSepMS_singleton.to_eq]
            dsimp only [parkModal]
            iexact Hpark
          · rw [hstat']; iexact Hts_auth
        · icases Hconj with ⟨-, Hnone⟩
          imod Hnone
          imodintro
          iexists k none, s, (fun P => P (k none)), Ms, {fun P => P (k none)}
          rw [BigSepMS.bigSepMS_singleton.to_eq]
          isplit; · ipureintro; exact HC
          isplit; · ipureintro; rfl
          isplitl [Hnone]; · iexact Hnone
          isplitl [Hts_auth Hlk_interp Hslots]
          · unfold concInv
            iexists tags
            isplit; · ipureintro; exact ⟨hlen, hMs⟩
            isplitl [Hts_auth]; · iexact Hts_auth
            isplitl [Hlk_interp]; · iexact Hlk_interp
            iexact Hslots
          · iintro %_ $ !> //

    | spawn tid =>
      rcases Hhandle with ⟨hcurr, HC⟩
      dsimp only [miniRustConcH]
      iintro ⟨%n, Hcnt, Hk⟩ ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      ihave Hup := thread_status_spawn (poolStatuses s.pool) n $$ Hts_auth Hcnt
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
        with ⟨%hlen_eq, Hts_auth', Hcnt', Hhalf1, Hhalf2⟩
      have hn : s.pool.length = n := by simpa using hlen_eq
      have hgt : 0 < n := by have := s.curr_in_pool; omega
      imod Hk $$ %hgt Hcnt' Hhalf2 with ⟨Hpar, Hch⟩
      imodintro
      let newTid : ThreadId := (s.pool.length : Int)
      let childM : (ITree.ITree GE GR → IProp GF) → IProp GF :=
        parkModal ParkTag.normal (k (.child newTid))
      let parentM : (ITree.ITree GE GR → IProp GF) → IProp GF :=
        fun P => P (k (.parent newTid))
      let s' : MiniRustConcState M (ITree.ITree GE GR) := {
        curr := s.curr
        pool := s.pool ++ [(.Enabled, some (k (.child newTid)))]
        locks := s.locks
        curr_in_pool := by have := s.curr_in_pool; simp; omega
        curr_is_none := by rw [List.getElem_append_left s.curr_in_pool]; exact s.curr_is_none
        curr_is_enabled := by rw [List.getElem_append_left s.curr_in_pool]; exact s.curr_is_enabled
      }
      iexists k (.parent newTid), s', parentM, Ms ⊎ {childM}, {parentM} ⊎ {childM}
      isplit; · ipureintro; exact HC
      isplit; · ipureintro; grind
      simp only [BigSepMS.bigSepMS_disjUnion.to_eq, BigSepMS.bigSepMS_singleton.to_eq]
      isplitl [Hpar Hch]
      · isplitl [Hpar]
        · dsimp only [parentM, newTid]; rw [hn]; iexact Hpar
        · dsimp only [childM, parkModal, newTid]; rw [hn]; iexact Hch
      isplitl [Hts_auth' Hlk_interp Hslots Hhalf1]
      · unfold concInv
        iexists (tags ++ [ParkTag.normal])
        isplit
        · ipureintro
          refine ⟨by simp [s', hlen], ?_⟩
          rw [hMs]
          exact (pendingModals_push s.pool tags hlen .Enabled (k (.child newTid)) ParkTag.normal).symm
        · isplitl [Hts_auth']
          · dsimp only [s']; rw [poolStatuses_push_enabled]; iexact Hts_auth'
          isplitl [Hlk_interp]; · iexact Hlk_interp
          iapply (concSlotsInv_push (GF := GF) (.Enabled, some (k (.child newTid))) ParkTag.normal
            0 s.pool tags hlen).mpr
          isplitl [Hslots]; · iexact Hslots
          simp only [Nat.zero_add, concSlotInv]
          rw [hn]
          isplitl [Hhalf1]; · iexact Hhalf1
          itrivial
      · iintro %_ $ !> //

    | join tid target =>
      rcases Hhandle with ⟨hcurr, hbody⟩
      dsimp only [miniRustConcH]
      iintro ⟨%h0, %dq, %st, Hts, Hk⟩ ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      ihave %hlook := thread_status_lookup (poolStatuses s.pool) target.toNat dq st $$ Hts_auth Hts
      have hlt : target.toNat < s.pool.length := by simpa using hlook.1
      have hnotlt : ¬ target < 0 := Int.not_lt.mpr h0
      have hspec : SpecList.get? s.pool target = some (s.pool[target.toNat]'hlt) := by
        simp [SpecList.get?, hnotlt, List.getElem?_eq_getElem hlt]
      rw [hspec] at hbody
      cases hslot_eq : s.pool[target.toNat]'hlt with
      | mk slot_st slot_opt =>
        rw [hslot_eq] at hbody
        cases slot_st with
        | Terminated =>
          have hsplit := (concSlotsInv_split (GF := GF) 0 target.toNat s.pool tags
            (Nat.zero_le target.toNat) (by simpa using hlt) hlen).mp
          have hslot_t_inv : concSlotInv (GF := GF) target.toNat
              (s.pool[target.toNat - 0]'(by simpa using hlt))
              (tags[target.toNat - 0]'(by omega)) =
              iprop(⌜slot_opt = none⌝ ∗ thread_terminated target.toNat) := by
            simp only [Nat.sub_zero, hslot_eq, concSlotInv]
          rw [hslot_t_inv] at hsplit
          simp only [Nat.sub_zero] at hsplit
          ihave ⟨⟨%hopt_none, #Hterm⟩, Hback⟩ := hsplit $$ Hslots
          ihave Hslots_restored : concSlotsInv (GF := GF) 0 s.pool tags $$ [Hback]
          · have heq_goal : concSlotsInv (GF := GF) 0 s.pool tags =
                concSlotsInv (GF := GF) 0 (s.pool.set target.toNat (s.pool[target.toNat]'hlt))
                  (tags.set target.toNat (tags[target.toNat]'(by omega))) := by
              rw [List.set_getElem_self, List.set_getElem_self]
            iapply (BIBase.BiEntails.of_eq heq_goal).mpr
            iapply Hback $$ []
            rw [hslot_eq]
            dsimp only [concSlotInv]
            isplit; · ipureintro; exact hopt_none
            iexact Hterm
          imodintro
          iexists k (.ok true), s, (fun P => P (k (.ok true))), Ms, {fun P => P (k (.ok true))}
          rw [BigSepMS.bigSepMS_singleton.to_eq]
          isplit; · ipureintro; exact hbody
          isplit; · ipureintro; rfl
          isplitl [Hk Hts]
          · iapply Hk $$ Hts %true Hterm
          isplitl [Hts_auth Hlk_interp Hslots_restored]
          · unfold concInv
            iexists tags
            isplit; · ipureintro; exact ⟨hlen, hMs⟩
            isplitl [Hts_auth]; · iexact Hts_auth
            isplitl [Hlk_interp]; · iexact Hlk_interp
            iexact Hslots_restored
          · iintro %_ $ !> //
        | Enabled | BlockedOnJoin _ | BlockedOnLock _ =>
          imodintro
          iexists k (.ok false), s, (fun P => P (k (.ok false))), Ms, {fun P => P (k (.ok false))}
          rw [BigSepMS.bigSepMS_singleton.to_eq]
          isplit; · ipureintro; exact hbody
          isplit; · ipureintro; rfl
          isplitl [Hk Hts]
          · iapply Hk $$ Hts %false
            itrivial
          isplitl [Hts_auth Hlk_interp Hslots]
          · unfold concInv
            iexists tags
            isplit; · ipureintro; exact ⟨hlen, hMs⟩
            isplitl [Hts_auth]; · iexact Hts_auth
            isplitl [Hlk_interp]; · iexact Hlk_interp
            iexact Hslots
          · iintro %_ $ !> //

    | lockCreate tid =>
      rcases Hhandle with ⟨hcurr, HC⟩
      dsimp only [miniRustConcH]
      iintro ⟨%n, Hcnt, Hk⟩ ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      ihave Hup := par_lock_create s.locks n $$ Hlk_interp Hcnt
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
        with ⟨%hlen_eq, Hlk_interp', Hcnt', Hlog⟩
      imodintro
      let s' : MiniRustConcState M (ITree.ITree GE GR) := { s with locks := s.locks ++ [.Unlocked] }
      iexists k (s.locks.length : Int), s', (fun P => P (k (s.locks.length : Int))),
        Ms, {fun P => P (k (s.locks.length : Int))}
      rw [BigSepMS.bigSepMS_singleton.to_eq]
      isplit; · ipureintro; exact HC
      isplit; · ipureintro; rfl
      isplitl [Hk Hcnt' Hlog]
      · rw [hlen_eq]; iapply Hk $$ Hcnt' Hlog
      isplitl [Hts_auth Hlk_interp' Hslots]
      · unfold concInv
        iexists tags
        isplit; · ipureintro; exact ⟨hlen, hMs⟩
        isplitl [Hts_auth]; · iexact Hts_auth
        isplitl [Hlk_interp']
        · rw [show s'.locks = SpecList.push s.locks .Unlocked from rfl]
          iexact Hlk_interp'
        iexact Hslots
      · iintro %_ $ !> //

    | lockAcquire tid lockId =>
      rcases Hhandle with ⟨hcurr, hbody⟩
      dsimp only [miniRustConcH]
      iintro ⟨%h0, %st, Hlog, Hk⟩ ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      ihave ⟨⟨%hlt, %hmatch⟩, Hlk_interp, Hlog⟩ :=
        par_lock_logical_lookup s.locks lockId.toNat st $$ Hlk_interp Hlog
      have hnotlt : ¬ lockId < 0 := Int.not_lt.mpr h0
      have hspec : SpecList.get? s.locks lockId = s.locks[lockId.toNat]? := by
        simp [SpecList.get?, hnotlt]
      rw [hspec] at hbody
      cases st with
      | LockedBy owner =>
        have hphys := hmatch owner rfl
        rw [hphys] at hbody
        imodintro
        iexists k (.ok false), s, (fun P => P (k (.ok false))), Ms, {fun P => P (k (.ok false))}
        rw [BigSepMS.bigSepMS_singleton.to_eq]
        isplit; · ipureintro; exact hbody
        isplit; · ipureintro; rfl
        isplitl [Hk Hlog]
        · iapply Hk $$ Hlog
        isplitl [Hts_auth Hlk_interp Hslots]
        · unfold concInv
          iexists tags
          isplit; · ipureintro; exact ⟨hlen, hMs⟩
          isplitl [Hts_auth]; · iexact Hts_auth
          isplitl [Hlk_interp]; · iexact Hlk_interp
          iexact Hslots
        · iintro %_ $ !> //
      | Unlocked =>
        cases hphys : s.locks[lockId.toNat]? with
        | none =>
          rw [List.getElem?_eq_getElem hlt] at hphys
          cases hphys
        | some lk =>
          rw [hphys] at hbody
          cases lk with
          | Unlocked =>
            ihave Hup1 := par_lock_acquire_unlocked s.locks lockId.toNat tid hphys $$ Hlk_interp
            imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup1
              with ⟨Hlk_interp1, Hwok⟩
            ihave Hup2 := par_lock_claim (s.locks.set lockId.toNat (.LockedBy tid))
              lockId.toNat tid $$ Hlk_interp1 Hwok Hlog
            imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup2
              with ⟨Hlk_interp2, Hown, Hlog'⟩
            imodintro
            let s' : MiniRustConcState M (ITree.ITree GE GR) :=
              { s with locks := s.locks.set lockId.toNat (.LockedBy tid) }
            iexists k (.ok true), s', (fun P => P (k (.ok true))), Ms, {fun P => P (k (.ok true))}
            rw [BigSepMS.bigSepMS_singleton.to_eq]
            isplit; · ipureintro; exact hbody
            isplit; · ipureintro; rfl
            isplitl [Hk Hlog' Hown]
            · iapply Hk $$ %true [Hlog' Hown]
              isplitl [Hlog'] <;> iassumption
            isplitl [Hts_auth Hlk_interp2 Hslots]
            · unfold concInv
              iexists tags
              isplit; · ipureintro; exact ⟨hlen, hMs⟩
              isplitl [Hts_auth]; · iexact Hts_auth
              isplitl [Hlk_interp2]; · iexact Hlk_interp2
              iexact Hslots
            · iintro %_ $ !> //
          | LockedBy _ =>
            imodintro
            iexists k (.ok false), s, (fun P => P (k (.ok false))), Ms, {fun P => P (k (.ok false))}
            rw [BigSepMS.bigSepMS_singleton.to_eq]
            isplit; · ipureintro; exact hbody
            isplit; · ipureintro; rfl
            isplitl [Hk Hlog]
            · iapply Hk $$ %false Hlog
            isplitl [Hts_auth Hlk_interp Hslots]
            · unfold concInv
              iexists tags
              isplit; · ipureintro; exact ⟨hlen, hMs⟩
              isplitl [Hts_auth]; · iexact Hts_auth
              isplitl [Hlk_interp]; · iexact Hlk_interp
              iexact Hslots
            · iintro %_ $ !> //

    | lockRelease tid lockId =>
      rcases Hhandle with ⟨hcurr, hbody⟩
      dsimp only [miniRustConcH]
      iintro ⟨%h0, Hown, %st, Hlog, Hk⟩ ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      ihave %hlook := par_lock_owner_logical_locked s.locks lockId.toNat tid st $$
        Hlk_interp Hown Hlog
      rcases hlook with ⟨hst, hlt, hphys⟩
      subst hst
      have hnotlt : ¬ lockId < 0 := Int.not_lt.mpr h0
      have hspec : SpecList.get? s.locks lockId = some (.LockedBy tid) := by
        simp [SpecList.get?, hnotlt, hphys]
      rw [hspec] at hbody
      have hne_false : (tid != tid) = false := by simp
      dsimp only at hbody
      rw [hne_false] at hbody
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      split at hbody
      · rcases hbody with ⟨acq, hacq, hblk, HC⟩
        ihave Hup := par_lock_release_contended s.locks lockId.toNat tid (acq : Int) $$
          Hlk_interp Hown Hlog
        imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
          with ⟨%_, Hlk_interp', Hwok, Hlog'⟩
        have hslot_eq : s.pool[acq]'hacq = (.BlockedOnLock lockId, (s.pool[acq]'hacq).2) := by
          cases h : s.pool[acq]'hacq with
          | mk st0 opt0 =>
            have h1 : st0 = .BlockedOnLock lockId := by simpa [h] using hblk
            rw [h1]
        have hsplit := (concSlotsInv_split (GF := GF) 0 acq s.pool tags
          (Nat.zero_le acq) (by simpa using hacq) hlen).mp
        have hslot_a_inv : concSlotInv (GF := GF) acq (s.pool[acq - 0]'(by simpa using hacq))
            (tags[acq - 0]'(by omega)) =
            iprop(thread_status acq (.own (Qp.half 1)) .Running ∗
              ∃ (Q : IProp GF), ⌜tags[acq]'(by omega) = .fromLock lockId Q ∧
                (s.pool[acq]'hacq).2.isSome⌝ ∗ lockClaimVS lockId (acq : Int) Q) := by
          simp only [Nat.sub_zero]
          rw [hslot_eq]
          rfl
        rw [hslot_a_inv] at hsplit
        simp only [Nat.sub_zero] at hsplit
        ihave ⟨⟨Hhalf_a, %Q, ⟨%htag_a, %hsome_a⟩, Hclaim_a⟩, Hback⟩ := hsplit $$ Hslots
        let s' : MiniRustConcState M (ITree.ITree GE GR) := {
          curr := s.curr
          pool := s.pool.set acq (.Enabled, (s.pool[acq]'hacq).2)
          locks := s.locks.set lockId.toNat (.LockedBy (acq : Int))
          curr_in_pool := by simpa [List.length_set] using s.curr_in_pool
          curr_is_none := by
            have hne : acq ≠ s.curr := by
              intro heq; subst heq; rw [s.curr_is_enabled] at hblk; cases hblk
            rw [List.getElem_set_ne hne]; exact s.curr_is_none
          curr_is_enabled := by
            have hne : acq ≠ s.curr := by
              intro heq; subst heq; rw [s.curr_is_enabled] at hblk; cases hblk
            rw [List.getElem_set_ne hne]; exact s.curr_is_enabled
        }
        have hstat' : poolStatuses s'.pool = poolStatuses s.pool := by
          dsimp only [s']
          rw [poolStatuses_set]
          have hst_elem : (poolStatuses s.pool)[acq]'(by simpa using hacq) =
              stateToStatus .Enabled := by
            simp [poolStatuses, hblk]
          rw [← hst_elem, List.set_getElem_self]
        have hpend' : pendingModals s'.pool tags = Ms := by
          rw [hMs]
          exact pendingModals_set_state s.pool tags hlen acq hacq .Enabled
        ihave Hslots' : concSlotsInv (GF := GF) 0 s'.pool tags $$ [Hhalf_a Hwok Hclaim_a Hback]
        · have heq_goal : concSlotsInv (GF := GF) 0 s'.pool tags =
              concSlotsInv (GF := GF) 0 (s.pool.set acq (.Enabled, (s.pool[acq]'hacq).2))
                (tags.set acq (tags[acq]'(by omega))) := by
            dsimp only [s']
            rw [List.set_getElem_self]
          iapply (BIBase.BiEntails.of_eq heq_goal).mpr
          iapply Hback $$ [Hhalf_a Hwok Hclaim_a]
          cases hopt : (s.pool[acq]'hacq).2 with
          | none => rw [hopt] at hsome_a; simp at hsome_a
          | some t_a =>
            dsimp only [concSlotInv]
            rw [htag_a]
            isplitl [Hhalf_a]; · iexact Hhalf_a
            isplitl [Hwok] <;> iassumption
        imodintro
        iexists k (.ok ()), s', (fun P => P (k (.ok ()))), Ms, {fun P => P (k (.ok ()))}
        rw [BigSepMS.bigSepMS_singleton.to_eq]
        isplit; · ipureintro; exact HC
        isplit; · ipureintro; rfl
        isplitl [Hk Hlog']
        · iapply Hk $$ Hlog'
        isplitl [Hts_auth Hlk_interp' Hslots']
        · unfold concInv
          iexists tags
          isplit; · ipureintro; exact ⟨by simp [s', hlen], hpend'.symm⟩
          isplitl [Hts_auth]; · rw [hstat']; iexact Hts_auth
          isplitl [Hlk_interp']; · iexact Hlk_interp'
          iexact Hslots'
        · iintro %_ $ !> //
      · ihave Hup := par_lock_release_uncontended s.locks lockId.toNat tid $$
          Hlk_interp Hown Hlog
        imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
          with ⟨%_, Hlk_interp', Hlog'⟩
        imodintro
        let s' : MiniRustConcState M (ITree.ITree GE GR) :=
          { s with locks := s.locks.set lockId.toNat .Unlocked }
        iexists k (.ok ()), s', (fun P => P (k (.ok ()))), Ms, {fun P => P (k (.ok ()))}
        rw [BigSepMS.bigSepMS_singleton.to_eq]
        isplit; · ipureintro; exact hbody
        isplit; · ipureintro; rfl
        isplitl [Hk Hlog']
        · iapply Hk $$ Hlog'
        isplitl [Hts_auth Hlk_interp' Hslots]
        · unfold concInv
          iexists tags
          isplit; · ipureintro; exact ⟨hlen, hMs⟩
          isplitl [Hts_auth]; · iexact Hts_auth
          isplitl [Hlk_interp']; · iexact Hlk_interp'
          iexact Hslots
        · iintro %_ $ !> //

    | finishBottomFrame tid =>
      rcases Hhandle with ⟨hcurr, hbody⟩
      have htid_nat : tid.toNat = s.curr := by rw [hcurr]; exact Int.toNat_natCast s.curr
      dsimp only [miniRustConcH]
      rw [htid_nat]
      iintro ⟨%hne0, Hconj⟩ ⟨%tags, ⟨%hlen, %hMs⟩, Hts_auth, Hlk_interp, Hslots⟩
      have hbeq_false : (tid == 0) = false := beq_false_of_ne hne0
      rw [hbeq_false] at hbody
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      rcases hbody with ⟨i, t', hi, hget, HC⟩ | ⟨_, HC⟩
      · icases Hconj with ⟨⟨Hrun, Htop⟩, -⟩
        ihave ⟨Hhalf_cur, Hcur_back⟩ := concSlotsInv_split_curr s tags hlen $$ Hslots
        ihave Hup := thread_status_finish (poolStatuses s.pool) s.curr $$ Hts_auth Hhalf_cur Hrun
        imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup
          with ⟨%_, Hts_auth', #Hterm⟩
        imod Htop $$ Hterm with _
        let pool1 := s.pool.set s.curr (.Terminated, none)
        let tags1 := tags.set s.curr ParkTag.normal
        let pool_wake := wakeJoinersPool tid pool1
        ihave Hslots1 : concSlotsInv (GF := GF) 0 pool1 tags1 $$ [Hcur_back]
        · iapply Hcur_back $$ %(.Terminated, none) %ParkTag.normal []
          dsimp only [concSlotInv]
          isplit; · ipureintro; rfl
          iexact Hterm
        ihave Hslots_wake : concSlotsInv (GF := GF) 0 pool_wake tags1 $$ [Hslots1]
        · iapply concSlotsInv_wakeJoiners tid 0 pool1 tags1 $$ [] Hslots1
          rw [htid_nat]; iexact Hterm
        have hstat_wake : poolStatuses pool_wake = (poolStatuses s.pool).set s.curr .Terminated := by
          dsimp only [pool_wake, pool1]
          rw [poolStatuses_wakeJoiners, poolStatuses_set]
          rfl
        have hpend_wake : pendingModals pool_wake tags1 = ∅ ⊎ Ms := by
          rw [disjUnion_empty_left, hMs]
          dsimp only [pool_wake, pool1, tags1]
          rw [pendingModals_wakeJoiners]
          exact pendingModals_set_none_to_none s.pool tags hlen s.curr s.curr_in_pool s.curr_is_none
            .Terminated ParkTag.normal
        have hlen_wake : tags1.length = pool_wake.length := by
          simp [pool_wake, pool1, tags1, hlen]
        iapply (resume_enabled_slot (G := G) (Ms := Ms) (Msn := ∅)
          (C := C) pool_wake tags1 s.locks hlen_wake hpend_wake i t' hi hget HC)
          $$ [] [Hts_auth'] Hlk_interp Hslots_wake
        · rw [BigSepMS.bigSepMS_empty.to_eq]; itrivial
        · rw [hstat_wake]; iexact Hts_auth'
      · icases Hconj with ⟨-, Hnone⟩
        imodintro
        iexists k (.ok none), s, (fun P => P (k (.ok none))), Ms, {fun P => P (k (.ok none))}
        rw [BigSepMS.bigSepMS_singleton.to_eq]
        isplit; · ipureintro; exact HC
        isplit; · ipureintro; rfl
        isplitl [Hnone]; · iexact Hnone
        isplitl [Hts_auth Hlk_interp Hslots]
        · unfold concInv
          iexists tags
          isplit; · ipureintro; exact ⟨hlen, hMs⟩
          isplitl [Hts_auth]; · iexact Hts_auth
          isplitl [Hlk_interp]; · iexact Hlk_interp
          iexact Hslots
        · iintro %_ $ !> //

end ConcLogicalHandler

/-! ## 4. High-Level Join & Lock Invariant Helpers -/

section HighLevelInvariants

private theorem coPset_sub_top (N : Namespace) : ↑N ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

private theorem coPset_subset_top (E : CoPset) : E ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

instance thread_terminated_timeless {GF : BundledGFunctors} [ThreadStatusGS GF] (tid : Nat) :
    Timeless (thread_terminated (GF := GF) tid) := by
  unfold thread_terminated
  infer_instance

private theorem thread_status_running_terminated_absurd {GF : BundledGFunctors} [ThreadStatusGS GF]
    (tid : Nat) (dq : DFrac) :
    ⊢ (thread_status (GF := GF) tid dq .Running -∗ thread_terminated (GF := GF) tid -∗ ⌜False⌝) := by
  unfold thread_terminated
  iintro H1 H2
  ihave %h := thread_status_agree tid dq .discard .Running .Terminated $$ H1 H2
  cases h

/-- Body of the join invariant tying child completion `Q` to `thread_status` and `token`s. -/
def join_inv_body {GF : BundledGFunctors} [ThreadStatusGS GF] [TokenG GF]
    (γ : GName × GName) (tid : Nat) (Q : IProp GF) : IProp GF :=
  iprop(
    thread_status tid (.own (Qp.half 1)) .Running ∨
    (thread_terminated tid ∗ token γ.2 ∗ (Q ∨ token γ.1)))

private theorem later_join_inv_body {GF : BundledGFunctors} [ThreadStatusGS GF] [TokenG GF]
    (γ : GName × GName) (tid : Nat) (Q : IProp GF) :
    ▷ join_inv_body γ tid Q ⊢
      (▷ thread_status tid (.own (Qp.half 1)) .Running) ∨
      (▷ thread_terminated tid ∗ ▷ token γ.2 ∗ ▷ (Q ∨ token γ.1)) := by
  unfold join_inv_body
  iintro H
  ihave Hor := (later_or (PROP := IProp GF)).mp $$ H
  icases Hor with (Hl | Hr)
  · ileft; iexact Hl
  · iright
    ihave ⟨H1, Hr'⟩ := (later_sep (PROP := IProp GF)).mp $$ Hr
    ihave ⟨H2, H3⟩ := (later_sep (PROP := IProp GF)).mp $$ Hr'
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3

private theorem later_join_disj {GF : BundledGFunctors} [TokenG GF]
    (γ₁ : GName) (Q : IProp GF) :
    ▷ (Q ∨ token γ₁) ⊢ ▷ Q ∨ ▷ token γ₁ :=
  later_or.mp

private theorem later_par_lock_inv {GF : BundledGFunctors} [ParLockGS GF]
    (lid : Nat) (R : IProp GF) :
    ▷ par_lock_inv lid R ⊢
      (∃ owner : ThreadId, ▷ par_lock_logical lid (.LockedBy owner)) ∨
      (▷ par_lock_logical lid .Unlocked ∗ ▷ R) := by
  unfold par_lock_inv
  iintro H
  ihave Hor := (later_or (PROP := IProp GF)).mp $$ H
  icases Hor with (Hl | Hr)
  · ileft; iapply (later_exists (PROP := IProp GF)).mpr; iexact Hl
  · iright; iapply (later_sep (PROP := IProp GF)).mp; iexact Hr

/-- Persistent join invariant with impredicative postcondition `Q`. -/
def join_inv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [ThreadStatusGS GF] [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid : Nat) (Q : IProp GF) : IProp GF :=
  inv N (join_inv_body γ tid Q)

instance join_inv_persistent {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [ThreadStatusGS GF] [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid : Nat) (Q : IProp GF) :
    Persistent (join_inv N γ tid Q) := by
  unfold join_inv
  infer_instance

/-- Parent/joiner capability to join `tid` and claim `▷ Q`. -/
def join_handle {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [ThreadStatusGS GF] [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid : ThreadId) (Q : IProp GF) : IProp GF :=
  iprop(⌜0 ≤ tid⌝ ∗ join_inv N γ tid.toNat Q ∗ token γ.1)

/-- Child thread obligation to fulfill `Q` upon `.finishBottomFrame`. -/
def finish_oblig {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [ThreadStatusGS GF] [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid : ThreadId) (Q : IProp GF) : IProp GF :=
  iprop(⌜tid ≠ 0⌝ ∗ join_inv N γ tid.toNat Q ∗ token γ.2)

/-- Claim `▷ Q` from `join_handle` once `thread_terminated target.toNat` is observed. -/
theorem join_claim {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [ThreadStatusGS GF] [TokenG GF]
    (N : Namespace) (γ : GName × GName) (target : ThreadId) (Q : IProp GF) :
    ⊢ join_handle N γ target Q -∗ thread_terminated target.toNat ={⊤}=∗ ▷ Q := by
  unfold join_handle join_inv
  iintro ⟨_, #Hinv, Hjoin⟩ #Hterm
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hinv with ⟨Hbody, Hclose⟩
  icases (later_join_inv_body γ target.toNat Q) $$ Hbody with (Hrun | ⟨Hterm', Hfin', HQor⟩)
  · imod Hrun
    ihave %hcontra := thread_status_running_terminated_absurd target.toNat (.own (Qp.half 1)) $$
      Hrun Hterm
    cases hcontra
  · icases (later_join_disj γ.1 Q) $$ HQor with (HQ | Hjoin')
    · imod Hclose $$ [Hterm' Hfin' Hjoin]
      · unfold join_inv_body
        iright
        isplitl [Hterm']; · iexact Hterm'
        isplitl [Hfin']; · iexact Hfin'
        iright; imodintro; iexact Hjoin
      imodintro; iexact HQ
    · imod Hjoin'
      ihave %hcontra := token_exclusive γ.1 $$ [Hjoin Hjoin']
      · isplitl [Hjoin] <;> iassumption
      cases hcontra

/-- Claim ownership of lock `lid` (`par_lock_owner` and `▷ R`) upon wake-up
from `.BlockedOnLock lid` with `par_lock_woken lid.toNat tid`. -/
theorem par_lock_claim_woken {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ParLockGS GF]
    (N : Namespace) (lid : LockId) (tid : ThreadId) (R : IProp GF) :
    ⊢ is_par_lock N lid.toNat R -∗
      lockClaimVS lid tid iprop(par_lock_owner lid.toNat tid ∗ ▷ R) := by
  unfold is_par_lock lockClaimVS
  iintro #Hlock Hwok %physLocks Hinterp
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_par_lock_inv lid.toNat R) $$ Hinv with (⟨%owner, Hlog_l⟩ | ⟨Hlog_u, HR⟩)
  · imod Hlog_l
    ihave %hcontra := par_lock_woken_logical_unlocked physLocks lid.toNat tid (.LockedBy owner) $$
      Hinterp Hwok Hlog_l
    cases hcontra.1
  · imod Hlog_u
    ihave Hup := par_lock_claim physLocks lid.toNat tid $$ Hinterp Hwok Hlog_u
    imod (BIUpdateFUpdate.fupd_of_bupd (E := ⊤ \ ↑N) (P := _)) $$ Hup
      with ⟨Hinterp', Hown, Hlog'⟩
    imod Hclose $$ [Hlog']
    · imodintro; unfold par_lock_inv; ileft; iexists tid; iexact Hlog'
    imodintro
    isplitl [Hinterp']; · iexact Hinterp'
    isplitl [Hown]; · iexact Hown
    iexact HR

end HighLevelInvariants

/-! ## 5. `WPi` Rules for `miniRustConcE` -/

section ConcWpiRules

variable {M : Type} [Memory M]
  {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
  {E : ITree.Effect.{0}} {H : IrisITree.IHandler (IProp GF) E}
  [miniRustConcE M -< E] [InH (miniRustConcH M) H]

/-- `WPi` rule for `.yield tid`: yields at mask `⊤` and resumes at mask `⊤`. -/
theorem wpi_conc_yield (tid : ThreadId) (Φ : Unit → IProp GF) :
    Φ () -∗
    WPi ((miniRustConcE M).trigger (.yield tid)) @> H; ⊤ {{ Φ }} := by
  iintro HΦ
  iapply (wpi_trigger (H' := miniRustConcH M))
  dsimp only [miniRustConcH]
  iapply fupd_mask_intro_subseteq (by simp)
  iapply fupd_mask_intro_subseteq (by simp) $$ HΦ

/-- `WPi` rule for `.block tid .Enabled`. -/
theorem wpi_conc_block_enabled (tid : ThreadId) (Φ : Option Unit → IProp GF) :
    (Φ (some ()) ∧ Φ none) -∗
    WPi ((miniRustConcE M).trigger (.block tid .Enabled)) @> H; ⊤ {{ Φ }} := by
  iintro Hconj
  iapply (wpi_trigger (H' := miniRustConcH M))
  dsimp only [miniRustConcH]
  iapply fupd_mask_intro_subseteq (by simp)
  isplit
  · icases Hconj with ⟨Hok, -⟩
    iapply fupd_mask_intro_subseteq (by simp) $$ Hok
  · icases Hconj with ⟨-, Hnone⟩
    iapply fupd_mask_intro_subseteq (by simp) $$ Hnone

/-- Low-level `WPi` rule for `.block tid (.BlockedOnJoin target)` exposing `thread_terminated`. -/
theorem wpi_conc_block_join_raw (tid target : ThreadId) (Φ : Option Unit → IProp GF) :
    ((thread_terminated target.toNat -∗ Φ (some ())) ∧ Φ none) -∗
    WPi ((miniRustConcE M).trigger (.block tid (.BlockedOnJoin target))) @> H; ⊤ {{ Φ }} := by
  iintro Hconj
  iapply (wpi_trigger (H' := miniRustConcH M))
  dsimp only [miniRustConcH]
  iapply fupd_mask_intro_subseteq (by simp)
  isplit
  · icases Hconj with ⟨Hok, -⟩
    iintro #Hterm
    iapply fupd_mask_intro_subseteq (by simp)
    iapply Hok $$ Hterm
  · icases Hconj with ⟨-, Hnone⟩
    iapply fupd_mask_intro_subseteq (by simp) $$ Hnone

/-- High-level `WPi` rule for `.block tid (.BlockedOnJoin target)`: consumes `join_handle` on
wake-up and claims `▷ Q` via `join_claim`. -/
theorem wpi_conc_block_join [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid target : ThreadId)
    (Q : IProp GF) (Φ : Option Unit → IProp GF) :
    join_handle N γ target Q -∗
    ((▷ Q -∗ Φ (some ())) ∧ Φ none) -∗
    WPi ((miniRustConcE M).trigger (.block tid (.BlockedOnJoin target))) @> H; ⊤ {{ Φ }} := by
  iintro Hjh Hconj
  iapply wpi_fupd
  iapply (wpi_conc_block_join_raw (M := M) (H := H))
  isplit
  · icases Hconj with ⟨Hok, -⟩
    iintro #Hterm
    imod (join_claim N γ target Q) $$ Hjh Hterm with HQ
    imodintro
    iapply Hok $$ HQ
  · icases Hconj with ⟨-, Hnone⟩
    imodintro
    iexact Hnone

/-- Low-level `WPi` rule for `.block tid (.BlockedOnLock lid)` with an arbitrary claiming
view shift `lockClaimVS lid tid Q`. -/
theorem wpi_conc_block_lock_raw (tid : ThreadId) (lid : LockId)
    (Q : IProp GF) (Φ : Option Unit → IProp GF) :
    ((lockClaimVS lid tid Q ∗ (Q -∗ Φ (some ()))) ∧ Φ none) -∗
    WPi ((miniRustConcE M).trigger (.block tid (.BlockedOnLock lid))) @> H; ⊤ {{ Φ }} := by
  iintro Hconj
  iapply (wpi_trigger (H' := miniRustConcH M))
  dsimp only [miniRustConcH]
  iapply fupd_mask_intro_subseteq (by simp)
  isplit
  · icases Hconj with ⟨⟨Hcl, Hok⟩, -⟩
    iexists Q
    isplitl [Hcl]; · iexact Hcl
    iintro HQ
    iapply fupd_mask_intro_subseteq (by simp)
    iapply Hok $$ HQ
  · icases Hconj with ⟨-, Hnone⟩
    iapply fupd_mask_intro_subseteq (by simp) $$ Hnone

/-- High-level `WPi` rule for `.block tid (.BlockedOnLock lid)` backed by `is_par_lock`:
upon wake-up receives `par_lock_owner lid.toNat tid` and `▷ R`. -/
theorem wpi_conc_block_lock (N : Namespace) (tid : ThreadId) (lid : LockId)
    (R : IProp GF) (Φ : Option Unit → IProp GF) :
    is_par_lock N lid.toNat R -∗
    ((par_lock_owner lid.toNat tid -∗ ▷ R -∗ Φ (some ())) ∧ Φ none) -∗
    WPi ((miniRustConcE M).trigger (.block tid (.BlockedOnLock lid))) @> H; ⊤ {{ Φ }} := by
  iintro #Hlock Hconj
  iapply (wpi_conc_block_lock_raw (M := M) (H := H) tid lid
    iprop(par_lock_owner lid.toNat tid ∗ ▷ R))
  isplit
  · icases Hconj with ⟨Hok, -⟩
    isplitr [Hok]
    · iapply par_lock_claim_woken $$ Hlock
    · iintro ⟨Hown, HR⟩
      iapply Hok $$ Hown HR
  · icases Hconj with ⟨-, Hnone⟩
    iexact Hnone

/-- Low-level `WPi` rule for `.spawn tid` consuming `thread_count n` and exposing the
child's half `thread_status n (.own (Qp.half 1)) .Running`. -/
theorem wpi_conc_spawn_raw {R : Type} (Ms Me : CoPset) (tid : ThreadId) (n : Nat)
    (k : SpawnResult → ITree.ITree E R) (Φ : R → IProp GF) :
    thread_count n -∗
    (⌜0 < n⌝ -∗ thread_count (n + 1) -∗
      thread_status n (.own (Qp.half 1)) .Running ={Ms}=∗
      WPi (k (.parent (n : Int))) @> H; Ms, Me {{ Φ }} ∗
      WPi (k (.child (n : Int))) @> H; ⊤ {{ _v, False }}) -∗
    WPi ((miniRustConcE M).trigger (.spawn tid) >>= k) @> H; Ms, Me {{ Φ }} := by
  iintro Hcnt Hk
  iapply (wpi_trigger_bind (H' := miniRustConcH M))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [miniRustConcH]
  iexists n
  isplitl [Hcnt]; · iexact Hcnt
  iintro %hgt Hcnt' Hhalf
  imod Hmask
  imod Hk $$ %hgt Hcnt' Hhalf with ⟨Hpar, Hch⟩
  imod (fupd_wpi_empty (H := H) (Ms := Ms) (Me := Me) (t := k (.parent (n : Int))) Φ).mp $$ Hpar
    with Hpar0
  imodintro
  isplitl [Hpar0]; · iexact Hpar0
  ihave Hch' := wpi_mask_mono_end (H := H) (Ms := ⊤) (Me := ⊤) (Me' := Me)
    (k (.child (n : Int))) (fun _ => iprop(False)) (coPset_subset_top Me) $$ Hch
  iapply (fupd_wpi_empty (H := H) (Ms := ⊤) (Me := Me) (t := k (.child (n : Int)))
    (fun _ => iprop(False))).mp $$ Hch'

/-- High-level `WPi` rule for `.spawn tid`: consumes `thread_count n`, allocates `join_inv`,
passes `finish_oblig` to the child thread and `join_handle` + `thread_count (n + 1)` to the parent. -/
theorem wpi_conc_spawn [TokenG GF] {R : Type} (Ms Me : CoPset)
    (N : Namespace) (tid : ThreadId) (n : Nat)
    (Q : ThreadId → IProp GF)
    (k : SpawnResult → ITree.ITree E R) (Φ : R → IProp GF) :
    thread_count n -∗
    (∀ γ, ⌜0 < n⌝ -∗ finish_oblig N γ (n : Int) (Q (n : Int)) -∗
      WPi (k (.child (n : Int))) @> H; ⊤ {{ _v, False }}) -∗
    (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) -∗
      WPi (k (.parent (n : Int))) @> H; Ms, Me {{ Φ }}) -∗
    WPi ((miniRustConcE M).trigger (.spawn tid) >>= k) @> H; Ms, Me {{ Φ }} := by
  iintro Hcnt Hchild Hparent
  iapply (wpi_conc_spawn_raw (M := M) (H := H) Ms Me tid n k Φ) $$ Hcnt
  iintro %hgt Hcnt' Hhalf
  have hn_nat : (n : Int).toNat = n := Int.toNat_natCast n
  have hge0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have hne0 : (n : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hgt)
  imod (token_alloc (GF := GF)) with ⟨%γ_join, Hjoin⟩
  imod (token_alloc (GF := GF)) with ⟨%γ_fin, Hfin⟩
  let γ : GName × GName := (γ_join, γ_fin)
  imod (inv_alloc N Ms (join_inv_body γ n (Q (n : Int)))) $$ [Hhalf] with #Hinv
  · imodintro; unfold join_inv_body; ileft; iexact Hhalf
  imodintro
  isplitl [Hparent Hcnt' Hjoin]
  · iapply Hparent $$ %γ %hgt Hcnt' [Hjoin]
    unfold join_handle join_inv
    isplit; · ipureintro; exact hge0
    isplit; · rw [hn_nat]; iexact Hinv
    iexact Hjoin
  · iapply Hchild $$ %γ %hgt [Hfin]
    unfold finish_oblig join_inv
    isplit; · ipureintro; exact hne0
    isplit; · rw [hn_nat]; iexact Hinv
    iexact Hfin

/-- Low-level `WPi` rule for `.join tid target` at arbitrary masks `Ms, Me`. -/
theorem wpi_conc_join_raw (Ms Me : CoPset) (tid target : ThreadId)
    (dq : DFrac) (st : ThreadStatus) (Φ : Except TerminationInfo Bool → IProp GF) :
    ⌜0 ≤ target⌝ -∗
    thread_status target.toNat dq st -∗
    (thread_status target.toNat dq st -∗
      ∀ done : Bool,
        (match done with | true => thread_terminated target.toNat | false => emp) ={Ms, Me}=∗
          Φ (.ok done)) -∗
    WPi ((miniRustConcE M).trigger (.join tid target)) @> H; Ms, Me {{ Φ }} := by
  iintro %h0 Hts Hk
  iapply (wpi_trigger (H' := miniRustConcH M))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [miniRustConcH]
  isplit; · ipureintro; exact h0
  iexists dq, st
  isplitl [Hts]; · iexact Hts
  iintro Hts' %done Hterm
  imod Hmask
  iapply Hk $$ Hts' %done Hterm

/-- High-level `WPi` rule for `.join tid target` backed by `join_handle`:
returns `▷ Q` when `done = true` and preserves `join_handle` when `done = false`. -/
theorem wpi_conc_join [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid target : ThreadId)
    (Q : IProp GF) (Φ : Except TerminationInfo Bool → IProp GF) :
    join_handle N γ target Q -∗
    (∀ done : Bool,
      (match done with | true => ▷ Q | false => join_handle N γ target Q) -∗
        Φ (.ok done)) -∗
    WPi ((miniRustConcE M).trigger (.join tid target)) @> H; ⊤ {{ Φ }} := by
  iintro Hjh Hcont
  ihave ⟨%h0, #Hinv, Hjoin⟩ :
      iprop(⌜0 ≤ target⌝ ∗ inv N (join_inv_body γ target.toNat Q) ∗ token γ.1) $$ [Hjh]
  · unfold join_handle join_inv; iexact Hjh
  iapply (fupd_wpi_fupd (⊤ \ ↑N) (⊤ \ ↑N))
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hinv with ⟨Hbody, Hclose⟩
  icases (later_join_inv_body γ target.toNat Q) $$ Hbody with (Hrun | ⟨Hterm, Hfin, HQor⟩)
  · imod Hrun
    imodintro
    iapply (wpi_conc_join_raw (M := M) (H := H) (⊤ \ ↑N) (⊤ \ ↑N) tid target
      (.own (Qp.half 1)) .Running) $$ %h0 Hrun
    iintro Hrun' %done Hdone
    imodintro
    imod Hclose $$ [Hrun']
    · imodintro; unfold join_inv_body; ileft; iexact Hrun'
    cases done with
    | false =>
      imodintro
      iapply Hcont $$ %false [Hjoin]
      unfold join_handle join_inv
      isplit; · ipureintro; exact h0
      isplit; · iexact Hinv
      iexact Hjoin
    | true =>
      imod (join_claim N γ target Q) $$ [Hjoin] Hdone with HQ
      · unfold join_handle join_inv
        isplit; · ipureintro; exact h0
        isplit; · iexact Hinv
        iexact Hjoin
      imodintro
      iapply Hcont $$ %true HQ
  · imod Hterm
    imodintro
    iapply (wpi_conc_join_raw (M := M) (H := H) (⊤ \ ↑N) (⊤ \ ↑N) tid target
      .discard .Terminated) $$ %h0 [Hterm]
    · unfold thread_terminated; iexact Hterm
    · iintro Hterm' %done Hdone
      imodintro
      imod Hclose $$ [Hterm' Hfin HQor]
      · unfold join_inv_body
        iright
        isplitl [Hterm']; · imodintro; unfold thread_terminated; iexact Hterm'
        isplitl [Hfin]; · iexact Hfin
        iexact HQor
      cases done with
      | false =>
        imodintro
        iapply Hcont $$ %false [Hjoin]
        unfold join_handle join_inv
        isplit; · ipureintro; exact h0
        isplit; · iexact Hinv
        iexact Hjoin
      | true =>
        imod (join_claim N γ target Q) $$ [Hjoin] Hdone with HQ
        · unfold join_handle join_inv
          isplit; · ipureintro; exact h0
          isplit; · iexact Hinv
          iexact Hjoin
        imodintro
        iapply Hcont $$ %true HQ

/-- Low-level `WPi` rule for `.lockCreate tid` at arbitrary masks `Ms, Me`. -/
theorem wpi_conc_lockCreate_raw (Ms Me : CoPset) (tid : ThreadId) (n : Nat)
    (Φ : LockId → IProp GF) :
    par_lock_count n -∗
    (par_lock_count (n + 1) -∗ par_lock_logical n .Unlocked ={Ms, Me}=∗ Φ (n : Int)) -∗
    WPi ((miniRustConcE M).trigger (.lockCreate tid)) @> H; Ms, Me {{ Φ }} := by
  iintro Hcnt Hk
  iapply (wpi_trigger (H' := miniRustConcH M))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [miniRustConcH]
  iexists n
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt' Hlog
  imod Hmask
  iapply Hk $$ Hcnt' Hlog

/-- High-level `WPi` rule for `.lockCreate tid`: consumes `par_lock_count n` and `▷ R`,
allocates `is_par_lock N n R`, and returns `par_lock_count (n + 1)` and `is_par_lock N n R`. -/
theorem wpi_conc_lockCreate (Ms Me : CoPset) (N : Namespace) (tid : ThreadId)
    (n : Nat) (R : IProp GF) (Φ : LockId → IProp GF) :
    par_lock_count n -∗
    ▷ R -∗
    (par_lock_count (n + 1) -∗ is_par_lock N n R ={Ms, Me}=∗ Φ (n : Int)) -∗
    WPi ((miniRustConcE M).trigger (.lockCreate tid)) @> H; Ms, Me {{ Φ }} := by
  iintro Hcnt HR Hk
  iapply (wpi_conc_lockCreate_raw (M := M) (H := H) Ms Me tid n Φ) $$ Hcnt
  iintro Hcnt' Hlog
  imod (inv_alloc N Ms (par_lock_inv n R)) $$ [HR Hlog] with #Hlock
  · unfold par_lock_inv
    iright
    isplitl [Hlog]; · imodintro; iexact Hlog
    iexact HR
  unfold is_par_lock
  iapply Hk $$ Hcnt' Hlock

/-- Low-level `WPi` rule for `.lockAcquire tid lockId` at arbitrary masks `Ms, Me`. -/
theorem wpi_conc_lockAcquire_raw (Ms Me : CoPset) (tid : ThreadId) (lockId : LockId)
    (st : LockState) (Φ : Except TerminationInfo Bool → IProp GF) :
    ⌜0 ≤ lockId⌝ -∗
    par_lock_logical lockId.toNat st -∗
    (match st with
     | .Unlocked =>
       ∀ acq : Bool,
         (match acq with
          | true => par_lock_logical lockId.toNat (.LockedBy tid) ∗ par_lock_owner lockId.toNat tid
          | false => par_lock_logical lockId.toNat .Unlocked) ={Ms, Me}=∗
           Φ (.ok acq)
     | .LockedBy _ =>
       par_lock_logical lockId.toNat st ={Ms, Me}=∗ Φ (.ok false)) -∗
    WPi ((miniRustConcE M).trigger (.lockAcquire tid lockId)) @> H; Ms, Me {{ Φ }} := by
  iintro %h0 Hlog Hk
  iapply (wpi_trigger (H' := miniRustConcH M))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [miniRustConcH]
  isplit; · ipureintro; exact h0
  iexists st
  isplitl [Hlog]; · iexact Hlog
  cases st with
  | Unlocked =>
    iintro %acq Hres
    imod Hmask
    iapply Hk $$ %acq Hres
  | LockedBy _ =>
    iintro Hlog'
    imod Hmask
    iapply Hk $$ Hlog'

/-- High-level `WPi` rule for `.lockAcquire tid lockId` backed by `is_par_lock`:
returns `par_lock_owner lockId.toNat tid ∗ ▷ R` when `acq = true`, and `emp` when `acq = false`. -/
theorem wpi_conc_lockAcquire (N : Namespace) (tid : ThreadId) (lockId : LockId)
    (R : IProp GF) (Φ : Except TerminationInfo Bool → IProp GF) :
    ⌜0 ≤ lockId⌝ -∗
    is_par_lock N lockId.toNat R -∗
    (∀ acq : Bool,
      (match acq with
       | true => par_lock_owner lockId.toNat tid ∗ ▷ R
       | false => emp) -∗ Φ (.ok acq)) -∗
    WPi ((miniRustConcE M).trigger (.lockAcquire tid lockId)) @> H; ⊤ {{ Φ }} := by
  unfold is_par_lock
  iintro %h0 #Hlock Hcont
  iapply (fupd_wpi_fupd (⊤ \ ↑N) (⊤ \ ↑N))
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_par_lock_inv lockId.toNat R) $$ Hinv with (⟨%owner, Hlog⟩ | ⟨Hlog, HR⟩)
  · imod Hlog
    imodintro
    iapply (wpi_conc_lockAcquire_raw (M := M) (H := H) (⊤ \ ↑N) (⊤ \ ↑N) tid lockId
      (.LockedBy owner)) $$ %h0 Hlog
    iintro Hlog'
    imodintro
    imod Hclose $$ [Hlog']
    · imodintro; unfold par_lock_inv; ileft; iexists owner; iexact Hlog'
    imodintro
    iapply Hcont $$ %false
    itrivial
  · imod Hlog
    imodintro
    iapply (wpi_conc_lockAcquire_raw (M := M) (H := H) (⊤ \ ↑N) (⊤ \ ↑N) tid lockId
      .Unlocked) $$ %h0 Hlog
    iintro %acq Hres
    imodintro
    cases acq with
    | true =>
      icases Hres with ⟨Hlog', Hown⟩
      imod Hclose $$ [Hlog']
      · imodintro; unfold par_lock_inv; ileft; iexists tid; iexact Hlog'
      imodintro
      iapply Hcont $$ %true [Hown HR]
      isplitl [Hown] <;> iassumption
    | false =>
      imod Hclose $$ [Hres HR]
      · unfold par_lock_inv
        iright
        isplitl [Hres]; · imodintro; iexact Hres
        iexact HR
      imodintro
      iapply Hcont $$ %false
      itrivial

/-- Low-level `WPi` rule for `.lockRelease tid lockId` at arbitrary masks `Ms, Me`. -/
theorem wpi_conc_lockRelease_raw (Ms Me : CoPset) (tid : ThreadId) (lockId : LockId)
    (st : LockState) (Φ : Except TerminationInfo Unit → IProp GF) :
    ⌜0 ≤ lockId⌝ -∗
    par_lock_owner lockId.toNat tid -∗
    par_lock_logical lockId.toNat st -∗
    (par_lock_logical lockId.toNat .Unlocked ={Ms, Me}=∗ Φ (.ok ())) -∗
    WPi ((miniRustConcE M).trigger (.lockRelease tid lockId)) @> H; Ms, Me {{ Φ }} := by
  iintro %h0 Hown Hlog Hk
  iapply (wpi_trigger (H' := miniRustConcH M))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [miniRustConcH]
  isplit; · ipureintro; exact h0
  isplitl [Hown]; · iexact Hown
  iexists st
  isplitl [Hlog]; · iexact Hlog
  iintro Hlog'
  imod Hmask
  iapply Hk $$ Hlog'

/-- High-level `WPi` rule for `.lockRelease tid lockId` backed by `is_par_lock`:
consumes `par_lock_owner lockId.toNat tid` and `▷ R`. -/
theorem wpi_conc_lockRelease (N : Namespace) (tid : ThreadId) (lockId : LockId)
    (R : IProp GF) (Φ : Except TerminationInfo Unit → IProp GF) :
    ⌜0 ≤ lockId⌝ -∗
    is_par_lock N lockId.toNat R -∗
    par_lock_owner lockId.toNat tid -∗
    ▷ R -∗
    Φ (.ok ()) -∗
    WPi ((miniRustConcE M).trigger (.lockRelease tid lockId)) @> H; ⊤ {{ Φ }} := by
  unfold is_par_lock
  iintro %h0 #Hlock Hown HR Hϕ
  iapply (fupd_wpi_fupd (⊤ \ ↑N) (⊤ \ ↑N))
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_par_lock_inv lockId.toNat R) $$ Hinv with (⟨%owner, Hlog⟩ | ⟨Hlog, _⟩)
  · imod Hlog
    imodintro
    iapply (wpi_conc_lockRelease_raw (M := M) (H := H) (⊤ \ ↑N) (⊤ \ ↑N) tid lockId
      (.LockedBy owner)) $$ %h0 Hown Hlog
    iintro Hlog'
    imodintro
    imod Hclose $$ [Hlog' HR]
    · unfold par_lock_inv
      iright
      isplitl [Hlog']; · imodintro; iexact Hlog'
      iexact HR
    imodintro
    iexact Hϕ
  · imod Hlog
    imodintro
    iapply (wpi_conc_lockRelease_raw (M := M) (H := H) (⊤ \ ↑N) (⊤ \ ↑N) tid lockId
      .Unlocked) $$ %h0 Hown Hlog
    iintro Hlog'
    imodintro
    imod Hclose $$ [Hlog' HR]
    · unfold par_lock_inv
      iright
      isplitl [Hlog']; · imodintro; iexact Hlog'
      iexact HR
    imodintro
    iexact Hϕ

/-- Low-level `WPi` rule for `.finishBottomFrame tid`. -/
theorem wpi_conc_finishBottomFrame_raw (Ms : CoPset) (tid : ThreadId)
    (Φ : Except TerminationInfo (Option Unit) → IProp GF) :
    ⌜tid ≠ 0⌝ -∗
    ((thread_status tid.toNat (.own (Qp.half 1)) .Running ∗
      (thread_terminated tid.toNat ={Ms, ⊤}=∗ True)) ∧
     (|={Ms, ⊤}=> Φ (.ok none))) -∗
    WPi ((miniRustConcE M).trigger (.finishBottomFrame tid)) @> H; Ms, ⊤ {{ Φ }} := by
  iintro %hne Hconj
  iapply (wpi_trigger (H' := miniRustConcH M))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [miniRustConcH]
  isplit; · ipureintro; exact hne
  isplit
  · icases Hconj with ⟨⟨Hrun, Htop⟩, -⟩
    isplitl [Hrun]; · iexact Hrun
    iintro #Hterm
    imod Hmask
    iapply Htop $$ Hterm
  · icases Hconj with ⟨-, Hnone⟩
    imod Hmask
    iexact Hnone

/-- High-level `WPi` rule for `.finishBottomFrame tid` backed by `finish_oblig`:
fulfills `▷ Q` into `join_inv` and requires `Φ (.ok none)` for the deadlock case. -/
theorem wpi_conc_finishBottomFrame [TokenG GF]
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (Q : IProp GF) (Φ : Except TerminationInfo (Option Unit) → IProp GF) :
    finish_oblig N γ tid Q -∗
    ▷ Q -∗
    Φ (.ok none) -∗
    WPi ((miniRustConcE M).trigger (.finishBottomFrame tid)) @> H; ⊤ {{ Φ }} := by
  unfold finish_oblig join_inv
  iintro ⟨%hne0, #Hinv, Hfin⟩ HQ Hdead
  iapply (fupd_wpi_fupd (⊤ \ ↑N) ⊤)
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hinv with ⟨Hbody, Hclose⟩
  icases (later_join_inv_body γ tid.toNat Q) $$ Hbody with (Hrun | ⟨_, Hfin', _⟩)
  · imod Hrun
    imodintro
    iapply (wpi_conc_finishBottomFrame_raw (M := M) (H := H) (⊤ \ ↑N) tid) $$ %hne0
    isplit
    · isplitl [Hrun]; · iexact Hrun
      iintro #Hterm
      imod Hclose $$ [Hfin HQ]
      · unfold join_inv_body
        iright
        isplit; · imodintro; iexact Hterm
        isplitl [Hfin]; · imodintro; iexact Hfin
        ileft; iexact HQ
      imodintro
      itrivial
    · imod Hclose $$ [Hrun]
      · imodintro; unfold join_inv_body; ileft; iexact Hrun
      imodintro
      imodintro
      iexact Hdead
  · imod Hfin'
    ihave %hcontra := token_exclusive γ.2 $$ [Hfin Hfin']
    · isplitl [Hfin] <;> iassumption
    cases hcontra

end ConcWpiRules

end MiniRust.Iris
