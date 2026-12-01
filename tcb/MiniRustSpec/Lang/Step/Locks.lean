import MiniRustSpec.Lang.MachineState

namespace MiniRust

open Specr

namespace Machine

/-- Allocate a new unlocked system lock and return its `LockId` (`spec/lang/step/locks.md`). -/
def lockCreate {M : Type} [Memory M] (self : Machine M) : LockId × Machine M :=
  let id := SpecList.len self.locks
  (id, { self with locks := SpecList.push self.locks .Unlocked })

/-- Attempt to acquire `lock_id`, blocking the active thread if already held (`spec/lang/step/locks.md`). -/
def lockAcquire {M : Type} [Memory M] (self : Machine M) (lock_id : LockId) :
    ResultPanicM (Machine M) := do
  let active := self.active_thread
  let some lock := SpecList.get? self.locks lock_id
    | throwUb "acquiring non-existing lock"
  match lock with
  | .Unlocked =>
    let ((), locks') ← SpecList.mutateAtM self.locks lock_id (fun _ => pure ((), .LockedBy active))
    return { self with locks := locks' }
  | .LockedBy _ =>
    let ((), threads') ← SpecList.mutateAtM self.threads active (fun thread =>
      pure ((), { thread with state := .BlockedOnLock lock_id }))
    return { self with threads := threads' }

/-- Release `lock_id`, nondeterministically waking one blocked waiter if any (`spec/lang/step/locks.md`). -/
def lockRelease {M : Type} [inst : Memory M] (self : Machine M) (lock_id : LockId) :
    NdResultM inst.Provenance (Machine M) := do
  let active := self.active_thread
  let some lock := SpecList.get? self.locks lock_id
    | throwUb "releasing non-existing lock"
  match lock with
  | .LockedBy thread_id =>
    if thread_id != active then
      throwUb "releasing non-acquired lock"
    if self.threads.any (fun thread => thread.state == .BlockedOnLock lock_id) then
      let distr : IntDistribution := {
        start := 0
        «end» := SpecList.len self.threads
        divisor := 1
      }
      let acquirer_id : ThreadId ← liftM (pickInt (Prov := inst.Provenance) distr fun id =>
        match SpecList.get? self.threads id with
        | some thread => thread.state == .BlockedOnLock lock_id
        | none => false)
      let ((), threads') ← SpecList.mutateAtM self.threads acquirer_id (fun thread =>
        pure ((), { thread with state := .Enabled }))
      let ((), locks') ← SpecList.mutateAtM self.locks lock_id (fun _ =>
        pure ((), .LockedBy acquirer_id))
      return { self with threads := threads', locks := locks' }
    else
      let ((), locks') ← SpecList.mutateAtM self.locks lock_id (fun _ =>
        pure ((), .Unlocked))
      return { self with locks := locks' }
  | .Unlocked =>
    throwUb "releasing non-acquired lock"

end Machine

end MiniRust
