import MiniRust.Iris.ConcLogic
import MiniRust.Iris.ParConcGhost

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.ORA
  Specr MiniRust

/-! ## 1. Parallel `ConcSig` Logical Handler (`parConc_iHandler`) -/

section ParConcHandler

/-- Multi-threaded logical concurrency handler for `ConcSig M`, parameterized by:
- `SpawnOblig : ThreadId → Thread M → IProp GF` (strictly positive!),
- `tid : ThreadId` (currently executing thread). -/
def parConc_iHandler (M : Type) [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread M → IProp GF)
    (tid : ThreadId) : iHandler (ConcSig M) GF where
  handle
    | .spawn initFrame, Φ =>
      iprop(∃ (E : CoPset), |={⊤, E}=> ∃ (n : Nat),
        thread_count n ∗
        (⌜0 < n⌝ -∗ thread_count (n + 1) -∗ thread_status n (.own (Qp.half 1)) .Running ={E, ⊤}=∗
          (SpawnOblig (n : Int) { stack := [initFrame], state := .Enabled, unwind_payloads := [] } ∗
            Φ (n : Int))))
    | .join target, Φ =>
      iprop(∃ (E : CoPset), |={⊤, E}=> ⌜0 ≤ target⌝ ∗ ∃ (dq : DFrac) (st : ThreadStatus),
        thread_status target.toNat dq st ∗
          (thread_status target.toNat dq st ={E, ⊤}=∗
            (∀ done : Bool,
              (match done with | true => thread_terminated target.toNat | false => emp) -∗
                |={⊤}=> Φ done)))
    | .lockCreate, Φ =>
      iprop(∃ (E : CoPset), |={⊤, E}=> ∃ (n : Nat),
        par_lock_count n ∗
        (par_lock_count (n + 1) -∗ par_lock_logical n .Unlocked ={E, ⊤}=∗ Φ (n : Int)))
    | .lockAcquire lockId, Φ =>
      iprop(∃ (E : CoPset), |={⊤, E}=> ⌜0 ≤ lockId⌝ ∗ ∃ (st : LockState),
        par_lock_logical lockId.toNat st ∗
          match st with
          | .Unlocked =>
            ∀ acq : Bool,
              (match acq with
               | true => par_lock_logical lockId.toNat (.LockedBy tid)
               | false => par_lock_logical lockId.toNat .Unlocked) ={E, ⊤}=∗
                ((match acq with | true => par_lock_owner lockId.toNat tid | false => emp) -∗ Φ acq)
          | .LockedBy _ =>
            par_lock_logical lockId.toNat st ={E, ⊤}=∗ Φ false)
    | .lockRelease lockId, Φ =>
      iprop(⌜0 ≤ lockId⌝ ∗ par_lock_owner lockId.toNat tid ∗
        ∃ (E : CoPset), |={⊤, E}=> ∃ (st : LockState),
          par_lock_logical lockId.toNat st ∗
            (par_lock_logical lockId.toNat .Unlocked ={E, ⊤}=∗ Φ ()))
    | .finishBottomFrame, Φ =>
      iprop(⌜tid ≠ 0⌝ ∗ ∃ (E : CoPset), |={⊤, E}=>
        thread_status tid.toNat (.own (Qp.half 1)) .Running ∗
          (thread_terminated tid.toNat ={E, ⊤}=∗ Φ ()))
  mono := by
    intro q Φ Ψ
    cases q with
    | spawn initFrame =>
      iintro Hw ⟨%E, Hopen⟩
      iexists E
      imod Hopen with ⟨%n, Hc, Hk⟩
      imodintro
      iexists n
      isplitl [Hc]; · iexact Hc
      iintro %hgt Hc' Hhalf
      imod Hk $$ %hgt Hc' Hhalf with ⟨Hob, Hϕ⟩
      imodintro
      isplitl [Hob]; · iexact Hob
      iapply (wand_elim_right (P := Φ (n : Int)))
      isplitl [Hϕ]; · iexact Hϕ
      iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) (n : Int))
      iexact Hw
    | join target =>
      iintro Hw ⟨%E, Hopen⟩
      iexists E
      imod Hopen with ⟨%h0, %dq, %st, Hts, Hk⟩
      imodintro
      isplit; · ipureintro; exact h0
      iexists dq, st
      isplitl [Hts]; · iexact Hts
      iintro Hts'
      imod Hk $$ Hts' with Hcont
      imodintro
      iintro %done Hterm
      ihave Hϕ := Hcont $$ %done Hterm
      imod Hϕ
      imodintro
      iapply (wand_elim_right (P := Φ done))
      isplitl [Hϕ]; · iexact Hϕ
      iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) done)
      iexact Hw
    | lockCreate =>
      iintro Hw ⟨%E, Hopen⟩
      iexists E
      imod Hopen with ⟨%n, Hc, Hk⟩
      imodintro
      iexists n
      isplitl [Hc]; · iexact Hc
      iintro Hc' Hlog
      imod Hk $$ Hc' Hlog with Hϕ
      imodintro
      iapply (wand_elim_right (P := Φ (n : Int)))
      isplitl [Hϕ]; · iexact Hϕ
      iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) (n : Int))
      iexact Hw
    | lockAcquire lockId =>
      iintro Hw ⟨%E, Hopen⟩
      iexists E
      imod Hopen with ⟨%h0, %st, Hlog, Hk⟩
      imodintro
      isplit; · ipureintro; exact h0
      iexists st
      isplitl [Hlog]; · iexact Hlog
      cases st with
      | Unlocked =>
        iintro %acq Hlog'
        imod Hk $$ %acq Hlog' with Hcont
        imodintro
        iintro Hown
        iapply (wand_elim_right (P := Φ acq))
        isplitl [Hcont Hown]
        · iapply Hcont $$ Hown
        · iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) acq)
          iexact Hw
      | LockedBy _ =>
        iintro Hlog'
        imod Hk $$ Hlog' with Hϕ
        imodintro
        iapply (wand_elim_right (P := Φ false))
        isplitl [Hϕ]; · iexact Hϕ
        iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) false)
        iexact Hw
    | lockRelease lockId =>
      iintro Hw ⟨%h0, Hown, %E, Hopen⟩
      isplit; · ipureintro; exact h0
      isplitl [Hown]; · iexact Hown
      iexists E
      imod Hopen with ⟨%st, Hlog, Hk⟩
      imodintro
      iexists st
      isplitl [Hlog]; · iexact Hlog
      iintro Hlog'
      imod Hk $$ Hlog' with Hϕ
      imodintro
      iapply (wand_elim_right (P := Φ ()))
      isplitl [Hϕ]; · iexact Hϕ
      iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) ())
      iexact Hw
    | finishBottomFrame =>
      iintro Hw ⟨%hne, %E, Hopen⟩
      isplit; · ipureintro; exact hne
      iexists E
      imod Hopen with ⟨Hts, Hk⟩
      imodintro
      isplitl [Hts]; · iexact Hts
      iintro Hterm
      imod Hk $$ Hterm with Hϕ
      imodintro
      iapply (wand_elim_right (P := Φ ()))
      isplitl [Hϕ]; · iexact Hϕ
      iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) ())
      iexact Hw
  handle_ne := by
    intro q Φ Ψ n h
    cases q with
    | spawn initFrame =>
      refine exists_ne fun E => fupd_ne.ne <| exists_ne fun k =>
        sep_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl <|
          fupd_ne.ne <| sep_ne.ne .rfl (h (k : Int))
    | join target =>
      refine exists_ne fun E => fupd_ne.ne <| sep_ne.ne .rfl <| exists_ne fun dq =>
        exists_ne fun st => sep_ne.ne .rfl <| wand_ne.ne .rfl <| fupd_ne.ne <|
          forall_ne fun done => wand_ne.ne .rfl <| fupd_ne.ne (h done)
    | lockCreate =>
      refine exists_ne fun E => fupd_ne.ne <| exists_ne fun k =>
        sep_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl <| fupd_ne.ne (h (k : Int))
    | lockAcquire lockId =>
      refine exists_ne fun E => fupd_ne.ne <| sep_ne.ne .rfl <| exists_ne fun st =>
        sep_ne.ne .rfl ?_
      cases st with
      | Unlocked =>
        exact forall_ne fun acq => wand_ne.ne .rfl <| fupd_ne.ne <| wand_ne.ne .rfl (h acq)
      | LockedBy _ =>
        exact wand_ne.ne .rfl <| fupd_ne.ne (h false)
    | lockRelease lockId =>
      refine sep_ne.ne .rfl <| sep_ne.ne .rfl <| exists_ne fun E => fupd_ne.ne <|
        exists_ne fun st => sep_ne.ne .rfl <| wand_ne.ne .rfl <| fupd_ne.ne (h ())
    | finishBottomFrame =>
      refine sep_ne.ne .rfl <| exists_ne fun E => fupd_ne.ne <| sep_ne.ne .rfl <|
        wand_ne.ne .rfl <| fupd_ne.ne (h ())

/-- Covariance of `parConc_iHandler` in the persistent `SpawnOblig` implication. -/
theorem parConc_iHandler_mono_spawn {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [ParLockGS GF]
    (Sp₁ Sp₂ : ThreadId → Thread M → IProp GF)
    (tid : ThreadId) :
    ⊢@{IProp GF} (□ ∀ ctid ct, Sp₁ ctid ct -∗ Sp₂ ctid ct) -∗
      ∀ q Φ,
        (parConc_iHandler M Sp₁ tid).handle q Φ -∗
        (parConc_iHandler M Sp₂ tid).handle q Φ := by
  iintro #Hsp %q %Φ
  cases q with
  | spawn initFrame =>
    dsimp only [parConc_iHandler]
    iintro ⟨%E, Hopen⟩
    iexists E
    imod Hopen with ⟨%n, Hc, Hk⟩
    imodintro
    iexists n
    isplitl [Hc]; · iexact Hc
    iintro %hgt Hc' Hhalf
    imod Hk $$ %hgt Hc' Hhalf with ⟨Hob, Hϕ⟩
    imodintro
    isplitl [Hob]
    · iapply Hsp $$ Hob
    · iexact Hϕ
  | join _ | lockCreate | lockAcquire _ | lockRelease _ | finishBottomFrame =>
    dsimp only [parConc_iHandler]; iintro Hh; iexact Hh

end ParConcHandler

/-! ## 2. Coinductive Multi-Threaded Thread WP (`par_thread_steps`) -/

section ParThreadSteps

private theorem iwp_itree_mono_handler {E : EffectSig} {α : Type}
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (H₁ H₂ : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF) :
    ⊢@{IProp GF} (□ ∀ q Ψ, H₁.handle q Ψ -∗ H₂.handle q Ψ) -∗
      iwp_itree H₁ TermPost t Φ -∗ iwp_itree H₂ TermPost t Φ := by
  induction t generalizing Φ with
  | ret res =>
    cases res with
    | ok a => dsimp only [iwp_itree]; iintro _ Hwp; iexact Hwp
    | error info => dsimp only [iwp_itree]; iintro _ Hwp; iexact Hwp
  | vis q k ih =>
    dsimp only [iwp_itree]
    iintro #Himp Hwp
    imod Hwp with Hh
    imodintro
    iapply Himp
    iapply H₁.mono $$ [] Hh
    iintro %r Hk
    iapply (ih r) $$ Himp Hk

/-- One-step monotone body for coinductive multi-threaded `Thread.stepLang` execution. -/
def parThreadPre {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (Φ : DiscreteO (ThreadId × Thread M) → IProp GF) :
    DiscreteO (ThreadId × Thread M) → IProp GF
  | ⟨(tid, t)⟩ =>
    let SpawnOblig := fun ctid ct => Φ ⟨(ctid, ct)⟩
    iwp_itree
      (((base_iHandler inst.Provenance).sum (parConc_iHandler M SpawnOblig tid)).sum H_mem)
      TermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        match t'.state with
        | .Enabled => Φ ⟨(tid, t')⟩
        | .Terminated => thread_terminated tid.toNat
        | .BlockedOnJoin target => thread_terminated target.toNat -∗ Φ ⟨(tid, { t' with state := .Enabled })⟩
        | .BlockedOnLock lid =>
            par_lock_woken lid.toNat tid -∗
              ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                (par_lock_interp physLocks ∗ Φ ⟨(tid, { t' with state := .Enabled })⟩)))

instance instBIMonoPredParThreadPre {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF) :
    BIMonoPred (parThreadPre env H_mem TermPost) where
  mono_pred {Φ Ψ} _ _ := by
    iintro #Hwand %s
    rcases s with ⟨tid, t⟩
    dsimp only [parThreadPre]
    iintro Hwp
    iapply (iwp_itree_mono_handler
      (((base_iHandler inst.Provenance).sum
        (parConc_iHandler M (fun ctid ct => Φ ⟨(ctid, ct)⟩) tid)).sum H_mem)
      (((base_iHandler inst.Provenance).sum
        (parConc_iHandler M (fun ctid ct => Ψ ⟨(ctid, ct)⟩) tid)).sum H_mem)
      TermPost (t.stepLang env).run)
    · iintro !> %q %X
      rcases q with (qbase | qconc) | qmem
      · dsimp only [iHandler.sum]; iintro Hh; iexact Hh
      · dsimp only [iHandler.sum]; iintro Hh
        iapply (parConc_iHandler_mono_spawn
          (fun ctid ct => Φ ⟨(ctid, ct)⟩)
          (fun ctid ct => Ψ ⟨(ctid, ct)⟩) tid)
        · iintro !> %ctid %ct Hx
          iapply Hwand $$ Hx
        · iexact Hh
      · dsimp only [iHandler.sum]; iintro Hh; iexact Hh
    · iapply iwp_itree_wand $$ [] Hwp
      iintro %t' Hupd
      imodintro
      iapply step_fupd_wand $$ Hupd
      cases t'.state with
      | Enabled =>
        iintro Hpost
        iapply Hwand $$ Hpost
      | Terminated =>
        iintro Hpost
        iexact Hpost
      | BlockedOnJoin target =>
        iintro Hpost Hterm
        iapply Hwand
        iapply Hpost $$ Hterm
      | BlockedOnLock lid =>
        iintro Hpost Hwok %physLocks Hinterp
        imod Hpost $$ Hwok %physLocks Hinterp with ⟨Hinterp', Hφ⟩
        imodintro
        isplitl [Hinterp']; · iexact Hinterp'
        iapply Hwand $$ Hφ
  mono_pred_ne := ⟨fun _ _ _ h => by rw [h]; exact .rfl⟩

/-- Coinductive multi-threaded Iris-Lean execution predicate over `Thread.stepLang`. -/
def par_thread_steps {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread M) : IProp GF :=
  bi_greatest_fixpoint (parThreadPre env H_mem TermPost) ⟨(tid, t)⟩

theorem par_thread_steps_unfold {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread M) :
    par_thread_steps env H_mem TermPost tid t ⊢
      iwp_itree
        (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (t.stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
          match t'.state with
          | .Enabled => par_thread_steps env H_mem TermPost tid t'
          | .Terminated => thread_terminated tid.toNat
          | .BlockedOnJoin target =>
              thread_terminated target.toNat -∗ par_thread_steps env H_mem TermPost tid { t' with state := .Enabled }
          | .BlockedOnLock lid =>
              par_lock_woken lid.toNat tid -∗
                ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                  (par_lock_interp physLocks ∗
                    par_thread_steps env H_mem TermPost tid { t' with state := .Enabled }))) :=
  greatest_fixpoint_unfold_mp (parThreadPre env H_mem TermPost)

theorem par_thread_steps_fold {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread M) :
    iwp_itree
      (((base_iHandler inst.Provenance).sum
        (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
      TermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        match t'.state with
        | .Enabled => par_thread_steps env H_mem TermPost tid t'
        | .Terminated => thread_terminated tid.toNat
        | .BlockedOnJoin target =>
            thread_terminated target.toNat -∗ par_thread_steps env H_mem TermPost tid { t' with state := .Enabled }
        | .BlockedOnLock lid =>
            par_lock_woken lid.toNat tid -∗
              ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                (par_lock_interp physLocks ∗
                  par_thread_steps env H_mem TermPost tid { t' with state := .Enabled }))) ⊢
      par_thread_steps env H_mem TermPost tid t :=
  greatest_fixpoint_unfold_mpr (parThreadPre env H_mem TermPost) (x := ⟨(tid, t)⟩)

theorem par_thread_steps_coind_entails {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (Inv : ThreadId → Thread M → IProp GF)
    (hInv : ∀ tid t, Inv tid t ⊢
      iwp_itree
        (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M Inv tid)).sum H_mem)
        TermPost (t.stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
          match t'.state with
          | .Enabled => Inv tid t'
          | .Terminated => thread_terminated tid.toNat
          | .BlockedOnJoin target =>
              thread_terminated target.toNat -∗ Inv tid { t' with state := .Enabled }
          | .BlockedOnLock lid =>
              par_lock_woken lid.toNat tid -∗
                ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                  (par_lock_interp physLocks ∗ Inv tid { t' with state := .Enabled }))))
    (tid : ThreadId) (t : Thread M) :
    Inv tid t ⊢ par_thread_steps env H_mem TermPost tid t := by
  iintro HI
  unfold par_thread_steps
  iapply greatest_fixpoint_coiter (F := parThreadPre env H_mem TermPost)
    (Φ := fun x : DiscreteO (ThreadId × Thread M) => Inv x.car.1 x.car.2)
  · iintro !> %x Hx
    rcases x with ⟨tid', t'⟩
    dsimp only [parThreadPre]
    iapply hInv $$ Hx
  · iexact HI

end ParThreadSteps

/-! ## 3. Pure Pool and `wakeJoinersAux` Lemmas -/

section ParConcPureLemmas

theorem wakeJoinersAux_length {M : Type} [Memory M] (finished : ThreadId) :
    ∀ (ts : List (Thread M)),
      (wakeJoinersAux finished ts).length = ts.length
  | [] => rfl
  | t :: ts => by
    dsimp only [wakeJoinersAux]
    split <;> simp [wakeJoinersAux_length finished ts]

theorem wakeJoinersAux_getElem? {M : Type} [Memory M] (finished : ThreadId) :
    ∀ (ts : List (Thread M)) (k : Nat),
      (wakeJoinersAux finished ts)[k]? =
        match ts[k]? with
        | none => none
        | some t =>
          if t.state == .BlockedOnJoin finished then some { t with state := .Enabled }
          else some t
  | [], k => by simp [wakeJoinersAux]
  | t :: ts, 0 => by
    dsimp only [wakeJoinersAux]
    by_cases h : (t.state == .BlockedOnJoin finished) = true <;> simp [h]
  | t :: ts, k + 1 => by
    dsimp only [wakeJoinersAux]
    by_cases h : (t.state == .BlockedOnJoin finished) = true <;>
      simpa [h] using wakeJoinersAux_getElem? finished ts k

private theorem mutateAtM_const_eq {T : Type} {l : SpecList T} {i : Int} {old new : T}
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

private theorem mutateAtM_map_eq {T : Type} {l : SpecList T} {i : Int} {old : T} (f : T → T)
    (hget : SpecList.get? l i = some old) :
    SpecList.mutateAtM (m := PanicM) l i (fun x => pure ((), f x)) = pure ((), l.set i.toNat (f old)) := by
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

private theorem handleConcReq_spawn {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (initFrame : StackFrame M) :
    (SchedulerPool.handleConcReq pool (.spawn initFrame)).run =
      .ret (.ok (SpecList.len pool.threads,
        { pool with
          threads := SpecList.push pool.threads { stack := [initFrame], state := .Enabled, unwind_payloads := [] },
          pending := SpecList.push pool.pending none })) := by
  unfold SchedulerPool.handleConcReq
  rfl

private theorem handleConcReq_join {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (target : ThreadId) (t : Thread M)
    (hget : SpecList.get? pool.threads target = some t) :
    (SchedulerPool.handleConcReq pool (.join target)).run =
      .ret (.ok ((match t.state with | .Terminated => true | _ => false), pool)) := by
  unfold SchedulerPool.handleConcReq
  simp only [hget]
  cases t.state <;> rfl

private theorem handleConcReq_lockCreate {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) :
    (SchedulerPool.handleConcReq pool .lockCreate).run =
      .ret (.ok (SpecList.len pool.locks, { pool with locks := SpecList.push pool.locks .Unlocked })) := by
  unfold SchedulerPool.handleConcReq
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
  rw [mutateAtM_const_eq hget]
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
  rw [mutateAtM_const_eq hget]
  rfl

private theorem handleConcReq_lockRelease_contended {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (lockId : LockId)
    (hget : SpecList.get? pool.locks lockId = some (.LockedBy pool.active_thread))
    (hcont : pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) = true) :
    (SchedulerPool.handleConcReq pool (.lockRelease lockId)).run =
      .vis (.pick .int
        (some { start := 0, «end» := SpecList.len pool.threads, divisor := 1 })
        (fun id => match SpecList.get? pool.threads id with
          | some thread => thread.state == .BlockedOnLock lockId
          | none => false))
        (fun x =>
          match SpecList.get? pool.threads x.val with
          | some t =>
            .ret (.ok ((), {
              pool with
                threads := pool.threads.set x.val.toNat { t with state := .Enabled },
                locks := pool.locks.set lockId.toNat (.LockedBy x.val) }))
          | none =>
            .vis (.panic "unreachable") Empty.elim) := by
  unfold SchedulerPool.handleConcReq
  simp only [hget, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcont,
    Bind.bind, ExceptT.bind, ExceptT.lift, Functor.map,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, pickInt, ITree.bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.bind]
  refine congrArg (ITree.vis _) (funext fun x => ?_)
  have hpred := x.property
  dsimp only at hpred
  cases hget_x : SpecList.get? pool.threads x.val with
  | none =>
    simp [hget_x] at hpred
  | some t =>
    dsimp only
    change ITree.bind (ITree.liftPanic (ExceptT.run (ExceptT.mk (ITree.bind
      (SpecList.mutateAtM (m := PanicM) pool.threads x.val (fun thread => pure ((), { thread with state := .Enabled })))
      (ITree.pure ∘ Except.ok))))) _ = _
    rw [mutateAtM_map_eq (fun thread : Thread M => { thread with state := .Enabled }) hget_x]
    change ITree.bind (ITree.liftPanic (ExceptT.run (ExceptT.mk (ITree.bind
      (SpecList.mutateAtM (m := PanicM) pool.locks lockId (fun _ => pure ((), .LockedBy x.val)))
      (ITree.pure ∘ Except.ok))))) _ = _
    rw [mutateAtM_const_eq hget]
    rfl

private theorem handleConcReq_finishBottomFrame {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (hne : pool.active_thread ≠ 0) :
    (SchedulerPool.handleConcReq pool .finishBottomFrame).run =
      .ret (.ok ((), { pool with threads := wakeJoinersAux pool.active_thread pool.threads })) := by
  unfold SchedulerPool.handleConcReq
  have hbeq : (pool.active_thread == 0) = false := beq_false_of_ne hne
  simp [hbeq]
  rfl

end ParConcPureLemmas

/-- A `RaceLangSig M` tree never emits `.finishBottomFrame`. -/
def RaceTreeNoFinish {M α : Type} [Memory M] :
    ITree (RaceLangSig M) (Except TerminationInfo α) → Prop
  | .ret _ => True
  | .vis (.inl (.inl _)) k => ∀ r, RaceTreeNoFinish (k r)
  | .vis (.inl (.inr .yield)) k => ∀ r, RaceTreeNoFinish (k r)
  | .vis (.inl (.inr (.base .finishBottomFrame))) _ => False
  | .vis (.inl (.inr (.base _))) k => ∀ r, RaceTreeNoFinish (k r)
  | .vis (.inr _) k => ∀ r, RaceTreeNoFinish (k r)

/-- A `RaceLangSig M` tree containing only base events (no yields, conc, or mem)
whose `.ok t` leaves all satisfy `t.state = .Terminated`. -/
def RaceTreeTerminatedBase {M : Type} [Memory M] :
    ITree (RaceLangSig M) (Except TerminationInfo (Thread M)) → Prop
  | .ret (.ok t) => t.state = .Terminated
  | .ret (.error _) => True
  | .vis (.inl (.inl _)) k => ∀ r, RaceTreeTerminatedBase (k r)
  | .vis _ _ => False

/-- A `RaceLangSig M` tree whose `.ok t` leaves all satisfy `t.state = .Terminated`
and which performs only base events (in particular, no `.yield`) after `.finishBottomFrame`. -/
def RaceTreeTerminatedOnly {M : Type} [Memory M] :
    ITree (RaceLangSig M) (Except TerminationInfo (Thread M)) → Prop
  | .ret (.ok t) => t.state = .Terminated
  | .ret (.error _) => True
  | .vis (.inl (.inr (.base .finishBottomFrame))) k => ∀ r, RaceTreeTerminatedBase (k r)
  | .vis _ k => ∀ r, RaceTreeTerminatedOnly (k r)

/-! ## 4. Multi-Threaded Pool State Interpretation (`parConc_state_interp`) -/

section ParConcStateInterp

/-- Per-thread postcondition body after one completed `Thread.stepLang` step. -/
def parThreadPostBody {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t' : Thread M) : IProp GF :=
  match t'.state with
  | .Enabled => par_thread_steps env H_mem TermPost tid t'
  | .Terminated => thread_terminated tid.toNat
  | .BlockedOnJoin target =>
      iprop(thread_terminated target.toNat -∗
        par_thread_steps env H_mem TermPost tid { t' with state := .Enabled })
  | .BlockedOnLock lid =>
      iprop(par_lock_woken lid.toNat tid -∗
        ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
          (par_lock_interp physLocks ∗
            par_thread_steps env H_mem TermPost tid { t' with state := .Enabled }))

/-- Per-thread step-update postcondition matching `parThreadPre`. -/
abbrev parThreadPost {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t' : Thread M) : IProp GF :=
  iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> parThreadPostBody env H_mem TermPost tid t')

/-- Per-thread continuation obligation for sleeping/blocked/mid-step threads. -/
def parThreadStateSlot {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread M) (pendOpt : Option (PendingStep M)) : IProp GF :=
  match t.state, pendOpt with
  | .Enabled, none => par_thread_steps env H_mem TermPost tid t
  | .Enabled, some k =>
      iprop(⌜RaceTreeNoFinish k ∨ RaceTreeTerminatedOnly k⌝ ∗
        iwp_itree
          (((base_iHandler inst.Provenance).sum
            (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
          TermPost k (parThreadPost env H_mem TermPost tid))
  | .Terminated, none => iprop(emp)
  | .BlockedOnJoin target, none =>
      iprop(thread_terminated target.toNat -∗
        par_thread_steps env H_mem TermPost tid { t with state := .Enabled })
  | .BlockedOnLock lid, none =>
      iprop(par_lock_woken lid.toNat tid -∗
        ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
          (par_lock_interp physLocks ∗
            par_thread_steps env H_mem TermPost tid { t with state := .Enabled }))
  | _, some _ => iprop(⌜False⌝)

/-- Full per-slot ownership (status half / terminated witness, pending slot, continuation slot). -/
def parThreadFullSlot {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) (i : Nat) (t : Thread M) : IProp GF :=
  iprop(
    ⌜sts[i]? = some (if t.state == .Terminated then .Terminated else .Running)⌝ ∗
    (if t.state == .Terminated then thread_terminated i
     else thread_status i (.own (Qp.half 1)) .Running) ∗
    ∃ pendOpt, ⌜ps[i]? = some pendOpt⌝ ∗
      parThreadStateSlot env H_mem H_raceMem TermPost (i : ThreadId) t pendOpt)

/-- Separating conjunction of all non-active thread slots (`actOpt = some act` or `none`). -/
def parThreadSlots {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) (i : Nat) :
    List (Thread M) → IProp GF
  | [] => iprop(emp)
  | t :: ts =>
    iprop((if actOpt == some i then emp
           else parThreadFullSlot env H_mem H_raceMem TermPost sts ps i t) ∗
          parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps (i + 1) ts)

private theorem parThreadFullSlot_congr {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    {sts₁ sts₂ : List ThreadStatus} {ps₁ ps₂ : List (Option (PendingStep M))} (i : Nat) (t : Thread M)
    (hsts : sts₂[i]? = sts₁[i]?) (hps : ps₂[i]? = ps₁[i]?) :
    parThreadFullSlot env H_mem H_raceMem TermPost sts₁ ps₁ i t ⊢
      parThreadFullSlot env H_mem H_raceMem TermPost sts₂ ps₂ i t := by
  unfold parThreadFullSlot
  iintro ⟨%hs, Htok, %pendOpt, %hp, Hst⟩
  isplit; · ipureintro; rw [hsts, hs]
  isplitl [Htok]; · iexact Htok
  iexists pendOpt
  isplit; · ipureintro; rw [hps, hp]
  iexact Hst

private theorem parThreadSlots_congr {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) {sts₁ sts₂ : List ThreadStatus}
    {ps₁ ps₂ : List (Option (PendingStep M))} :
    ∀ (i : Nat) (ts : List (Thread M)),
      (∀ k, i ≤ k → k < i + ts.length → actOpt ≠ some k → sts₂[k]? = sts₁[k]?) →
      (∀ k, i ≤ k → k < i + ts.length → actOpt ≠ some k → ps₂[k]? = ps₁[k]?) →
      parThreadSlots env H_mem H_raceMem TermPost actOpt sts₁ ps₁ i ts ⊢
        parThreadSlots env H_mem H_raceMem TermPost actOpt sts₂ ps₂ i ts
  | _, [], _, _ => by dsimp only [parThreadSlots]; iintro H; iexact H
  | i, t :: ts, hs, hp => by
    dsimp only [parThreadSlots]
    have htail := parThreadSlots_congr env H_mem H_raceMem TermPost actOpt (i + 1) ts
      (fun k hk1 hk2 hne => hs k (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega) hne)
      (fun k hk1 hk2 hne => hp k (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega) hne)
    iintro ⟨Hhead, Hrest⟩
    isplitl [Hhead]
    · by_cases ha : actOpt = some i
      · simp [ha]; iexact Hhead
      · have hb : (actOpt == some i) = false := beq_false_of_ne ha
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have his := hs i (Nat.le_refl i) (by simp only [List.length_cons]; omega) ha
        have hip := hp i (Nat.le_refl i) (by simp only [List.length_cons]; omega) ha
        iapply (parThreadFullSlot_congr env H_mem H_raceMem TermPost i t his hip) $$ Hhead
    · iapply htail $$ Hrest

private theorem parThreadSlots_eq_of_act_lt {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) :
    ∀ (i : Nat) (ts : List (Thread M)),
      (∀ a, actOpt = some a → a < i) →
      parThreadSlots env H_mem H_raceMem TermPost none sts ps i ts =
        parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i ts
  | _, [], _ => rfl
  | i, t :: ts, h => by
    have ha : (actOpt == some i) = false := beq_false_of_ne (fun heq => by have := h i heq; omega)
    have ih := parThreadSlots_eq_of_act_lt env H_mem H_raceMem TermPost actOpt sts ps (i + 1) ts
      (fun a ha' => Nat.lt_succ_of_lt (h a ha'))
    dsimp only [parThreadSlots]
    rw [show (none == some i) = false by rfl, ha, ih]

private theorem parThreadSlots_set_act_some {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) :
    ∀ (i k : Nat) (ts : List (Thread M)) (hk : k < ts.length),
      parThreadSlots env H_mem H_raceMem TermPost none sts ps i ts ⊣⊢
        parThreadFullSlot env H_mem H_raceMem TermPost sts ps (i + k) ts[k] ∗
        parThreadSlots env H_mem H_raceMem TermPost (some (i + k)) sts ps i ts
  | _, _, [], hk => (by cases hk)
  | i, 0, t :: ts, _ => by
    have htail := parThreadSlots_eq_of_act_lt env H_mem H_raceMem TermPost (some i) sts ps (i + 1) ts
      (fun a ha => by cases ha; omega)
    dsimp only [parThreadSlots, Nat.add_zero, List.getElem_cons_zero]
    have hself : (some i == some i) = true := beq_self_eq_true (some i)
    simp only [show (none == some i) = false by rfl, hself, Bool.false_eq_true, ↓reduceIte, ← htail]
    exact sep_congr .rfl emp_sep.symm
  | i, k + 1, t :: ts, hk => by
    have hk' : k < ts.length := by simp at hk; omega
    have ih := parThreadSlots_set_act_some env H_mem H_raceMem TermPost sts ps (i + 1) k ts hk'
    have hne : (some ((i + 1) + k) == some i) = false :=
      beq_false_of_ne (fun h => by injection h with h'; omega)
    dsimp only [parThreadSlots, List.getElem_cons_succ]
    rw [show i + (k + 1) = (i + 1) + k by omega]
    simp only [show (none == some i) = false by rfl, hne, Bool.false_eq_true, ↓reduceIte]
    refine sep_congr .rfl ih |>.trans ?_
    isplit
    · iintro ⟨Hh, Hmid, Hrest⟩
      isplitl [Hmid]; · iexact Hmid
      isplitl [Hh]; · iexact Hh
      iexact Hrest
    · iintro ⟨Hmid, Hh, Hrest⟩
      isplitl [Hh]; · iexact Hh
      isplitl [Hmid]; · iexact Hmid
      iexact Hrest

private theorem parThreadSlots_push {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) :
    ∀ (i : Nat) (ts : List (Thread M)) (child : Thread M),
      actOpt ≠ some (i + ts.length) →
      parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i ts ∗
        parThreadFullSlot env H_mem H_raceMem TermPost sts ps (i + ts.length) child ⊢
        parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i (ts ++ [child])
  | i, [], child, ha => by
    have hne : (actOpt == some i) = false := beq_false_of_ne (by simpa using ha)
    dsimp only [List.nil_append, List.length_nil, Nat.add_zero, parThreadSlots]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨_, Hc⟩
    isplitl [Hc]; · iexact Hc
    itrivial
  | i, t :: ts, child, ha => by
    have ha' : actOpt ≠ some ((i + 1) + ts.length) := by
      rw [show (i + 1) + ts.length = i + (t :: ts).length by simp; omega]
      exact ha
    have ih := parThreadSlots_push env H_mem H_raceMem TermPost actOpt sts ps (i + 1) ts child ha'
    dsimp only [List.cons_append, List.length_cons, parThreadSlots]
    rw [show i + (ts.length + 1) = (i + 1) + ts.length by omega]
    iintro ⟨⟨Hh, Hrest⟩, Hc⟩
    isplitl [Hh]; · iexact Hh
    iapply ih
    isplitl [Hrest]; · iexact Hrest
    iexact Hc

private theorem parThreadSlots_split_slot {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) :
    ∀ (i k : Nat) (ts : List (Thread M)) (hk : k < ts.length),
      actOpt ≠ some (i + k) →
      parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i ts ⊢
        parThreadFullSlot env H_mem H_raceMem TermPost sts ps (i + k) ts[k] ∗
        (∀ (t' : Thread M) (sts' : List ThreadStatus),
          (⌜∀ j, i ≤ j → j < i + ts.length → j ≠ i + k → actOpt ≠ some j →
            sts'[j]? = sts[j]?⌝) -∗
          parThreadFullSlot env H_mem H_raceMem TermPost sts' ps (i + k) t' -∗
          parThreadSlots env H_mem H_raceMem TermPost actOpt sts' ps i (ts.set k t'))
  | _, _, [], hk, _ => (by cases hk)
  | i, 0, t :: ts, _, ha => by
    have hne : (actOpt == some i) = false := beq_false_of_ne (by simpa using ha)
    dsimp only [parThreadSlots, List.getElem_cons_zero, List.set_cons_zero, Nat.add_zero]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hh, Hrest⟩
    isplitl [Hh]; · iexact Hh
    iintro %t' %sts' %hdiff Hh'
    isplitl [Hh']; · iexact Hh'
    iapply (parThreadSlots_congr env H_mem H_raceMem TermPost actOpt (i + 1) ts
      (fun j hj1 hj2 hjne => hdiff j (by omega) (by simp only [List.length_cons] at hj2 ⊢; omega) (by omega) hjne)
      (fun _ _ _ _ => rfl))
    iexact Hrest
  | i, k + 1, t :: ts, hk, ha => by
    have hk' : k < ts.length := by simp at hk; omega
    have ha' : actOpt ≠ some ((i + 1) + k) := by
      rw [show (i + 1) + k = i + (k + 1) by omega]; exact ha
    have ih := parThreadSlots_split_slot env H_mem H_raceMem TermPost actOpt sts ps (i + 1) k ts hk' ha'
    dsimp only [parThreadSlots, List.getElem_cons_succ, List.set_cons_succ]
    rw [show i + (k + 1) = (i + 1) + k by omega]
    by_cases ha0 : actOpt = some i
    · have hbeq0 : (actOpt == some i) = true := by simp [ha0]
      simp only [hbeq0, ↓reduceIte]
      iintro ⟨Hh, Hrest⟩
      ihave ⟨Hk, Hback⟩ := ih $$ Hrest
      isplitl [Hk]; · iexact Hk
      iintro %t' %sts' %hdiff Hk'
      have hdiff' : ∀ j, i + 1 ≤ j → j < i + 1 + ts.length → j ≠ i + 1 + k → actOpt ≠ some j →
          sts'[j]? = sts[j]? := fun j hj1 hj2 hjne hja =>
        hdiff j (by omega) (by simp only [List.length_cons]; omega) hjne hja
      isplitl [Hh]; · iexact Hh
      iapply Hback $$ %t' %sts' %hdiff' Hk'
    · have hne0 : (actOpt == some i) = false := beq_false_of_ne ha0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hh, Hrest⟩
      ihave ⟨Hk, Hback⟩ := ih $$ Hrest
      isplitl [Hk]; · iexact Hk
      iintro %t' %sts' %hdiff Hk'
      have hdiff' : ∀ j, i + 1 ≤ j → j < i + 1 + ts.length → j ≠ i + 1 + k → actOpt ≠ some j →
          sts'[j]? = sts[j]? := fun j hj1 hj2 hjne hja =>
        hdiff j (by omega) (by simp only [List.length_cons]; omega) hjne hja
      isplitl [Hh]
      · have hi0 := hdiff i (Nat.le_refl i) (by simp) (by omega) ha0
        iapply (parThreadFullSlot_congr env H_mem H_raceMem TermPost i t hi0 rfl) $$ Hh
      · iapply Hback $$ %t' %sts' %hdiff' Hk'

private theorem parThreadSlots_wakeJoiners {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) (finished : ThreadId) :
    ∀ (i : Nat) (ts : List (Thread M)),
      parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i ts ∗
        thread_terminated finished.toNat ⊢
        parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i
          (wakeJoinersAux finished ts)
  | _, [] => by
    dsimp only [wakeJoinersAux, parThreadSlots]
    iintro ⟨_, _⟩; itrivial
  | i, t :: ts => by
    dsimp only [wakeJoinersAux]
    by_cases hbw : (t.state == .BlockedOnJoin finished) = true
    · have hst_eq : t.state = .BlockedOnJoin finished := by
        cases h : t.state with
        | BlockedOnJoin tgt =>
          rw [h] at hbw
          have hbeq : (tgt == finished) = true := hbw
          rw [beq_iff_eq.mp hbeq]
        | Enabled | Terminated | BlockedOnLock _ => rw [h] at hbw; cases hbw
      simp only [hbw, ↓reduceIte]
      have ih := parThreadSlots_wakeJoiners env H_mem H_raceMem TermPost actOpt sts ps finished (i + 1) ts
      dsimp only [parThreadSlots]
      by_cases ha0 : actOpt = some i
      · have hbeq0 : (actOpt == some i) = true := by simp [ha0]
        simp only [hbeq0, ↓reduceIte]
        iintro ⟨⟨Hh, Hrest⟩, #Hterm⟩
        isplitl [Hh]; · iexact Hh
        iapply ih
        isplitl [Hrest]
        · iexact Hrest
        · iexact Hterm
      · have hne0 : (actOpt == some i) = false := beq_false_of_ne ha0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        unfold parThreadFullSlot parThreadStateSlot
        have hbj : (ThreadState.BlockedOnJoin finished == ThreadState.Terminated) = false := rfl
        have heb : (({ t with state := .Enabled } : Thread M).state == .Terminated) = false := rfl
        simp only [hst_eq, hbj, heb, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨⟨⟨%hs, Htok, %pendOpt, %hp, Hslot⟩, Hrest⟩, #Hterm⟩
        cases pendOpt with
        | some _ => icases Hslot with %Hf; exact False.elim Hf
        | none =>
          isplitl [Htok Hslot]
          · isplit; · ipureintro; exact hs
            isplitl [Htok]; · iexact Htok
            iexists none
            isplit; · ipureintro; exact hp
            iapply Hslot $$ Hterm
          · iapply ih
            isplitl [Hrest]
            · iexact Hrest
            · iexact Hterm
    · have hbwf : (t.state == .BlockedOnJoin finished) = false := Bool.eq_false_iff.mpr hbw
      simp only [hbwf, Bool.false_eq_true, ↓reduceIte]
      have ih := parThreadSlots_wakeJoiners env H_mem H_raceMem TermPost actOpt sts ps finished (i + 1) ts
      dsimp only [parThreadSlots]
      iintro ⟨⟨Hh, Hrest⟩, #Hterm⟩
      isplitl [Hh]; · iexact Hh
      iapply ih
      isplitl [Hrest]
      · iexact Hrest
      · iexact Hterm

private theorem parThreadFullSlot_get_terminated {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) (i : Nat) (t : Thread M)
    (ht : t.state = .Terminated) :
    parThreadFullSlot env H_mem H_raceMem TermPost sts ps i t ⊢
      thread_terminated i ∗ parThreadFullSlot env H_mem H_raceMem TermPost sts ps i t := by
  have hb : (t.state == .Terminated) = true := by rw [ht]; rfl
  unfold parThreadFullSlot
  simp only [hb, ↓reduceIte]
  iintro ⟨%hs, #Hterm, Hst⟩
  isplit; · iexact Hterm
  isplit; · ipureintro; exact hs
  isplit; · iexact Hterm
  iexact Hst

/-- Active thread's status token slot (`Running` half or `Terminated` persistent witness when `allow_finish = true`). -/
def parActiveStatusSlotGen {GF : BundledGFunctors} [ThreadStatusGS GF]
    (allow_finish : Bool) (act : Nat) (sts : List ThreadStatus) : IProp GF :=
  iprop(
    (⌜sts[act]? = some .Running⌝ ∗ thread_status act (.own (Qp.half 1)) .Running) ∨
    (⌜allow_finish = true ∧ act ≠ 0 ∧ sts[act]? = some .Terminated⌝ ∗ thread_terminated act))

abbrev parActiveStatusSlot {GF : BundledGFunctors} [ThreadStatusGS GF]
    (act : Nat) (sts : List ThreadStatus) : IProp GF :=
  parActiveStatusSlotGen true act sts

/-- State interpretation for multi-threaded `SchedulerPool M` execution at active thread `tid`,
parameterized by `allow_finish : Bool` (`false` forbids active thread termination). -/
def parConc_state_interpGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M) : IProp GF :=
  iprop(
    ⌜pool.active_thread = tid⌝ ∗
    ⌜0 ≤ tid ∧ tid.toNat < pool.threads.length⌝ ∗
    ⌜pool.pending.length = pool.threads.length⌝ ∗
    ⌜∃ ta, pool.threads[tid.toNat]? = some ta ∧ ta.state = .Enabled⌝ ∗
    par_lock_interp pool.locks ∗
    ∃ (sts : List ThreadStatus),
      ⌜sts.length = pool.threads.length⌝ ∗
      thread_status_auth sts ∗
      parActiveStatusSlotGen allow_finish tid.toNat sts ∗
      parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts pool.pending 0 pool.threads)

abbrev parConc_state_interp {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M) : IProp GF :=
  parConc_state_interpGen true env H_mem H_raceMem TermPost tid pool

private theorem parConc_state_interpGen_false_to_true {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M) :
    parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool ⊢
      parConc_state_interpGen true env H_mem H_raceMem TermPost tid pool := by
  unfold parConc_state_interpGen parActiveStatusSlotGen
  iintro ⟨%h1, %h2, %h3, %h4, Hlock, %sts, %h5, Hauth, Hact, Hslots⟩
  isplit; · ipureintro; exact h1
  isplit; · ipureintro; exact h2
  isplit; · ipureintro; exact h3
  isplit; · ipureintro; exact h4
  isplitl [Hlock]; · iexact Hlock
  iexists sts
  isplit; · ipureintro; exact h5
  isplitl [Hauth]; · iexact Hauth
  isplitl [Hact]
  · icases Hact with (Hrun | ⟨⟨%hf, _⟩, _⟩)
    · ileft; iexact Hrun
    · cases hf
  · iexact Hslots

private theorem parConc_sound_spawnGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (initFrame : StackFrame M) (Φ : ThreadId → IProp GF) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.spawn initFrame) Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool (.spawn initFrame)).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  unfold parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, ⟨%htid0, %htid_lt⟩, %hplen, %hta, Hlock, %sts, %hsts_len, Hauth, Hact, Hslots⟩, %E, Hopen⟩
  iapply fupd_iwp_itree
  imod Hopen with ⟨%n, Hc, Hk⟩
  let child : Thread M := { stack := [initFrame], state := .Enabled, unwind_payloads := [] }
  imod (thread_status_spawn sts n) $$ Hauth Hc with ⟨%hlen, Hauth', Hc', Hhalf_mach, Hhalf_user⟩
  have hn_eq : n = pool.threads.length := by omega
  subst hn_eq
  have hgt : 0 < pool.threads.length := by omega
  imod Hk $$ %hgt Hc' Hhalf_user with ⟨Hchild_steps, Hϕ⟩
  erw [handleConcReq_spawn pool initFrame]
  dsimp only [iwp_itree]
  imodintro; imodintro
  isplitr [Hϕ]
  · isplit; · ipureintro; exact hact
    isplit
    · ipureintro; refine ⟨htid0, ?_⟩; simp [SpecList.push]; omega
    isplit
    · ipureintro; simp [SpecList.push, hplen]
    isplit
    · ipureintro
      rcases hta with ⟨ta, hta_get, hta_en⟩
      exact ⟨ta, by simpa [SpecList.push, List.getElem?_append_left htid_lt] using hta_get, hta_en⟩
    isplitl [Hlock]; · iexact Hlock
    iexists (sts ++ [.Running])
    isplit; · ipureintro; simp [SpecList.push, hsts_len]
    isplitl [Hauth']; · iexact Hauth'
    isplitl [Hact]
    · dsimp only [parActiveStatusSlotGen]
      icases Hact with (⟨%hs, Ht⟩ | ⟨%hs, Ht⟩)
      · ileft; isplit; · ipureintro; rwa [List.getElem?_append_left (by omega)]
        iexact Ht
      · iright; isplit; · ipureintro; refine ⟨hs.1, hs.2.1, ?_⟩; rw [List.getElem?_append_left (by omega)]; exact hs.2.2
        iexact Ht
    · have hcongr :
          parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts pool.pending 0 pool.threads ⊢
            parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat)
              (sts ++ [.Running]) (pool.pending ++ [none]) 0 pool.threads :=
        parThreadSlots_congr env H_mem H_raceMem TermPost (some tid.toNat) 0 pool.threads
          (fun k _ hk _ => List.getElem?_append_left (show k < sts.length by omega))
          (fun k _ hk _ => List.getElem?_append_left (show k < pool.pending.length by omega))
      dsimp only [SpecList.push]
      iapply (parThreadSlots_push env H_mem H_raceMem TermPost (some tid.toNat)
        (sts ++ [.Running]) (pool.pending ++ [none]) 0 pool.threads child (fun h => by injection h with h'; omega))
      isplitl [Hslots]
      · iapply hcongr $$ Hslots
      · unfold parThreadFullSlot parThreadStateSlot
        have heq_child : (child.state == .Terminated) = false := rfl
        simp only [heq_child, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        isplit; · ipureintro; rw [← hsts_len]; simp
        isplitl [Hhalf_mach]; · iexact Hhalf_mach
        iexists none
        isplit; · ipureintro; rw [← hplen]; simp
        · have hctid_eq : ((pool.threads.length : Nat) : ThreadId) = SpecList.len pool.threads := rfl
          rw [hctid_eq]; iexact Hchild_steps
  · dsimp only [SpecList.len]; iexact Hϕ

private theorem parConc_sound_lockCreateGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (Φ : LockId → IProp GF) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle .lockCreate Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool .lockCreate).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  unfold parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, %htid, %hplen, %hta, Hlock, %sts, %hlens, Hauth, Hact, Hslots⟩, %E, Hopen⟩
  iapply fupd_iwp_itree
  imod Hopen with ⟨%n, Hc, Hk⟩
  imod (par_lock_create pool.locks n) $$ Hlock Hc with ⟨%hlen, Hlock', Hc', Hlog⟩
  have hn_eq : n = pool.locks.length := hlen.symm
  subst hn_eq
  imod Hk $$ Hc' Hlog with Hϕ
  erw [handleConcReq_lockCreate pool]
  dsimp only [iwp_itree]
  imodintro; imodintro
  isplitr [Hϕ]
  · isplit; · ipureintro; exact hact
    isplit; · ipureintro; exact htid
    isplit; · ipureintro; exact hplen
    isplit; · ipureintro; exact hta
    isplitl [Hlock']; · iexact Hlock'
    iexists sts
    isplit; · ipureintro; exact hlens
    isplitl [Hauth]; · iexact Hauth
    isplitl [Hact]; · iexact Hact
    iexact Hslots
  · dsimp only [SpecList.len]; iexact Hϕ

private theorem parConc_sound_joinGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (target : ThreadId) (Φ : Bool → IProp GF) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.join target) Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool (.join target)).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  unfold parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, ⟨%htid0, %htid_lt⟩, %hplen, %hta, Hlock, %sts, %hsts_len, Hauth, Hact, Hslots⟩, %E, Hopen⟩
  iapply fupd_iwp_itree
  imod Hopen with ⟨%h0, %dq, %st, Hts, Hk⟩
  ihave %hlook := thread_status_lookup sts target.toNat dq st $$ Hauth Hts
  have hlt_tgt : target.toNat < pool.threads.length := by omega
  have hget_tgt : SpecList.get? pool.threads target = some (pool.threads[target.toNat]'hlt_tgt) := by
    unfold SpecList.get?
    have hnot : ¬ target < 0 := Int.not_lt.mpr h0
    simp only [hnot, ↓reduceIte, List.getElem?_eq_getElem hlt_tgt]
  erw [handleConcReq_join pool target (pool.threads[target.toNat]'hlt_tgt) hget_tgt]
  dsimp only [iwp_itree]
  imod Hk $$ Hts with Hcont
  imodintro
  by_cases hself : target.toNat = tid.toNat
  · rcases hta with ⟨ta, hta_get, hta_en⟩
    have heq_ta : pool.threads[target.toNat]'hlt_tgt = ta := by
      have h1 : pool.threads[target.toNat]? = some (pool.threads[target.toNat]'hlt_tgt) :=
        List.getElem?_eq_getElem hlt_tgt
      have h2 : pool.threads[target.toNat]? = some ta := by simpa [hself] using hta_get
      rw [h1] at h2; exact Option.some.inj h2
    rw [heq_ta, hta_en]
    dsimp only
    ihave Hϕ : iprop(|={⊤}=> Φ false) $$ [Hcont]
    · iapply Hcont $$ %false; itrivial
    imod Hϕ
    imodintro
    isplitr [Hϕ]
    · isplit; · ipureintro; exact hact
      isplit; · ipureintro; exact ⟨htid0, htid_lt⟩
      isplit; · ipureintro; exact hplen
      isplit; · ipureintro; exact ⟨ta, hta_get, hta_en⟩
      isplitl [Hlock]; · iexact Hlock
      iexists sts; isplit; · ipureintro; exact hsts_len
      isplitl [Hauth]; · iexact Hauth
      isplitl [Hact]; · iexact Hact
      iexact Hslots
    · iexact Hϕ
  · cases hst_tgt : (pool.threads[target.toNat]'hlt_tgt).state with
    | Terminated =>
      have hne_act : (some tid.toNat) ≠ some (0 + target.toNat) := fun h => by
        injection h with h'; exact hself (by omega)
      ihave ⟨Hslot, Hback⟩ := parThreadSlots_split_slot env H_mem H_raceMem TermPost
        (some tid.toNat) sts pool.pending 0 target.toNat pool.threads hlt_tgt hne_act $$ Hslots
      ihave ⟨#Hterm, Hslot'⟩ := parThreadFullSlot_get_terminated env H_mem H_raceMem TermPost
        sts pool.pending (0 + target.toNat) (pool.threads[target.toNat]'hlt_tgt) hst_tgt $$ Hslot
      have hdiff_id : ∀ j, 0 ≤ j → j < 0 + pool.threads.length → j ≠ 0 + target.toNat →
          some tid.toNat ≠ some j → sts[j]? = sts[j]? := fun _ _ _ _ _ => rfl
      ihave Hslots_back := Hback $$ %(pool.threads[target.toNat]'hlt_tgt) %sts %hdiff_id Hslot'
      have heq_slots :
          parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts pool.pending 0
            (pool.threads.set target.toNat (pool.threads[target.toNat]'hlt_tgt)) =
          parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts pool.pending 0 pool.threads := by
        rw [List.set_getElem_self hlt_tgt]
      ihave Hϕ : iprop(|={⊤}=> Φ true) $$ [Hcont]
      · iapply Hcont $$ %true
        dsimp only; irevert Hterm; rw [Nat.zero_add]; iintro #Ht; iexact Ht
      imod Hϕ
      imodintro
      isplitr [Hϕ]
      · isplit; · ipureintro; exact hact
        isplit; · ipureintro; exact ⟨htid0, htid_lt⟩
        isplit; · ipureintro; exact hplen
        isplit; · ipureintro; exact hta
        isplitl [Hlock]; · iexact Hlock
        iexists sts; isplit; · ipureintro; exact hsts_len
        isplitl [Hauth]; · iexact Hauth
        isplitl [Hact]; · iexact Hact
        rw [← heq_slots]; iexact Hslots_back
      · iexact Hϕ
    | Enabled | BlockedOnJoin _ | BlockedOnLock _ =>
      dsimp only
      ihave Hϕ : iprop(|={⊤}=> Φ false) $$ [Hcont]
      · iapply Hcont $$ %false; itrivial
      imod Hϕ
      imodintro
      isplitr [Hϕ]
      · isplit; · ipureintro; exact hact
        isplit; · ipureintro; exact ⟨htid0, htid_lt⟩
        isplit; · ipureintro; exact hplen
        isplit; · ipureintro; exact hta
        isplitl [Hlock]; · iexact Hlock
        iexists sts; isplit; · ipureintro; exact hsts_len
        isplitl [Hauth]; · iexact Hauth
        isplitl [Hact]; · iexact Hact
        iexact Hslots
      · iexact Hϕ

private theorem parConc_sound_lockAcquireGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (lockId : LockId) (Φ : Bool → IProp GF) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.lockAcquire lockId) Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool (.lockAcquire lockId)).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  unfold parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, %htid, %hplen, %hta, Hlock, %sts, %hlens, Hauth, Hact, Hslots⟩, %E, Hopen⟩
  iapply fupd_iwp_itree
  imod Hopen with ⟨%h0, %st, Hlog, Hk⟩
  icases (par_lock_logical_lookup pool.locks lockId.toNat st) $$ Hlock Hlog with
    ⟨⟨%hlt_lock, %hmatch⟩, Hlock, Hlog⟩
  have hnot0 : ¬ lockId < 0 := Int.not_lt.mpr h0
  cases st with
  | LockedBy owner =>
    have hp := hmatch owner rfl
    have hget_l : SpecList.get? pool.locks lockId = some (.LockedBy owner) := by
      unfold SpecList.get?; simp only [hnot0, ↓reduceIte, hp]
    erw [handleConcReq_lockAcquire_locked pool lockId owner hget_l]
    dsimp only [iwp_itree]
    imod Hk $$ Hlog with Hϕ
    imodintro; imodintro
    isplitr [Hϕ]
    · isplit; · ipureintro; exact hact
      isplit; · ipureintro; exact htid
      isplit; · ipureintro; exact hplen
      isplit; · ipureintro; exact hta
      isplitl [Hlock]; · iexact Hlock
      iexists sts; isplit; · ipureintro; exact hlens
      isplitl [Hauth]; · iexact Hauth
      isplitl [Hact]; · iexact Hact
      iexact Hslots
    · iexact Hϕ
  | Unlocked =>
    have hp_elem : pool.locks[lockId.toNat]? = some (pool.locks[lockId.toNat]'hlt_lock) :=
      List.getElem?_eq_getElem hlt_lock
    cases hp_val : (pool.locks[lockId.toNat]'hlt_lock) with
    | Unlocked =>
      have hp : pool.locks[lockId.toNat]? = some .Unlocked := by rw [hp_elem, hp_val]
      have hget_l : SpecList.get? pool.locks lockId = some .Unlocked := by
        unfold SpecList.get?; simp only [hnot0, ↓reduceIte, hp]
      erw [handleConcReq_lockAcquire_unlocked pool lockId hget_l]
      dsimp only [iwp_itree]
      imod (par_lock_acquire_unlocked pool.locks lockId.toNat tid hp) $$ Hlock with ⟨Hlock', Hwok⟩
      imod (par_lock_claim (pool.locks.set lockId.toNat (.LockedBy tid)) lockId.toNat tid)
        $$ Hlock' Hwok Hlog with ⟨Hlock'', Hown, Hlog'⟩
      imod Hk $$ %true Hlog' with Hcont
      imodintro; imodintro
      isplitr [Hcont Hown]
      · isplit; · ipureintro; exact hact
        isplit; · ipureintro; exact htid
        isplit; · ipureintro; exact hplen
        isplit; · ipureintro; exact hta
        isplitl [Hlock'']; · rw [hact]; iexact Hlock''
        iexists sts; isplit; · ipureintro; exact hlens
        isplitl [Hauth]; · iexact Hauth
        isplitl [Hact]; · iexact Hact
        iexact Hslots
      · iapply Hcont; iexact Hown
    | LockedBy owner =>
      have hp : pool.locks[lockId.toNat]? = some (.LockedBy owner) := by rw [hp_elem, hp_val]
      have hget_l : SpecList.get? pool.locks lockId = some (.LockedBy owner) := by
        unfold SpecList.get?; simp only [hnot0, ↓reduceIte, hp]
      erw [handleConcReq_lockAcquire_locked pool lockId owner hget_l]
      dsimp only [iwp_itree]
      imod Hk $$ %false Hlog with Hcont
      imodintro; imodintro
      isplitr [Hcont]
      · isplit; · ipureintro; exact hact
        isplit; · ipureintro; exact htid
        isplit; · ipureintro; exact hplen
        isplit; · ipureintro; exact hta
        isplitl [Hlock]; · iexact Hlock
        iexists sts; isplit; · ipureintro; exact hlens
        isplitl [Hauth]; · iexact Hauth
        isplitl [Hact]; · iexact Hact
        iexact Hslots
      · iapply Hcont; itrivial

private theorem parConc_sound_lockRelease_uncontendedGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (lockId : LockId) (Φ : Unit → IProp GF)
    (hget_l : SpecList.get? pool.locks lockId = some (.LockedBy pool.active_thread))
    (huncont : pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) = false) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.lockRelease lockId) Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool (.lockRelease lockId)).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  erw [handleConcReq_lockRelease_uncontended pool lockId hget_l huncont]
  unfold parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, %htid, %hplen, %hta, Hlock, %sts, %hlens, Hauth, Hact, Hslots⟩, %h0, Hown, %E, Hopen⟩
  iapply fupd_iwp_itree
  imod Hopen with ⟨%st, Hlog, Hk⟩
  ihave %hlook := par_lock_owner_logical_locked pool.locks lockId.toNat tid st $$ Hlock Hown Hlog
  have hst : st = .LockedBy tid := hlook.1
  subst hst
  imod (par_lock_release_uncontended pool.locks lockId.toNat tid) $$ Hlock Hown Hlog with
    ⟨_, Hlock', Hlog'⟩
  dsimp only [iwp_itree]
  imod Hk $$ Hlog' with Hϕ
  imodintro; imodintro
  isplitr [Hϕ]
  · isplit; · ipureintro; exact hact
    isplit; · ipureintro; exact htid
    isplit; · ipureintro; exact hplen
    isplit; · ipureintro; exact hta
    isplitl [Hlock']; · iexact Hlock'
    iexists sts; isplit; · ipureintro; exact hlens
    isplitl [Hauth]; · iexact Hauth
    isplitl [Hact]; · iexact Hact
    iexact Hslots
  · iexact Hϕ

private theorem parThreadFullSlot_unblock_lock {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) (i : Nat) (t : Thread M) (lid : LockId)
    (i_tid : ThreadId) (hid : (i : ThreadId) = i_tid)
    (ht : t.state = .BlockedOnLock lid) (physLocks : SpecList LockState) :
    parThreadFullSlot env H_mem H_raceMem TermPost sts ps i t -∗
      par_lock_woken lid.toNat i_tid -∗
      par_lock_interp physLocks ={⊤}=∗
      (par_lock_interp physLocks ∗
        parThreadFullSlot env H_mem H_raceMem TermPost sts ps i { t with state := .Enabled }) := by
  subst hid
  unfold parThreadFullSlot parThreadStateSlot
  have hbl : (ThreadState.BlockedOnLock lid == ThreadState.Terminated) = false := rfl
  have heb : (({ t with state := .Enabled } : Thread M).state == .Terminated) = false := rfl
  simp only [ht, hbl, heb, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%hs, Htok, %pendOpt, %hp, Hslot⟩ Hwok Hinterp
  cases pendOpt with
  | some _ => icases Hslot with %Hf; exact False.elim Hf
  | none =>
    imod Hslot $$ Hwok %physLocks Hinterp with ⟨Hinterp', Hsteps⟩
    imodintro
    isplitl [Hinterp']; · iexact Hinterp'
    isplit; · ipureintro; exact hs
    isplitl [Htok]; · iexact Htok
    iexists none
    isplit; · ipureintro; exact hp
    iexact Hsteps

private theorem parConc_sound_lockRelease_contendedGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (lockId : LockId) (Φ : Unit → IProp GF)
    (hget_l : SpecList.get? pool.locks lockId = some (.LockedBy pool.active_thread))
    (hcont : pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) = true) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.lockRelease lockId) Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool (.lockRelease lockId)).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  erw [handleConcReq_lockRelease_contended pool lockId hget_l hcont]
  dsimp only [iwp_itree, base_iHandler]
  unfold parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, ⟨%htid0, %htid_lt⟩, %hplen, %hta, Hlock, %sts, %hsts_len, Hauth, Hact, Hslots⟩, %h0, Hown, %E, Hopen⟩
  imodintro
  iintro %x
  have hpred := x.property
  dsimp only at hpred
  cases hget_x : SpecList.get? pool.threads x.val with
  | none => simp [hget_x] at hpred
  | some t_acq =>
    dsimp only
    have hx_0 : 0 ≤ x.val := by
      unfold SpecList.get? at hget_x
      split at hget_x
      · cases hget_x
      · exact Int.not_lt.mp ‹_›
    have hx_lt : x.val.toNat < pool.threads.length := by
      unfold SpecList.get? at hget_x
      have hnot : ¬ x.val < 0 := Int.not_lt.mpr hx_0
      simp only [hnot, ↓reduceIte] at hget_x
      exact (List.getElem?_eq_some_iff.mp hget_x).1
    have hst_acq : t_acq.state = .BlockedOnLock lockId := by
      have ht_blk : (t_acq.state == .BlockedOnLock lockId) = true := by simpa [hget_x] using hpred
      cases h : t_acq.state with
      | BlockedOnLock lid' => rw [h] at ht_blk; rw [beq_iff_eq.mp (by exact ht_blk : (lid' == lockId) = true)]
      | Enabled | Terminated | BlockedOnJoin _ => rw [h] at ht_blk; cases ht_blk
    have hne_act : (some tid.toNat) ≠ some (0 + x.val.toNat) := by
      intro heq; injection heq with h'
      rcases hta with ⟨ta, hta_get, hta_en⟩
      have h1 : pool.threads[x.val.toNat]? = some t_acq := by
        unfold SpecList.get? at hget_x; simpa [Int.not_lt.mpr hx_0] using hget_x
      have hxeq : x.val.toNat = tid.toNat := by omega
      rw [hxeq, hta_get] at h1; cases h1; rw [hta_en] at hst_acq; cases hst_acq
    iapply fupd_iwp_itree
    imod Hopen with ⟨%st, Hlog, Hk⟩
    ihave %hlook := par_lock_owner_logical_locked pool.locks lockId.toNat tid st $$ Hlock Hown Hlog
    have hst : st = .LockedBy tid := hlook.1
    subst hst
    imod (par_lock_release_contended pool.locks lockId.toNat tid x.val) $$ Hlock Hown Hlog with
      ⟨_, Hlock', Hwok, Hlog'⟩
    imod Hk $$ Hlog' with Hϕ
    imodintro
    dsimp only [iwp_itree]
    ihave ⟨Hslot, Hback⟩ := parThreadSlots_split_slot env H_mem H_raceMem TermPost
      (some tid.toNat) sts pool.pending 0 x.val.toNat pool.threads hx_lt hne_act $$ Hslots
    have hx_get_elem : pool.threads[x.val.toNat]'hx_lt = t_acq := by
      unfold SpecList.get? at hget_x
      have hnot : ¬ x.val < 0 := Int.not_lt.mpr hx_0
      simp only [hnot, ↓reduceIte, List.getElem?_eq_getElem hx_lt] at hget_x
      exact Option.some.inj hget_x
    have hx_int : ((0 + x.val.toNat : Nat) : ThreadId) = x.val := by
      simp [Int.toNat_of_nonneg hx_0]
    have hslot_eq_t : pool.threads[x.val.toNat]'hx_lt = t_acq := hx_get_elem
    imod (parThreadFullSlot_unblock_lock env H_mem H_raceMem TermPost sts pool.pending (0 + x.val.toNat)
      (pool.threads[x.val.toNat]'hx_lt) lockId x.val hx_int (by rw [hslot_eq_t]; exact hst_acq)
      (pool.locks.set lockId.toNat (.LockedBy x.val))) $$ Hslot Hwok Hlock' with ⟨Hlock'', Hslot'⟩
    imodintro
    isplitr [Hϕ]
    · isplit; · ipureintro; exact hact
      isplit; · ipureintro; exact ⟨htid0, by simp [htid_lt]⟩
      isplit; · ipureintro; simp [hplen]
      isplit
      · ipureintro
        rcases hta with ⟨ta, hta_get, hta_en⟩
        have hne_n : x.val.toNat ≠ tid.toNat := fun h => hne_act (by rw [h, Nat.zero_add])
        exact ⟨ta, by simp [List.getElem?_set_ne hne_n, hta_get], hta_en⟩
      isplitl [Hlock'']; · iexact Hlock''
      iexists sts; isplit; · ipureintro; simp [hsts_len]
      isplitl [Hauth]; · iexact Hauth
      isplitl [Hact]; · iexact Hact
      have hdiff : ∀ j, 0 ≤ j → j < 0 + pool.threads.length → j ≠ 0 + x.val.toNat →
          some tid.toNat ≠ some j → sts[j]? = sts[j]? := fun _ _ _ _ _ => rfl
      iapply Hback $$ %{ t_acq with state := .Enabled } %sts %hdiff
      have hslot_eq_t2 : ({ pool.threads[x.val.toNat]'hx_lt with state := .Enabled } : Thread M) =
          { t_acq with state := .Enabled } := by rw [hslot_eq_t]
      rw [← hslot_eq_t2]; iexact Hslot'
    · iexact Hϕ

private theorem parConc_state_interp_lookup_ownerGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M) (lockId : LockId) (h0 : 0 ≤ lockId) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool -∗
      par_lock_owner lockId.toNat tid -∗
      ⌜SpecList.get? pool.locks lockId = some (.LockedBy pool.active_thread)⌝ ∗
      parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗ par_lock_owner lockId.toNat tid := by
  unfold parConc_state_interpGen
  iintro ⟨%hact, %htid, %hplen, %hta, Hlock, %sts, %hlens, Hauth, Hact, Hslots⟩ Hown
  icases (par_lock_owner_lookup pool.locks lockId.toNat tid) $$ Hlock Hown with
    ⟨⟨%hlt_l, %hp_l⟩, Hlock, Hown⟩
  isplit
  · ipureintro
    unfold SpecList.get?
    have hnot : ¬ lockId < 0 := Int.not_lt.mpr h0
    simp only [hnot, ↓reduceIte, hp_l, hact]
  · isplitr [Hown]
    · isplit; · ipureintro; exact hact
      isplit; · ipureintro; exact htid
      isplit; · ipureintro; exact hplen
      isplit; · ipureintro; exact hta
      isplitl [Hlock]; · iexact Hlock
      iexists sts; isplit; · ipureintro; exact hlens
      isplitl [Hauth]; · iexact Hauth
      isplitl [Hact]; · iexact Hact
      iexact Hslots
    · iexact Hown

private theorem parConc_sound_lockReleaseGen {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (allow_finish : Bool)
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M)
    (lockId : LockId) (Φ : Unit → IProp GF) :
    parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.lockRelease lockId) Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool (.lockRelease lockId)).run
        (fun r => iprop(parConc_state_interpGen allow_finish env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  dsimp only [parConc_iHandler]
  iintro ⟨Hp, %h0, Hown, %E, Hopen⟩
  icases (parConc_state_interp_lookup_ownerGen allow_finish env H_mem H_raceMem TermPost tid pool lockId h0) $$ Hp Hown with
    ⟨%hget_l, Hp, Hown⟩
  cases hany : pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) with
  | false =>
    iapply (parConc_sound_lockRelease_uncontendedGen allow_finish env H_mem H_raceMem TermPost tid pool lockId Φ hget_l hany)
    isplitl [Hp]; · iexact Hp
    dsimp only [parConc_iHandler]
    isplit; · ipureintro; exact h0
    isplitl [Hown]; · iexact Hown
    iexists E; iexact Hopen
  | true =>
    iapply (parConc_sound_lockRelease_contendedGen allow_finish env H_mem H_raceMem TermPost tid pool lockId Φ hget_l hany)
    isplitl [Hp]; · iexact Hp
    dsimp only [parConc_iHandler]
    isplit; · ipureintro; exact h0
    isplitl [Hown]; · iexact Hown
    iexists E; iexact Hopen

private theorem parConc_sound_finishBottomFrame {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (pool : SchedulerPool M) (Φ : Unit → IProp GF) :
    parConc_state_interp env H_mem H_raceMem TermPost tid pool ∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle .finishBottomFrame Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (SchedulerPool.handleConcReq pool .finishBottomFrame).run
        (fun r => iprop(parConc_state_interp env H_mem H_raceMem TermPost tid r.2 ∗ Φ r.1)) := by
  unfold parConc_state_interp parConc_state_interpGen parConc_iHandler
  iintro ⟨⟨%hact, ⟨%htid0, %htid_lt⟩, %hplen, %hta, Hlock, %sts, %hsts_len, Hauth, Hact, Hslots⟩, %hne0, %E, Hopen⟩
  have hact_ne : pool.active_thread ≠ 0 := by rw [hact]; exact hne0
  erw [handleConcReq_finishBottomFrame pool hact_ne]
  iapply fupd_iwp_itree
  imod Hopen with ⟨Hhalf_user, Hk⟩
  unfold parActiveStatusSlotGen
  icases Hact with (⟨%hs_run, Hhalf_mach⟩ | ⟨⟨_, _, %hs_term⟩, #Hterm_ex⟩)
  · imod (thread_status_finish sts tid.toNat) $$ Hauth Hhalf_mach Hhalf_user with
      ⟨⟨%hlt_sts, _⟩, Hauth', #Hterm⟩
    dsimp only [iwp_itree]
    imod Hk $$ Hterm with Hϕ
    imodintro; imodintro
    isplitr [Hϕ]
    · isplit; · ipureintro; exact hact
      isplit
      · ipureintro
        refine ⟨htid0, ?_⟩
        rw [wakeJoinersAux_length]; exact htid_lt
      isplit
      · ipureintro
        rw [wakeJoinersAux_length, hplen]
      isplit
      · ipureintro
        rcases hta with ⟨ta, hta_get, hta_en⟩
        refine ⟨ta, ?_, hta_en⟩
        have hbeq_f : (ThreadState.Enabled == ThreadState.BlockedOnJoin pool.active_thread) = false := rfl
        rw [wakeJoinersAux_getElem?, hta_get]
        dsimp only
        rw [hta_en, hbeq_f]
        rfl
      isplitl [Hlock]; · iexact Hlock
      iexists (sts.set tid.toNat .Terminated)
      isplit
      · ipureintro
        rw [wakeJoinersAux_length, List.length_set, hsts_len]
      isplitl [Hauth']; · iexact Hauth'
      isplitr [Hslots]
      · iright
        isplit
        · ipureintro
          refine ⟨rfl, fun h => hne0 ?_, ?_⟩
          · have h' := congrArg Int.ofNat h
            simpa [Int.toNat_of_nonneg htid0] using h'
          · simp [hlt_sts]
        · iexact Hterm
      · have hcongr :
            parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts pool.pending 0
              (wakeJoinersAux pool.active_thread pool.threads) ⊢
              parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) (sts.set tid.toNat .Terminated) pool.pending 0
                (wakeJoinersAux pool.active_thread pool.threads) :=
          parThreadSlots_congr env H_mem H_raceMem TermPost (some tid.toNat) 0 _
            (fun k _ _ hne => List.getElem?_set_ne (fun h => hne (by rw [h])))
            (fun _ _ _ _ => rfl)
        iapply hcongr
        iapply (parThreadSlots_wakeJoiners env H_mem H_raceMem TermPost (some tid.toNat) sts pool.pending
          pool.active_thread 0 pool.threads)
        isplitl [Hslots]; · iexact Hslots
        rw [hact]; iexact Hterm
    · iexact Hϕ
  · ihave %hlook := thread_status_lookup sts tid.toNat (.own (Qp.half 1)) .Running $$ Hauth Hhalf_user
    rw [hs_term] at hlook; cases hlook.2

/-- Soundness of `parConc_iHandler` against `SchedulerPool.handleConcReq` under `parConc_state_interp`. -/
theorem parConc_handler_sound {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) :
    StatefulHandlerSound
      (parConc_state_interp env H_mem H_raceMem TermPost tid)
      SchedulerPool.handleConcReq
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)
      (base_iHandler inst.Provenance)
      TermPost := by
  intro pool q Φ
  cases q with
  | spawn initFrame => exact parConc_sound_spawnGen true env H_mem H_raceMem TermPost tid pool initFrame Φ
  | join target => exact parConc_sound_joinGen true env H_mem H_raceMem TermPost tid pool target Φ
  | lockCreate => exact parConc_sound_lockCreateGen true env H_mem H_raceMem TermPost tid pool Φ
  | lockAcquire lockId => exact parConc_sound_lockAcquireGen true env H_mem H_raceMem TermPost tid pool lockId Φ
  | lockRelease lockId => exact parConc_sound_lockReleaseGen true env H_mem H_raceMem TermPost tid pool lockId Φ
  | finishBottomFrame => exact parConc_sound_finishBottomFrame env H_mem H_raceMem TermPost tid pool Φ

end ParConcStateInterp

/-! ## 5. `TreeNoFinish`, `TreeTerminatedOnly`, and `stepLang` Soundness -/

section StepLangFinishLemmas

/-- A `LangStepSig M` tree never emits `.finishBottomFrame`. -/
def TreeNoFinish {M α : Type} [Memory M] :
    ITree (LangStepSig M) (Except TerminationInfo α) → Prop
  | .ret _ => True
  | .vis (.inl (.inl _)) k => ∀ r, TreeNoFinish (k r)
  | .vis (.inl (.inr .finishBottomFrame)) _ => False
  | .vis (.inl (.inr _)) k => ∀ r, TreeNoFinish (k r)
  | .vis (.inr _) k => ∀ r, TreeNoFinish (k r)

/-- A `LangStepSig M` tree containing only base events whose `.ok t` leaves satisfy `t.state = .Terminated`. -/
def TreeTerminatedBase {M : Type} [Memory M] :
    ITree (LangStepSig M) (Except TerminationInfo (Thread M)) → Prop
  | .ret (.ok t) => t.state = .Terminated
  | .ret (.error _) => True
  | .vis (.inl (.inl _)) k => ∀ r, TreeTerminatedBase (k r)
  | .vis _ _ => False

/-- Every `.ret (.ok t)` leaf of a `LangStepSig M` tree satisfies `t.state = .Terminated`,
and after `.finishBottomFrame`, only base events (no memory or concurrency ops) occur. -/
def TreeTerminatedOnly {M : Type} [Memory M] :
    ITree (LangStepSig M) (Except TerminationInfo (Thread M)) → Prop
  | .ret (.ok t) => t.state = .Terminated
  | .ret (.error _) => True
  | .vis (.inl (.inr .finishBottomFrame)) k => ∀ r, TreeTerminatedBase (k r)
  | .vis _ k => ∀ r, TreeTerminatedOnly (k r)

private theorem expandNonAtomic_noFinish {M α : Type} [inst : Memory M]
    (tr : ITree (LangStepSig M) (Except TerminationInfo α)) (h : TreeNoFinish tr) :
    RaceTreeNoFinish (expandNonAtomic tr) := by
  induction tr with
  | ret _ => trivial
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | castq⟩)
    · exact fun r => ih r (h r)
    · cases cq with
      | finishBottomFrame => exact False.elim h
      | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ =>
        exact fun r => ih r (h r)
    · cases mq with
      | store _ _ _ atom =>
        cases atom with
        | Atomic => exact fun r => ih r (h r)
        | None =>
          intro tokOpt; cases tokOpt with
          | none => exact ih () (h ())
          | some _ => intro () (); exact ih () (h ())
      | storeUnwrap _ _ _ atom =>
        cases atom with
        | Atomic => exact fun r => ih r (h r)
        | None =>
          intro tokOpt; cases tokOpt with
          | none => exact ih () (h ())
          | some _ => intro () (); exact ih () (h ())
      | load _ _ _ atom =>
        cases atom with
        | Atomic => exact fun r => ih r (h r)
        | None =>
          intro ⟨bs, tokOpt⟩; cases tokOpt with
          | none => exact ih bs (h bs)
          | some _ => intro () (); exact ih bs (h bs)
      | allocate _ _ _ | deallocate _ _ _ _ | atomicRmw _ _ _ _
      | isDereferenceable _ _ | dereferenceable _ _
      | retagPtr _ _ _ _ _ _ | endCall _ | leakCheck =>
        exact fun r => ih r (h r)
    · exact fun r => ih r (h r)

private theorem expandNonAtomic_terminatedBase {M : Type} [inst : Memory M]
    (tr : ITree (LangStepSig M) (Except TerminationInfo (Thread M))) (h : TreeTerminatedBase tr) :
    RaceTreeTerminatedBase (expandNonAtomic tr) := by
  induction tr with
  | ret res => cases res with | ok _ => exact h | error _ => trivial
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | mq)
    · exact fun r => ih r (h r)
    · exact False.elim h
    · exact False.elim h

private theorem expandNonAtomic_terminatedOnly {M : Type} [inst : Memory M]
    (tr : ITree (LangStepSig M) (Except TerminationInfo (Thread M))) (h : TreeTerminatedOnly tr) :
    RaceTreeTerminatedOnly (expandNonAtomic tr) := by
  induction tr with
  | ret res => cases res with | ok _ => exact h | error _ => trivial
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | castq⟩)
    · exact fun r => ih r (h r)
    · cases cq with
      | finishBottomFrame => exact fun r => expandNonAtomic_terminatedBase (k r) (h r)
      | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ =>
        exact fun r => ih r (h r)
    · cases mq with
      | store _ _ _ atom =>
        cases atom with
        | Atomic => exact fun r => ih r (h r)
        | None =>
          intro tokOpt; cases tokOpt with
          | none => exact ih () (h ())
          | some _ => intro () (); exact ih () (h ())
      | storeUnwrap _ _ _ atom =>
        cases atom with
        | Atomic => exact fun r => ih r (h r)
        | None =>
          intro tokOpt; cases tokOpt with
          | none => exact ih () (h ())
          | some _ => intro () (); exact ih () (h ())
      | load _ _ _ atom =>
        cases atom with
        | Atomic => exact fun r => ih r (h r)
        | None =>
          intro ⟨bs, tokOpt⟩; cases tokOpt with
          | none => exact ih bs (h bs)
          | some _ => intro () (); exact ih bs (h bs)
      | allocate _ _ _ | deallocate _ _ _ _ | atomicRmw _ _ _ _
      | isDereferenceable _ _ | dereferenceable _ _
      | retagPtr _ _ _ _ _ _ | endCall _ | leakCheck =>
        exact fun r => ih r (h r)
    · exact fun r => ih r (h r)

private theorem treeNoFinish_bind_itree {M α β : Type} [Memory M]
    (t : ITree (LangStepSig M) (Except TerminationInfo α))
    (k : Except TerminationInfo α → ITree (LangStepSig M) (Except TerminationInfo β))
    (ht : TreeNoFinish t) (hk : ∀ r, TreeNoFinish (k r)) :
    TreeNoFinish (ITree.bind t k) := by
  induction t with
  | ret r => exact hk r
  | vis q f ih =>
    rcases q with (q1 | q2) | q3
    · exact fun r => ih r (ht r)
    · cases q2 with
      | finishBottomFrame => exact ht
      | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ =>
        exact fun r => ih r (ht r)
    · exact fun r => ih r (ht r)

private theorem treeNoFinish_bind {M α β : Type} [Memory M]
    (m : LangStepM M α) (f : α → LangStepM M β)
    (hm : TreeNoFinish m.run) (hf : ∀ a, TreeNoFinish (f a).run) :
    TreeNoFinish (m >>= f).run := by
  refine treeNoFinish_bind_itree m.run _ hm (fun r => ?_)
  cases r with
  | ok a => exact hf a
  | error _ => trivial

private theorem treeNoFinish_pure {M α : Type} [Memory M] (a : α) :
    TreeNoFinish (pure (f := LangStepM M) a).run := trivial

private theorem treeNoFinish_liftSpecLang {M α : Type} [inst : Memory M]
    (m : NdResultM inst.Provenance α) :
    TreeNoFinish (liftSpecLang (M := M) m).run := by
  change TreeNoFinish (ITree.inl (E₂ := MemCastSig M) (ITree.inl (E₂ := ConcSig M) m.run))
  have h : ∀ (x : ITree (MiniRustSig inst.Provenance) (Except TerminationInfo α)),
      TreeNoFinish (ITree.inl (E₂ := MemCastSig M) (ITree.inl (E₂ := ConcSig M) x)) := by
    intro x; induction x with | ret _ => trivial | vis _ _ ih => exact fun r => ih r
  exact h m.run

private theorem treeNoFinish_liftM_panic {M α : Type} [inst : Memory M]
    (m : PanicM α) :
    TreeNoFinish (liftM (n := LangStepM M) m).run := by
  induction m with
  | ret _ => trivial
  | vis _ _ _ => exact fun r => Empty.elim r

private theorem treeNoFinish_liftM_resultPanic {M α : Type} [inst : Memory M]
    (m : ResultPanicM α) :
    TreeNoFinish (liftM (n := LangStepM M) m).run := by
  change TreeNoFinish (ITree.liftPanic (E := LangStepSig M) m.run)
  have h : ∀ (x : ITree PanicSig (Except TerminationInfo α)),
      TreeNoFinish (ITree.liftPanic (E := LangStepSig M) x) := by
    intro x
    induction x with
    | ret _ => trivial
    | vis _ _ _ => exact fun r => Empty.elim r
  exact h m.run

private theorem treeNoFinish_throwUb {M α : Type} [Memory M] (msg : String) :
    TreeNoFinish (throwUb (m := LangStepM M) (α := α) msg).run :=
  trivial

private theorem treeNoFinish_specPanic {M α : Type} [Memory M] (msg : String) :
    TreeNoFinish (liftM (n := LangStepM M) (specPanic (α := α) msg : PanicM α)).run :=
  treeNoFinish_liftM_panic _

private theorem treeNoFinish_triggerMem {M : Type} [inst : Memory M]
    (q : MemReq inst.Provenance inst.FrameExtra) :
    TreeNoFinish (triggerMem (M := M) q).run := fun _ => trivial

private theorem treeNoFinish_triggerCast {M : Type} [inst : Memory M]
    (q : CastReq inst.Provenance) :
    TreeNoFinish (triggerCast (M := M) q).run := fun _ => trivial

private theorem treeNoFinish_triggerConcLang {M : Type} [inst : Memory M]
    (q : ConcReq M) (hq : q ≠ .finishBottomFrame) :
    TreeNoFinish (triggerConcLang (M := M) q).run := by
  cases q with
  | finishBottomFrame => exact absurd rfl hq
  | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ => exact fun _ => trivial

private theorem treeNoFinish_list_forIn_loop {M α β : Type} [Memory M]
    (xs : List α) (f : α → β → LangStepM M (ForInStep β))
    (hf : ∀ a b, TreeNoFinish (f a b).run) :
    ∀ (ys : List α) (init : β) (h : ∃ bs, bs ++ ys = xs),
      TreeNoFinish (List.forIn'.loop xs (fun a _ => f a) ys init h).run
  | [], _, _ => trivial
  | y :: rest, init, ⟨bs, hbs⟩ => by
    dsimp only [List.forIn'.loop]
    refine treeNoFinish_bind _ _ (hf y init) ?_
    intro step
    cases step with
    | done _ => exact trivial
    | yield b =>
      exact treeNoFinish_list_forIn_loop xs f hf rest b ⟨bs ++ [y], by simpa [List.append_assoc] using hbs⟩

private theorem treeNoFinish_list_forIn {M α β : Type} [Memory M]
    (xs : List α) (init : β) (f : α → β → LangStepM M (ForInStep β))
    (hf : ∀ a b, TreeNoFinish (f a b).run) :
    TreeNoFinish (forIn xs init f).run :=
  treeNoFinish_list_forIn_loop xs f hf xs init ⟨[], rfl⟩

private theorem treeNoFinish_specList_mapStateM {M α β σ : Type} [Memory M]
    (xs : SpecList α) (st : σ) (f : α → σ → LangStepM M (β × σ))
    (hf : ∀ a s, TreeNoFinish (f a s).run) :
    TreeNoFinish (SpecList.mapStateM xs st f).run := by
  induction xs generalizing st with
  | nil => exact trivial
  | cons x rest ih =>
    dsimp only [SpecList.mapStateM]
    refine treeNoFinish_bind _ _ (hf x st) ?_
    intro ⟨y, st1⟩
    refine treeNoFinish_bind _ _ (ih st1) ?_
    intro ⟨ys, st2⟩
    exact trivial

private theorem treeNoFinish_ensureElseUb {M : Type} [Memory M] (cond : Bool) (msg : String) :
    TreeNoFinish (ensureElseUb (m := LangStepM M) cond msg).run := by
  unfold ensureElseUb
  split <;> exact trivial

private theorem treeNoFinish_decodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → Size → LangStepM M (SpecList (AbstractByte inst.Provenance)))
    (hacc : ∀ o s, TreeNoFinish (accessor o s).run) :
    ∀ d, TreeNoFinish (decodeDiscriminant T accessor d).run
  | .Known _ => by unfold decodeDiscriminant; exact trivial
  | .Invalid => by unfold decodeDiscriminant; exact trivial
  | .Branch offset value_type fallback children => by
    rw [decodeDiscriminant.eq_3]
    refine treeNoFinish_bind _ _ (hacc offset value_type.size) ?_
    intro bytes
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
    intro res
    cases res with
    | none => exact trivial
    | some val =>
      dsimp only
      cases hfind : children.entries.find? (fun ((start, «end»), _) => start ≤ val && val < «end») with
      | none => exact treeNoFinish_decodeDiscriminant T accessor hacc fallback
      | some p =>
        cases p with
        | mk rng child =>
          have _hent := SpecMap.entries_sizeOf_lt children
          have _hlt := list_find?_sizeOf_lt
            (fun ((start, «end»), _) => start ≤ val && val < «end») children.entries hfind
          exact treeNoFinish_decodeDiscriminant T accessor hacc child
termination_by d => sizeOf d
decreasing_by
  all_goals
    try simp only [Prod.mk.sizeOf_spec] at *
    simp_wf; omega

private theorem treeNoFinish_encodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → SpecList (AbstractByte inst.Provenance) → LangStepM M Unit)
    (hacc : ∀ o bs, TreeNoFinish (accessor o bs).run)
    (tagger : SpecMap Offset (IntType × Int)) :
    TreeNoFinish (encodeDiscriminant T accessor tagger).run := by
  unfold encodeDiscriminant
  refine treeNoFinish_bind _ _ ?_ (fun _ => trivial)
  apply treeNoFinish_list_forIn
  intro ⟨o, vt, v⟩ _
  refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
  intro bytes
  refine treeNoFinish_bind _ _ (hacc o bytes) ?_
  intro (); exact trivial

local macro "prove_nf" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply treeNoFinish_pure
    | apply treeNoFinish_bind
    | apply treeNoFinish_liftSpecLang
    | apply treeNoFinish_liftM_panic
    | apply treeNoFinish_liftM_resultPanic
    | apply treeNoFinish_throwUb
    | apply treeNoFinish_ensureElseUb
    | apply treeNoFinish_triggerMem
    | apply treeNoFinish_triggerCast
    | (apply treeNoFinish_triggerConcLang; decide)
    | apply treeNoFinish_list_forIn
    | apply treeNoFinish_specList_mapStateM
    | split
    | intro _))

private theorem treeNoFinish_signedDereferenceableLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Int) :
    TreeNoFinish (signedDereferenceableLang (M := M) ptr len).run := by
  unfold signedDereferenceableLang; prove_nf

private theorem treeNoFinish_deinitLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    TreeNoFinish (deinitLang (M := M) ptr len align).run := by
  unfold deinitLang; prove_nf

private theorem treeNoFinish_storageDeadLang {M : Type} [Memory M]
    (self : StackFrame M) (loc : LocalName) :
    TreeNoFinish (self.storageDeadLang loc).run := by
  unfold StackFrame.storageDeadLang; prove_nf

private theorem treeNoFinish_storageLiveLang {M : Type} [Memory M]
    (self : StackFrame M) (loc : LocalName) :
    TreeNoFinish (self.storageLiveLang loc).run := by
  unfold StackFrame.storageLiveLang; prove_nf

private theorem treeNoFinish_teardownLocalsLang {M : Type} [Memory M]
    (frame : StackFrame M) :
    TreeNoFinish frame.teardownLocalsLang.run := by
  unfold StackFrame.teardownLocalsLang
  prove_nf

private theorem treeNoFinish_checkPtrDerefLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    TreeNoFinish (self.checkPtrDerefLang ptr ptr_ty).run := by
  unfold GlobalEnv.checkPtrDerefLang
  cases ptr_ty <;> prove_nf

mutual
  private theorem treeNoFinish_checkValueDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) (value : Value inst.Provenance) (ty : Ty) :
      TreeNoFinish (self.checkValueDerefLang value ty).run := by
    cases ty with
    | PatternedPrim innerTy pat =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;>
        exact treeNoFinish_checkValueDerefLang self _ innerTy
    | Ptr ptr_ty =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact treeNoFinish_checkPtrDerefLang self _ _ | exact treeNoFinish_liftM_panic _
    | Tuple sized_fields head_lay unsized_opt =>
      cases value <;> cases unsized_opt <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact treeNoFinish_checkTupleFieldsDerefLang self _ _ | exact treeNoFinish_liftM_panic _
    | Array elem count =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact treeNoFinish_checkArrayValsDerefLang self _ _ | exact treeNoFinish_liftM_panic _
    | Enum variants disc_ty disc sz al =>
      cases value with
      | Variant d data =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]
        dsimp only
        cases hvar : variants.get d with
        | none => exact treeNoFinish_throwUb _
        | some v =>
          cases v with
          | mk vty _vtagger =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact treeNoFinish_checkValueDerefLang self data vty
      | Ptr _ | Tuple _ | Int _ | Bool | Union _ =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; exact treeNoFinish_liftM_panic _
    | Int _ | Bool | Union _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact treeNoFinish_liftM_panic _
    | Slice _ | TraitObject _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> exact treeNoFinish_liftM_panic _
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem treeNoFinish_checkTupleFieldsDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)),
        TreeNoFinish (self.checkTupleFieldsDerefLang vals fields).run
    | [], _ => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | _ :: _, [] => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | v :: vs, (_, fty) :: rest => by
      rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]
      dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_checkValueDerefLang self v fty) ?_
      intro _
      exact treeNoFinish_checkTupleFieldsDerefLang self vs rest
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem treeNoFinish_checkArrayValsDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) (elem : Ty) (vals : List (Value inst.Provenance)) :
      TreeNoFinish (self.checkArrayValsDerefLang elem vals).run := by
    cases vals <;> rw [GlobalEnv.checkArrayValsDerefLang.eq_def] <;> prove_nf
    exact treeNoFinish_checkValueDerefLang self _ elem
    exact treeNoFinish_checkArrayValsDerefLang self elem _
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

private theorem treeNoFinish_typedStoreLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    TreeNoFinish (self.typedStoreLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreLang; prove_nf

private theorem treeNoFinish_typedStoreUnwrapLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    TreeNoFinish (self.typedStoreUnwrapLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreUnwrapLang; prove_nf

private theorem treeNoFinish_typedLoadLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    TreeNoFinish (self.typedLoadLang ptr ty align atomicity).run := by
  unfold GlobalEnv.typedLoadLang; prove_nf
  exact treeNoFinish_checkValueDerefLang self _ _

private theorem treeNoFinish_transmuteLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (val : Value inst.Provenance) (type1 type2 : Ty) :
    TreeNoFinish (self.transmuteLang val type1 type2).run := by
  unfold GlobalEnv.transmuteLang; prove_nf
  exact treeNoFinish_checkValueDerefLang self _ _

private theorem treeNoFinish_ptrOffsetInboundsLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (offset : Int) :
    TreeNoFinish (self.ptrOffsetInboundsLang ptr offset).run := by
  unfold GlobalEnv.ptrOffsetInboundsLang
  refine treeNoFinish_bind _ _ (treeNoFinish_signedDereferenceableLang ptr offset) ?_
  intro _; prove_nf

local macro "prove_nf_env" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply treeNoFinish_pure
    | apply treeNoFinish_bind
    | apply treeNoFinish_liftSpecLang
    | apply treeNoFinish_liftM_panic
    | apply treeNoFinish_liftM_resultPanic
    | apply treeNoFinish_throwUb
    | apply treeNoFinish_ensureElseUb
    | apply treeNoFinish_triggerMem
    | apply treeNoFinish_triggerCast
    | (apply treeNoFinish_triggerConcLang; decide)
    | apply treeNoFinish_list_forIn
    | apply treeNoFinish_specList_mapStateM
    | apply treeNoFinish_signedDereferenceableLang
    | apply treeNoFinish_deinitLang
    | apply treeNoFinish_storageDeadLang
    | apply treeNoFinish_storageLiveLang
    | apply treeNoFinish_teardownLocalsLang
    | apply treeNoFinish_checkPtrDerefLang
    | apply treeNoFinish_checkValueDerefLang
    | apply treeNoFinish_typedStoreLang
    | apply treeNoFinish_typedStoreUnwrapLang
    | apply treeNoFinish_typedLoadLang
    | apply treeNoFinish_transmuteLang
    | apply treeNoFinish_ptrOffsetInboundsLang
    | split
    | intro _))

private theorem treeNoFinish_evalCastOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : CastOp) (x : Value inst.Provenance × Ty) :
    TreeNoFinish (self.evalCastOpLang op x).run := by
  unfold GlobalEnv.evalCastOpLang
  cases op <;> dsimp only <;> prove_nf_env

private theorem treeNoFinish_evalUnOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : UnOp) (x : Value inst.Provenance × Ty) :
    TreeNoFinish (self.evalUnOpLang op x).run := by
  unfold GlobalEnv.evalUnOpLang
  cases op <;> dsimp only <;> first
    | exact treeNoFinish_evalCastOpLang self _ _
    | prove_nf_env

private theorem treeNoFinish_evalBinOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : BinOp) (x y : Value inst.Provenance × Ty) :
    TreeNoFinish (self.evalBinOpLang op x y).run := by
  unfold GlobalEnv.evalBinOpLang
  cases op <;> dsimp only <;> prove_nf_env

private theorem treeNoFinish_placeLoadLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    TreeNoFinish (self.placeLoadLang place ty).run := by
  unfold GlobalEnv.placeLoadLang
  prove_nf_env

private theorem treeNoFinish_placeStoreLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    TreeNoFinish (self.placeStoreLang place val ty).run := by
  unfold GlobalEnv.placeStoreLang
  prove_nf_env

private theorem treeNoFinish_prepareForInplacePassingLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    TreeNoFinish (self.prepareForInplacePassingLang place ty).run := by
  unfold GlobalEnv.prepareForInplacePassingLang; prove_nf_env

local macro "prove_nf_fast" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply treeNoFinish_pure
    | apply treeNoFinish_bind
    | apply treeNoFinish_liftSpecLang
    | apply treeNoFinish_liftM_panic
    | apply treeNoFinish_liftM_resultPanic
    | apply treeNoFinish_throwUb
    | apply treeNoFinish_ensureElseUb
    | apply treeNoFinish_triggerMem
    | apply treeNoFinish_triggerCast
    | (apply treeNoFinish_triggerConcLang; decide)
    | apply treeNoFinish_typedStoreLang
    | apply treeNoFinish_typedStoreUnwrapLang
    | apply treeNoFinish_typedLoadLang
    | apply treeNoFinish_ptrOffsetInboundsLang
    | split
    | intro _))

private theorem treeNoFinish_createFrameLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (func : Function) (pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    TreeNoFinish (self.createFrameLang func pop_action caller_conv caller_ret_ty caller_args).run := by
  unfold GlobalEnv.createFrameLang
  refine treeNoFinish_bind _ _ (treeNoFinish_storageLiveLang _ _) ?_
  intro _
  refine treeNoFinish_bind _ _ (treeNoFinish_list_forIn _ _ _ fun _ _ => by
    dsimp only; prove_nf_fast) ?_
  intro frame
  dsimp only
  prove_nf_fast
  apply treeNoFinish_list_forIn
  intro ⟨_, _, _⟩ _; dsimp only; prove_nf_fast

private theorem treeNoFinish_loadRawDataLang {M : Type} [inst : Memory M]
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    TreeNoFinish (GlobalEnv.loadRawDataLang (M := M) ptr ptr_ty).run := by
  unfold GlobalEnv.loadRawDataLang; prove_nf_fast

private theorem treeNoFinish_evalSharedIntrinsicLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (intrinsic : IntrinsicOp)
    (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    TreeNoFinish (self.evalSharedIntrinsicLang intrinsic arguments ret_ty).run := by
  unfold GlobalEnv.evalSharedIntrinsicLang
  cases intrinsic
  case AtomicCompareExchange =>
    dsimp only
    split; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; rotate_left; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; · exact trivial
    split; rotate_left; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_triggerMem _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun o => ?_
    cases o with
    | none => dsimp only; exact treeNoFinish_liftM_panic _
    | some _ => exact trivial
  case AtomicFetchAndOp _ =>
    dsimp only
    split; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; rotate_left; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; · exact trivial
    split; rotate_left; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine treeNoFinish_bind _ _ (treeNoFinish_triggerMem _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun o => ?_
    cases o with
    | none => dsimp only; exact treeNoFinish_liftM_panic _
    | some _ => exact trivial
  all_goals
    dsimp only; prove_nf_fast <;>
      first
      | exact treeNoFinish_loadRawDataLang _ _
      | exact treeNoFinish_checkValueDerefLang self _ _

private theorem treeNoFinish_specList_mutateAtM {M T O : Type} [Memory M]
    (l : SpecList T) (i : Int) (f : T → LangStepM M (O × T))
    (hf : ∀ x, TreeNoFinish (f x).run) :
    TreeNoFinish (SpecList.mutateAtM l i f).run := by
  unfold SpecList.mutateAtM
  prove_nf_fast
  exact hf _

private theorem treeNoFinish_mutateCurStack {M α : Type} [Memory M]
    (self : Thread M) (f : SpecList (StackFrame M) → LangStepM M (α × SpecList (StackFrame M)))
    (hf : ∀ s, TreeNoFinish (f s).run) :
    TreeNoFinish (self.mutateCurStack f).run := by
  unfold Thread.mutateCurStack
  prove_nf_fast
  exact hf _

private theorem treeNoFinish_mutateCurFrame {M α : Type} [Memory M]
    (self : Thread M) (f : StackFrame M → LangStepM M (α × StackFrame M))
    (hf : ∀ fr, TreeNoFinish (f fr).run) :
    TreeNoFinish (self.mutateCurFrame f).run := by
  unfold Thread.mutateCurFrame
  split
  · exact treeNoFinish_liftM_panic _
  · refine treeNoFinish_bind _ _ (treeNoFinish_specList_mutateAtM _ _ f hf) ?_
    intro _; exact trivial

private theorem treeNoFinish_evalPlaceIndexTail {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (thin_ptr : ThinPointer inst.Provenance)
    (metaOpt : Option (PointerMeta inst.Provenance)) (aligned : Bool)
    (ty : Ty) (index : Int) (self2 : Thread M) (elem_ty : Ty) (count : Int) :
    TreeNoFinish (ExceptT.run (do
      if decide (index < 0) || decide (index ≥ count) then
        throwUb "access to out-of-bounds index"
      let elemLay ← liftM (elem_ty.layout inst.T)
      let elem_size ← liftM (elemLay.expectSize "WF ensures array & slice elements are sized")
      let offset ← liftM (elem_size.mulM index)
      let tyLay ← liftM (ty.layout inst.T)
      let totalSize ← liftM (env.computeSize tyLay metaOpt)
      liftM (assertM (offset ≤ totalSize)
        "sanity check: the indexed offset should not be outside what the type allows.")
      let ptr ← env.ptrOffsetInboundsLang thin_ptr offset.bytes
      Pure.pure (({ ptr := ptr.widen none, aligned := aligned }, elem_ty), self2) :
        LangStepM M ((Place inst.Provenance × Ty) × Thread M))) := by
  split
  · exact treeNoFinish_throwUb _
  · refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
    refine treeNoFinish_bind _ _ (treeNoFinish_ptrOffsetInboundsLang env _ _) fun _ => ?_
    exact trivial

mutual
  private theorem treeNoFinish_evalValueLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : ValueExpr) :
      TreeNoFinish (self.evalValueLang env val).run := by
    cases val with
    | Constant _ _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only; prove_nf_env
    | Tuple exprs _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueListLang self env exprs) ?_
      intro _; exact trivial
    | Union _ expr _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only; prove_nf_env
      exact treeNoFinish_evalValueLang self env expr
    | Variant _ data _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only; prove_nf_env
      exact treeNoFinish_evalValueLang self env data
    | GetDiscriminant placeExpr =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env placeExpr) ?_
      intro ((place, ty), self1)
      cases ty with
      | Enum _ _ discriminator _ _ =>
        dsimp only
        split
        · exact treeNoFinish_throwUb _
        · refine treeNoFinish_bind _ _ (treeNoFinish_decodeDiscriminant inst.T _ (fun _ _ => by
            prove_nf_env) discriminator) ?_
          intro discOpt; cases discOpt <;> exact trivial
      | Int _ | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ | Slice _ | TraitObject _ | PatternedPrim _ _ =>
        exact treeNoFinish_liftM_panic _
    | Load source =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env source) ?_
      intro ((place, ty), self1)
      refine treeNoFinish_bind _ _ (treeNoFinish_placeLoadLang env place ty) ?_
      intro _; exact trivial
    | AddrOf target ptr_ty =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env target) ?_
      intro ((place, _ty), self1)
      prove_nf_env
      apply treeNoFinish_mutateCurFrame
      intro _; prove_nf_fast
    | UnOp op operand =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self env operand) ?_
      intro (operandVal, self1)
      refine treeNoFinish_bind _ _ (treeNoFinish_evalUnOpLang env op operandVal) ?_
      intro _; exact trivial
    | BinOp op left right =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self env left) ?_
      intro (leftVal, self1)
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self1 env right) ?_
      intro (rightVal, self2)
      refine treeNoFinish_bind _ _ (treeNoFinish_evalBinOpLang env op leftVal rightVal) ?_
      intro _; exact trivial

  private theorem treeNoFinish_evalValueListLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (exprs : List ValueExpr), TreeNoFinish (self.evalValueListLang env exprs).run
    | [] => by rw [Thread.evalValueListLang.eq_def]; trivial
    | e :: rest => by
      rw [Thread.evalValueListLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self env e) ?_
      intro ((_, _), self1)
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueListLang self1 env rest) ?_
      intro _; exact trivial

  private theorem treeNoFinish_evalPlaceLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (place : PlaceExpr) :
      TreeNoFinish (self.evalPlaceLang env place).run := by
    cases place with
    | Local _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only; prove_nf_env
    | Deref operand _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self env operand) ?_
      intro _; prove_nf_env
    | Field rootExpr _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env rootExpr) ?_
      intro _; prove_nf_env
    | Index rootExpr indexExpr =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env rootExpr) ?_
      intro p1
      rcases p1 with ⟨⟨root, ty⟩, self1⟩
      dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self1 env indexExpr) ?_
      intro p2
      rcases p2 with ⟨⟨idxVal, _⟩, self2⟩
      dsimp only
      cases idxVal with
      | Int index =>
        dsimp only
        cases ty with
        | Array elem count =>
          exact treeNoFinish_evalPlaceIndexTail env root.ptr.thin_pointer root.ptr.metadata
            root.aligned (elem.Array count) index self2 elem count
        | Slice elem =>
          dsimp only
          cases root.ptr.metadata with
          | none => intro r; exact Empty.elim r
          | some m =>
            cases m with
            | ElementCount count =>
              exact treeNoFinish_evalPlaceIndexTail env root.ptr.thin_pointer
                (some (.ElementCount count)) root.aligned elem.Slice index self2 elem count
            | VTablePointer _ => intro r; exact Empty.elim r
        | Int _ | Bool | Ptr _ | Tuple _ _ _ | Union _ | Enum _ _ _ _ _ | TraitObject _ | PatternedPrim _ _ =>
          intro r; exact Empty.elim r
      | Bool | Union _ | Ptr _ | Tuple _ | Variant _ _ =>
        exact treeNoFinish_liftM_panic _
    | Downcast rootExpr _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env rootExpr) ?_
      intro _; prove_nf_env
end

mutual
  private theorem treeNoFinish_retagValLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool) :
      TreeNoFinish (self.retagValLang env val ty fn_entry).run := by
    cases ty with
    | Int _ | Bool | Union _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact treeNoFinish_liftM_panic _
    | Ptr _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | exact trivial
        | exact treeNoFinish_liftM_panic _
        | (prove_nf_fast; apply treeNoFinish_mutateCurFrame; intro _; prove_nf_fast)
    | PatternedPrim innerTy _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact treeNoFinish_retagValLang self env _ innerTy fn_entry
    | Tuple sized_fields _ _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | (refine treeNoFinish_bind _ _ (treeNoFinish_retagTupleFieldsLang self env _ sized_fields fn_entry) ?_;
           intro _; exact trivial)
        | prove_nf_fast
    | Array elem _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | (refine treeNoFinish_bind _ _ (treeNoFinish_retagArrayValsLang self env _ elem fn_entry) ?_;
           intro _; exact trivial)
        | prove_nf_fast
    | Enum variants _ _ _ _ =>
      cases val with
      | Variant d data =>
        rw [Thread.retagValLang.eq_def]
        dsimp only
        cases hvar : variants.get d with
        | none => exact treeNoFinish_liftM_panic _
        | some v =>
          cases v with
          | mk vty _vtagger =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            refine treeNoFinish_bind _ _ (treeNoFinish_retagValLang self env data vty fn_entry) ?_
            intro _; exact trivial
      | Int _ | Bool | Union _ | Ptr _ | Tuple _ =>
        rw [Thread.retagValLang.eq_def]; dsimp only; prove_nf_fast
    | Slice _ | TraitObject _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;> prove_nf_fast
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem treeNoFinish_retagTupleFieldsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)) (fn_entry : Bool),
        TreeNoFinish (self.retagTupleFieldsLang env vals fields fn_entry).run
    | [], _, _ => by rw [Thread.retagTupleFieldsLang.eq_def]; trivial
    | _ :: _, [], _ => by rw [Thread.retagTupleFieldsLang.eq_def]; trivial
    | v :: vs, (_, fty) :: fs, fn_entry => by
      rw [Thread.retagTupleFieldsLang.eq_def]
      dsimp only
      refine treeNoFinish_bind _ _ (treeNoFinish_retagValLang self env v fty fn_entry) ?_
      intro (_, self1)
      refine treeNoFinish_bind _ _ (treeNoFinish_retagTupleFieldsLang self1 env vs fs fn_entry) ?_
      intro _; exact trivial
  termination_by _ fields _ => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem treeNoFinish_retagArrayValsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (vals : List (Value inst.Provenance)) (elem : Ty)
      (fn_entry : Bool) :
      TreeNoFinish (self.retagArrayValsLang env vals elem fn_entry).run := by
    cases vals <;> rw [Thread.retagArrayValsLang.eq_def] <;> dsimp only
    · trivial
    · refine treeNoFinish_bind _ _ (treeNoFinish_retagValLang self env _ elem fn_entry) ?_
      intro (_, self1)
      refine treeNoFinish_bind _ _ (treeNoFinish_retagArrayValsLang self1 env _ elem fn_entry) ?_
      intro _; exact trivial
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

private theorem treeNoFinish_evalStatementLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (stmt : Statement) :
    TreeNoFinish (self.evalStatementLang env stmt).run := by
  unfold Thread.evalStatementLang
  cases stmt with
  | Assign dst src =>
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env dst) ?_
    intro ((place, ty), self1)
    refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self1 env src) ?_
    intro ((val, _), self2)
    refine treeNoFinish_bind _ _ (treeNoFinish_placeStoreLang env place val ty) ?_
    intro _; exact trivial
  | PlaceMention p =>
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env p) ?_
    intro _; exact trivial
  | SetDiscriminant dst value =>
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env dst) ?_
    intro ((place, ty), self1)
    cases ty with
    | Enum variants _ _ _ _ =>
      dsimp only
      split
      · exact treeNoFinish_throwUb _
      · cases variants.get value with
        | none => exact treeNoFinish_liftM_panic _
        | some variant =>
          refine treeNoFinish_bind _ _ (treeNoFinish_encodeDiscriminant inst.T _ (fun _ _ => by
            prove_nf_env) variant.tagger) ?_
          intro _; exact trivial
    | Int _ | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ | Slice _ | TraitObject _ | PatternedPrim _ _ =>
      exact treeNoFinish_liftM_panic _
  | Validate place fn_entry =>
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env place) ?_
    intro ((p, ty), self1)
    refine treeNoFinish_bind _ _ (treeNoFinish_placeLoadLang env p ty) ?_
    intro val0
    refine treeNoFinish_bind _ _ (treeNoFinish_retagValLang self1 env val0 ty fn_entry) ?_
    intro (val1, self2)
    refine treeNoFinish_bind _ _ (treeNoFinish_placeStoreLang env p val1 ty) ?_
    intro _; exact trivial
  | Deinit place =>
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env place) ?_
    intro _; prove_nf_env
  | StorageLive loc =>
    refine treeNoFinish_bind _ _ (treeNoFinish_mutateCurFrame self _ fun _ => by prove_nf_env) ?_
    intro _; exact trivial
  | StorageDead loc =>
    refine treeNoFinish_bind _ _ (treeNoFinish_mutateCurFrame self _ fun _ => by prove_nf_env) ?_
    intro _; exact trivial

private theorem treeNoFinish_evalIntrinsicLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (intrinsic : IntrinsicOp)
    (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    TreeNoFinish (self.evalIntrinsicLang env intrinsic arguments ret_ty).run := by
  unfold Thread.evalIntrinsicLang
  cases intrinsic with
  | Lock lk =>
    cases lk <;> dsimp only <;> prove_nf_fast
  | Spawn =>
    dsimp only
    split
    · exact treeNoFinish_throwUb _
    · refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
      intro _
      refine treeNoFinish_bind _ _ (treeNoFinish_liftM_resultPanic _) ?_
      intro _
      refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
      intro (_, data_ptr_ty)
      cases data_ptr_ty <;> dsimp only
      all_goals try exact treeNoFinish_throwUb _
      cases ret_ty <;> dsimp only
      all_goals try exact treeNoFinish_throwUb _
      refine treeNoFinish_bind _ _ (treeNoFinish_createFrameLang env _ _ _ _ _) ?_
      intro _; prove_nf_fast
  | Join =>
    dsimp only; prove_nf_fast
  | GetUnwindPayload =>
    dsimp only; prove_nf_fast
  | _ =>
    exact treeNoFinish_bind _ _ (treeNoFinish_evalSharedIntrinsicLang env _ arguments ret_ty) fun _ => trivial

private theorem treeNoFinish_evalArgumentLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (arg : ArgumentExpr) :
    TreeNoFinish (self.evalArgumentLang env arg).run := by
  unfold Thread.evalArgumentLang
  cases arg with
  | ByValue v => exact treeNoFinish_evalValueLang self env v
  | InPlace p =>
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env p) ?_
    intro ((place, ty), self1)
    refine treeNoFinish_bind _ _ (treeNoFinish_placeLoadLang env place ty) ?_
    intro _
    refine treeNoFinish_bind _ _ (treeNoFinish_prepareForInplacePassingLang env place ty) ?_
    intro _; exact trivial

private theorem treeNoFinish_evalCallLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value inst.Provenance × Ty))
    (caller_ret : Place inst.Provenance × Ty) (next_block unwind_block : Option BbName) :
    TreeNoFinish (self.evalCallLang env callee caller_conv arguments caller_ret next_block unwind_block).run := by
  unfold Thread.evalCallLang
  refine treeNoFinish_bind _ _ (treeNoFinish_createFrameLang env callee _ caller_conv _ arguments) ?_
  intro frame
  refine treeNoFinish_bind _ _ (treeNoFinish_mutateCurStack self _ fun _ => trivial) ?_
  intro _; exact trivial

private theorem treeTerminatedOnly_bind {M α : Type} [Memory M]
    (m : LangStepM M α) (f : α → LangStepM M (Thread M))
    (hm : TreeNoFinish m.run)
    (hf : ∀ a, TreeTerminatedOnly (f a).run) :
    TreeTerminatedOnly (m >>= f).run := by
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run]
  have aux : ∀ (t : ITree (LangStepSig M) (Except TerminationInfo α)),
      TreeNoFinish t →
      TreeTerminatedOnly (ITree.bind t (ExceptT.bindCont f)) := by
    intro t ht
    induction t with
    | ret r =>
      cases r with
      | ok a => exact hf a
      | error _ => trivial
    | vis q k ih =>
      rcases q with (⟨bq | cq⟩ | mq)
      · exact fun r => ih r (ht r)
      · cases cq with
        | finishBottomFrame => exact False.elim ht
        | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ =>
          exact fun r => ih r (ht r)
      · exact fun r => ih r (ht r)
  exact aux m.run hm

private theorem treeNoFinish_or_terminatedOnly_evalTerminatorLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (terminator : Terminator) :
    TreeNoFinish (self.evalTerminatorLang env terminator).run ∨
    TreeTerminatedOnly (self.evalTerminatorLang env terminator).run := by
  unfold Thread.evalTerminatorLang
  cases terminator with
  | Goto _ =>
    left; dsimp only; exact treeNoFinish_liftM_panic _
  | Switch val _ _ =>
    left; dsimp only
    refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self env val) ?_
    intro _; prove_nf_fast
  | Unreachable =>
    left; dsimp only; exact treeNoFinish_throwUb _
  | Call callee caller_conv arguments ret_expr next_block unwind_block =>
    left; dsimp only
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env ret_expr) ?_
    intro ((ret_place, ret_ty), self1)
    refine treeNoFinish_bind _ _ (treeNoFinish_prepareForInplacePassingLang env ret_place ret_ty) ?_
    intro _
    refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self1 env callee) ?_
    intro ((callee_val, _), self2)
    refine treeNoFinish_bind _ _ (treeNoFinish_liftM_resultPanic _) ?_
    intro _
    refine treeNoFinish_bind _ _ (treeNoFinish_specList_mapStateM _ _ _ fun arg th =>
      treeNoFinish_evalArgumentLang th env arg) ?_
    intro _; exact treeNoFinish_evalCallLang _ _ _ _ _ _ _ _
  | Return =>
    dsimp only
    unfold Thread.mutateCurStack
    dsimp only [SpecList.pop]
    cases hlast : self.stack.getLast? with
    | none =>
      left
      simp only [Option.unwrapM.eq_def, Specr.specPanic, Bind.bind, ExceptT.bind,
        Pure.pure, ExceptT.pure]
      intro r; exact Empty.elim r
    | some topFr =>
      cases hpop : topFr.stack_pop_action with
      | BottomOfStack =>
        right
        dsimp only [Option.unwrapM, Bind.bind, ExceptT.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure]
        refine treeTerminatedOnly_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
        refine treeTerminatedOnly_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
        refine treeTerminatedOnly_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
        refine treeTerminatedOnly_bind _ _ (treeNoFinish_liftM_panic _) fun _ => ?_
        refine treeTerminatedOnly_bind _ _ (treeNoFinish_typedLoadLang _ _ _ _ _) fun _ => ?_
        refine treeTerminatedOnly_bind _ _ (treeNoFinish_teardownLocalsLang _) fun _ => ?_
        simp only [hpop]
        intro _
        dsimp only [ITree.inl, ITree.bind, ExceptT.bindCont, Specr.assertM, ExceptT.lift,
          MonadLift.monadLift, liftM, ITree.liftPanic, Pure.pure, ExceptT.pure, ITree.pure,
          ExceptT.run, Specr.specPanic]
        split
        · rfl
        · intro r; exact Empty.elim r
      | BackToCaller next_block _ caller_ret_ptr =>
        left
        dsimp only [Option.unwrapM, Bind.bind, ExceptT.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure]
        refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
        intro _
        refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
        intro _
        refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
        intro _
        refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
        intro _
        refine treeNoFinish_bind _ _ (treeNoFinish_typedLoadLang _ _ _ _ _) ?_
        intro _
        refine treeNoFinish_bind _ _ (treeNoFinish_teardownLocalsLang _) ?_
        intro _
        simp only [hpop]
        cases next_block <;> prove_nf_fast
  | StartUnwind payload unwind_block =>
    left; dsimp only
    refine treeNoFinish_bind _ _ (treeNoFinish_evalValueLang self env payload) ?_
    intro _; prove_nf_fast
  | StopUnwind _ =>
    left; dsimp only; prove_nf_fast
  | ResumeUnwind =>
    left; dsimp only
    refine treeNoFinish_bind _ _ (treeNoFinish_mutateCurStack self _ fun _ => by prove_nf_fast) ?_
    intro (frame, self1)
    refine treeNoFinish_bind _ _ (treeNoFinish_teardownLocalsLang frame) ?_
    intro _
    cases frame.stack_pop_action with
    | BottomOfStack => exact treeNoFinish_throwUb _
    | BackToCaller _ unwind_block _ => cases unwind_block <;> prove_nf_fast
  | Intrinsic intrinsic arguments ret_expr next_block =>
    left; dsimp only
    refine treeNoFinish_bind _ _ (treeNoFinish_evalPlaceLang self env ret_expr) ?_
    intro ((ret_place, ret_ty), self1)
    refine treeNoFinish_bind _ _ (treeNoFinish_specList_mapStateM _ _ _ fun arg th =>
      treeNoFinish_evalValueLang th env arg) ?_
    intro (evalArgs, self2)
    refine treeNoFinish_bind _ _ (treeNoFinish_evalIntrinsicLang self2 env intrinsic evalArgs ret_ty) ?_
    intro (val, self3)
    refine treeNoFinish_bind _ _ (treeNoFinish_placeStoreLang env ret_place val ret_ty) ?_
    intro _; cases next_block <;> prove_nf_fast

private theorem panicM_bind_cases {M α : Type} [Memory M] (p : PanicM α) :
    (∃ a, ∀ {β : Type} (f : α → LangStepM M β),
      ((liftM p : LangStepM M α) >>= f).run = (f a).run) ∨
    (∀ (f : α → LangStepM M (Thread M)),
      TreeNoFinish ((liftM p : LangStepM M α) >>= f).run ∧
      TreeTerminatedOnly ((liftM p : LangStepM M α) >>= f).run) := by
  cases p with
  | ret a => left; exact ⟨a, fun _ => rfl⟩
  | vis q k => right; intro _; exact ⟨fun r => Empty.elim r, fun r => Empty.elim r⟩

/-- Every `Thread.stepLang` tree either contains no `.finishBottomFrame` event (`TreeNoFinish`)
or guarantees that every `.ok t` leaf has `t.state = .Terminated` (`TreeTerminatedOnly`). -/
theorem stepLang_finish_dichotomy {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) :
    TreeNoFinish (self.stepLang env).run ∨
    TreeTerminatedOnly (self.stepLang env).run := by
  unfold Thread.stepLang
  rcases panicM_bind_cases (M := M) self.curFrame with ⟨frame, hfr⟩ | hbot
  · rw [hfr]
    rcases panicM_bind_cases (M := M) (frame.func.blocks.indexAtM frame.next_block) with ⟨block, hblk⟩ | hbot2
    · rw [hblk]
      dsimp only
      split
      · exact treeNoFinish_or_terminatedOnly_evalTerminatorLang self env block.terminator
      · left
        refine treeNoFinish_bind _ _ (treeNoFinish_liftM_panic _) ?_
        intro stmt
        refine treeNoFinish_bind _ _ (treeNoFinish_evalStatementLang self env stmt) ?_
        intro self1
        prove_nf_fast
    · have := hbot2 (fun block =>
        if frame.next_stmt == SpecList.len block.statements then
          self.evalTerminatorLang env block.terminator
        else do
          let stmt ← liftM (SpecList.indexAtM block.statements frame.next_stmt)
          let self1 ← self.evalStatementLang env stmt
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          return self2)
      exact Or.inl this.1
  · have := hbot (fun frame => do
      let block ← liftM (frame.func.blocks.indexAtM frame.next_block)
      if frame.next_stmt == SpecList.len block.statements then
        self.evalTerminatorLang env block.terminator
      else do
        let stmt ← liftM (SpecList.indexAtM block.statements frame.next_stmt)
        let self1 ← self.evalStatementLang env stmt
        let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
          pure ((), { fr with next_stmt := fr.next_stmt + 1 })
        return self2)
    exact Or.inl this.1

end StepLangFinishLemmas

/-! ## 6. Multi-Threaded `Machine.step` Coinductive Iris Bridge -/

section ParConcBridge

private theorem iwp_stepUntilYield_noFinish {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq H_raceMem
      (base_iHandler inst.Provenance) TermPost)
    (tid : ThreadId)
    (tr : PendingStep M) (htr : RaceTreeNoFinish tr)
    (shared : SharedMem M) (pool : SchedulerPool M)
    (Φ : Thread M → IProp GF) :
    parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool ∗
      state_interp shared ∗
      iwp_itree
        (((base_iHandler inst.Provenance).sum
          (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
        TermPost tr Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost (stepUntilYield tr shared pool)
        (fun (outcome, shared', pool') =>
          iprop(parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool' ∗
            state_interp shared' ∗
            match outcome with
            | .inl th => Φ th
            | .inr k' =>
                ⌜RaceTreeNoFinish k'⌝ ∗
                |={⊤,∅}=> ▷ |={∅,⊤}=>
                  iwp_itree
                    (((base_iHandler inst.Provenance).sum
                      (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
                    TermPost k' Φ)) := by
  let H_conc := parConc_iHandler M (par_thread_steps env H_mem TermPost) tid
  let conc_interp := parConc_state_interpGen false env H_mem H_raceMem TermPost tid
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
      iapply (ih r (htr r) shared pool)
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hk
    · cases rcq with
      | yield =>
        change iprop(conc_interp pool ∗ state_interp shared ∗
            |={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=>
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k ()) Φ) ⊢
          iprop(|={⊤}=> conc_interp pool ∗ state_interp shared ∗
            (⌜RaceTreeNoFinish (k ())⌝ ∗
              |={⊤,∅}=> ▷ |={∅,⊤}=>
                iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k ()) Φ))
        iintro ⟨Hconc, Hmem, >Hupd⟩
        imodintro
        isplitl [Hconc]; · iexact Hconc
        isplitl [Hmem]; · iexact Hmem
        isplit; · ipureintro; exact htr ()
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
        have hsound : ∀ Ψ,
            conc_interp pool ∗ H_conc.handle cq Ψ ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq cq).run
                (fun (r, s') => iprop(conc_interp s' ∗ Ψ r)) := by
          intro Ψ
          cases cq with
          | finishBottomFrame => exact False.elim htr
          | spawn f => exact parConc_sound_spawnGen false env H_mem H_raceMem TermPost tid pool f Ψ
          | join tgt => exact parConc_sound_joinGen false env H_mem H_raceMem TermPost tid pool tgt Ψ
          | lockCreate => exact parConc_sound_lockCreateGen false env H_mem H_raceMem TermPost tid pool Ψ
          | lockAcquire lid => exact parConc_sound_lockAcquireGen false env H_mem H_raceMem TermPost tid pool lid Ψ
          | lockRelease lid => exact parConc_sound_lockReleaseGen false env H_mem H_raceMem TermPost tid pool lid Ψ
        have htr_k : ∀ r, RaceTreeNoFinish (k r) := by
          intro r
          cases cq with
          | finishBottomFrame => exact False.elim htr
          | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ => exact htr r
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
          hsound _
        ihave Hstep := hcs $$ [Hconc Hcq]
        · isplitl [Hconc]; · iexact Hconc
          iexact Hcq
        ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
          (pool.handleConcReq cq).run Ψ (state_interp shared) $$ Hmem Hstep
        iapply iwp_itree_mono $$ Hfr
        intro (resp, pool')
        dsimp only [Ψ, ExceptT.run, ExceptT.mk]
        iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
        iapply (ih resp (htr_k resp) shared pool')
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
      ihave Hstep := hRaceMemSound shared rq _ $$ [Hmem Hrq]
      · isplitl [Hmem]; · iexact Hmem
        iexact Hrq
      ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
        (shared.handleRaceMemCastReq rq).run _ (conc_interp pool) $$ Hconc Hstep
      iapply iwp_itree_mono $$ Hfr
      intro (resp, shared')
      dsimp only [ExceptT.run, ExceptT.mk]
      iintro ⟨⟨Hmem', Hk⟩, Hconc'⟩
      iapply (ih resp (htr resp) shared' pool)
      isplitl [Hconc']; · iexact Hconc'
      isplitl [Hmem']; · iexact Hmem'
      iexact Hk

private theorem iwp_stepUntilYield_terminatedBase {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (tr : PendingStep M) (htr : RaceTreeTerminatedBase tr)
    (shared : SharedMem M) (pool : SchedulerPool M)
    (Φ : Thread M → IProp GF) :
    parConc_state_interpGen true env H_mem H_raceMem TermPost tid pool ∗
      state_interp shared ∗
      iwp_itree
        (((base_iHandler inst.Provenance).sum
          (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
        TermPost tr Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost (stepUntilYield tr shared pool)
        (fun (outcome, shared', pool') =>
          match outcome with
          | .inl th =>
              iprop(⌜th.state = .Terminated⌝ ∗
                parConc_state_interpGen true env H_mem H_raceMem TermPost tid pool' ∗
                state_interp shared' ∗ Φ th)
          | .inr k' =>
              iprop(⌜RaceTreeTerminatedOnly k'⌝ ∗
                parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool' ∗
                state_interp shared' ∗
                |={⊤,∅}=> ▷ |={∅,⊤}=>
                  iwp_itree
                    (((base_iHandler inst.Provenance).sum
                      (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
                    TermPost k' Φ)) := by
  let H_conc := parConc_iHandler M (par_thread_steps env H_mem TermPost) tid
  let conc_interp := parConc_state_interpGen true env H_mem H_raceMem TermPost tid
  induction tr with
  | ret res =>
    cases res with
    | ok th =>
      dsimp only [stepUntilYield, iwp_itree]
      iintro ⟨Hconc, Hmem, >Hφ⟩
      imodintro
      isplit; · ipureintro; exact htr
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
      iapply (ih r (htr r))
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hk
    · exact False.elim htr
    · exact False.elim htr

private theorem iwp_stepUntilYield_terminatedOnly {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq H_raceMem
      (base_iHandler inst.Provenance) TermPost)
    (tid : ThreadId)
    (tr : PendingStep M) (htr : RaceTreeTerminatedOnly tr)
    (shared : SharedMem M) (pool : SchedulerPool M)
    (Φ : Thread M → IProp GF) :
    parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool ∗
      state_interp shared ∗
      iwp_itree
        (((base_iHandler inst.Provenance).sum
          (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
        TermPost tr Φ ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost (stepUntilYield tr shared pool)
        (fun (outcome, shared', pool') =>
          match outcome with
          | .inl th =>
              iprop(⌜th.state = .Terminated⌝ ∗
                parConc_state_interpGen true env H_mem H_raceMem TermPost tid pool' ∗
                state_interp shared' ∗ Φ th)
          | .inr k' =>
              iprop(⌜RaceTreeTerminatedOnly k'⌝ ∗
                parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool' ∗
                state_interp shared' ∗
                |={⊤,∅}=> ▷ |={∅,⊤}=>
                  iwp_itree
                    (((base_iHandler inst.Provenance).sum
                      (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
                    TermPost k' Φ)) := by
  let H_conc := parConc_iHandler M (par_thread_steps env H_mem TermPost) tid
  let conc_interp_f := parConc_state_interpGen false env H_mem H_raceMem TermPost tid
  let conc_interp_t := parConc_state_interpGen true env H_mem H_raceMem TermPost tid
  induction tr generalizing shared pool with
  | ret res =>
    cases res with
    | ok th =>
      dsimp only [stepUntilYield, iwp_itree]
      iintro ⟨Hconc, Hmem, >Hφ⟩
      imodintro
      isplit; · ipureintro; exact htr
      isplitl [Hconc]
      · iapply (parConc_state_interpGen_false_to_true env H_mem H_raceMem TermPost tid pool) $$ Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hφ
    | error info =>
      dsimp only [stepUntilYield, iwp_itree]
      iintro ⟨_, _, >Ht⟩
      imodintro; iexact Ht
  | vis q k ih =>
    rcases q with (⟨bq | rcq⟩ | rq)
    · change iprop(conc_interp_f pool ∗ state_interp shared ∗
          |={⊤}=> (base_iHandler inst.Provenance).handle bq
            (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)) ⊢
        iprop(|={⊤}=> (base_iHandler inst.Provenance).handle bq
          (fun r => iwp_itree (base_iHandler inst.Provenance) TermPost (stepUntilYield (k r) shared pool) _))
      iintro ⟨Hconc, Hmem, >Hbq⟩
      imodintro
      iapply (base_iHandler inst.Provenance).mono $$ [Hconc Hmem] Hbq
      iintro %r Hk
      iapply (ih r (htr r) shared pool)
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hk
    · cases rcq with
      | yield =>
        change iprop(conc_interp_f pool ∗ state_interp shared ∗
            |={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=>
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k ()) Φ) ⊢
          iprop(|={⊤}=> ⌜RaceTreeTerminatedOnly (k ())⌝ ∗ conc_interp_f pool ∗ state_interp shared ∗
            |={⊤,∅}=> ▷ |={∅,⊤}=>
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k ()) Φ)
        iintro ⟨Hconc, Hmem, >Hupd⟩
        imodintro
        isplit; · ipureintro; exact htr ()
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
        change iprop(conc_interp_f pool ∗ state_interp shared ∗
            |={⊤}=> H_conc.handle cq
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)) ⊢ _
        cases cq with
        | finishBottomFrame =>
          iintro ⟨Hconc, Hmem, Hcq⟩
          iapply fupd_iwp_itree
          imod Hcq
          imodintro
          iapply iwp_itree_bind_raw
          ihave Hconc_t := parConc_state_interpGen_false_to_true env H_mem H_raceMem TermPost tid pool $$ Hconc
          let Ψ : Unit × SchedulerPool M → IProp GF :=
            fun (r, s') => iprop(conc_interp_t s' ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
          have hcs : conc_interp_t pool ∗ H_conc.handle .finishBottomFrame
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq .finishBottomFrame).run Ψ :=
            parConc_sound_finishBottomFrame env H_mem H_raceMem TermPost tid pool _
          ihave Hstep := hcs $$ [Hconc_t Hcq]
          · isplitl [Hconc_t]; · iexact Hconc_t
            iexact Hcq
          ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
            (pool.handleConcReq .finishBottomFrame).run Ψ (state_interp shared) $$ Hmem Hstep
          iapply iwp_itree_mono $$ Hfr
          intro (resp, pool')
          dsimp only [Ψ, ExceptT.run, ExceptT.mk]
          iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
          iapply (iwp_stepUntilYield_terminatedBase env state_interp H_mem H_raceMem TermPost tid
            (k resp) (htr resp) shared pool' Φ)
          isplitl [Hconc']; · iexact Hconc'
          isplitl [Hmem']; · iexact Hmem'
          iexact Hk
        | spawn f =>
          iintro ⟨Hconc, Hmem, Hcq⟩
          iapply fupd_iwp_itree; imod Hcq; imodintro; iapply iwp_itree_bind_raw
          let Ψ : ThreadId × SchedulerPool M → IProp GF :=
            fun (r, s') => iprop(conc_interp_f s' ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
          have hcs : conc_interp_f pool ∗ H_conc.handle (.spawn f)
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq (.spawn f)).run Ψ :=
            parConc_sound_spawnGen false env H_mem H_raceMem TermPost tid pool f _
          ihave Hstep := hcs $$ [Hconc Hcq]
          · isplitl [Hconc]; · iexact Hconc
            iexact Hcq
          ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
            (pool.handleConcReq (.spawn f)).run Ψ (state_interp shared) $$ Hmem Hstep
          iapply iwp_itree_mono $$ Hfr
          intro (resp, pool'); dsimp only [Ψ, ExceptT.run, ExceptT.mk]
          iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
          iapply (ih resp (htr resp) shared pool')
          isplitl [Hconc']; · iexact Hconc'
          isplitl [Hmem']; · iexact Hmem'
          iexact Hk
        | join tgt =>
          iintro ⟨Hconc, Hmem, Hcq⟩
          iapply fupd_iwp_itree; imod Hcq; imodintro; iapply iwp_itree_bind_raw
          let Ψ : Bool × SchedulerPool M → IProp GF :=
            fun (r, s') => iprop(conc_interp_f s' ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
          have hcs : conc_interp_f pool ∗ H_conc.handle (.join tgt)
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq (.join tgt)).run Ψ :=
            parConc_sound_joinGen false env H_mem H_raceMem TermPost tid pool tgt _
          ihave Hstep := hcs $$ [Hconc Hcq]
          · isplitl [Hconc]; · iexact Hconc
            iexact Hcq
          ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
            (pool.handleConcReq (.join tgt)).run Ψ (state_interp shared) $$ Hmem Hstep
          iapply iwp_itree_mono $$ Hfr
          intro (resp, pool'); dsimp only [Ψ, ExceptT.run, ExceptT.mk]
          iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
          iapply (ih resp (htr resp) shared pool')
          isplitl [Hconc']; · iexact Hconc'
          isplitl [Hmem']; · iexact Hmem'
          iexact Hk
        | lockCreate =>
          iintro ⟨Hconc, Hmem, Hcq⟩
          iapply fupd_iwp_itree; imod Hcq; imodintro; iapply iwp_itree_bind_raw
          let Ψ : LockId × SchedulerPool M → IProp GF :=
            fun (r, s') => iprop(conc_interp_f s' ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
          have hcs : conc_interp_f pool ∗ H_conc.handle .lockCreate
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq .lockCreate).run Ψ :=
            parConc_sound_lockCreateGen false env H_mem H_raceMem TermPost tid pool _
          ihave Hstep := hcs $$ [Hconc Hcq]
          · isplitl [Hconc]; · iexact Hconc
            iexact Hcq
          ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
            (pool.handleConcReq .lockCreate).run Ψ (state_interp shared) $$ Hmem Hstep
          iapply iwp_itree_mono $$ Hfr
          intro (resp, pool'); dsimp only [Ψ, ExceptT.run, ExceptT.mk]
          iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
          iapply (ih resp (htr resp) shared pool')
          isplitl [Hconc']; · iexact Hconc'
          isplitl [Hmem']; · iexact Hmem'
          iexact Hk
        | lockAcquire lid =>
          iintro ⟨Hconc, Hmem, Hcq⟩
          iapply fupd_iwp_itree; imod Hcq; imodintro; iapply iwp_itree_bind_raw
          let Ψ : Bool × SchedulerPool M → IProp GF :=
            fun (r, s') => iprop(conc_interp_f s' ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
          have hcs : conc_interp_f pool ∗ H_conc.handle (.lockAcquire lid)
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq (.lockAcquire lid)).run Ψ :=
            parConc_sound_lockAcquireGen false env H_mem H_raceMem TermPost tid pool lid _
          ihave Hstep := hcs $$ [Hconc Hcq]
          · isplitl [Hconc]; · iexact Hconc
            iexact Hcq
          ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
            (pool.handleConcReq (.lockAcquire lid)).run Ψ (state_interp shared) $$ Hmem Hstep
          iapply iwp_itree_mono $$ Hfr
          intro (resp, pool'); dsimp only [Ψ, ExceptT.run, ExceptT.mk]
          iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
          iapply (ih resp (htr resp) shared pool')
          isplitl [Hconc']; · iexact Hconc'
          isplitl [Hmem']; · iexact Hmem'
          iexact Hk
        | lockRelease lid =>
          iintro ⟨Hconc, Hmem, Hcq⟩
          iapply fupd_iwp_itree; imod Hcq; imodintro; iapply iwp_itree_bind_raw
          let Ψ : Unit × SchedulerPool M → IProp GF :=
            fun (r, s') => iprop(conc_interp_f s' ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
          have hcs : conc_interp_f pool ∗ H_conc.handle (.lockRelease lid)
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
              iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq (.lockRelease lid)).run Ψ :=
            parConc_sound_lockReleaseGen false env H_mem H_raceMem TermPost tid pool lid _
          ihave Hstep := hcs $$ [Hconc Hcq]
          · isplitl [Hconc]; · iexact Hconc
            iexact Hcq
          ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
            (pool.handleConcReq (.lockRelease lid)).run Ψ (state_interp shared) $$ Hmem Hstep
          iapply iwp_itree_mono $$ Hfr
          intro (resp, pool'); dsimp only [Ψ, ExceptT.run, ExceptT.mk]
          iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
          iapply (ih resp (htr resp) shared pool')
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
      change iprop(conc_interp_f pool ∗ state_interp shared ∗
          |={⊤}=> H_raceMem.handle rq
            (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)) ⊢ _
      iintro ⟨Hconc, Hmem, Hrq⟩
      iapply fupd_iwp_itree
      imod Hrq
      imodintro
      iapply iwp_itree_bind_raw
      ihave Hstep := hRaceMemSound shared rq _ $$ [Hmem Hrq]
      · isplitl [Hmem]; · iexact Hmem
        iexact Hrq
      ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
        (shared.handleRaceMemCastReq rq).run _ (conc_interp_f pool) $$ Hconc Hstep
      iapply iwp_itree_mono $$ Hfr
      intro (resp, shared')
      dsimp only [ExceptT.run, ExceptT.mk]
      iintro ⟨⟨Hmem', Hk⟩, Hconc'⟩
      iapply (ih resp (htr resp) shared' pool)
      isplitl [Hconc']; · iexact Hconc'
      isplitl [Hmem']; · iexact Hmem'
      iexact Hk

/-- Machine-wide coinductive invariant for multi-threaded split-step `Machine.step`. -/
def parConc_machine_inv {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (m : Machine M) : IProp GF :=
  iprop(
    ⌜m.toGlobalEnv = env⌝ ∗
    ⌜m.pending.length = m.threads.length⌝ ∗
    state_interp ⟨m.mem, m.intptrcast⟩ ∗
    par_lock_interp m.locks ∗
    ∃ (sts : List ThreadStatus),
      ⌜sts.length = m.threads.length⌝ ∗
      thread_status_auth sts ∗
      parThreadSlots env H_mem H_raceMem TermPost none sts m.pending 0 m.threads)

private def parRebuildMachine {M : Type} [Memory M] (env : GlobalEnv M)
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

private theorem step_deadlock_run {M : Type} [inst : Memory M] (m : Machine M)
    (hdead : m.threads.any (fun thread => thread.state == .Enabled) = false) :
    m.step.run = .ret (.error .Deadlock) := by
  unfold Machine.step
  simp only [hdead, Bool.not_false, ↓reduceIte]
  rfl

private theorem step_enabled_run {M : Type} [inst : Memory M] (m : Machine M)
    (heny : m.threads.any (fun thread => thread.state == .Enabled) = true) :
    let distr : IntDistribution := { start := 0, «end» := SpecList.len m.threads, divisor := 1 }
    let pred : Int → Bool := fun id =>
      match SpecList.get? m.threads id with
      | some thread => thread.state == .Enabled
      | none => false
    m.step.run =
      .vis (.pick .int (some distr) pred) (fun x =>
        (do
          let self1 : Machine M := { m with active_thread := x.val }
          let env := self1.toGlobalEnv
          let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
          let pool0 := self1.toSchedulerPool
          let pendOpt ← liftM (SpecList.indexAtM self1.pending x.val)
          let tr : PendingStep M ← match pendOpt with
            | some k => pure k
            | none => do
              let thread0 ← liftM (SpecList.indexAtM self1.threads x.val)
              pure (expandNonAtomic (thread0.stepLang env).run)
          let res ← ExceptT.mk (stepUntilYield tr shared0 pool0)
          pure (parRebuildMachine env res) : NdResultM inst.Provenance (Machine M)).run) := by
  unfold Machine.step parRebuildMachine
  simp only [heny, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [pickInt, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.run, ExceptT.mk,
    Bind.bind, Monad.toBind, liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map,
    ITree.liftPanic, ITree.bind, ITree.pure, Function.comp, Pure.pure, ExceptT.pure]
  rfl

private theorem base_iHandler_pick_eq {Prov : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
    (Φ : (MiniRustSig Prov).Resp (.pick dom distr pred) → IProp GF) :
    (base_iHandler Prov).handle (.pick dom distr pred) Φ = iprop(∀ x, Φ x) := rfl

private theorem step_tid_body_eq {M : Type} [inst : Memory M]
    (m : Machine M) (tid : ThreadId) (ta : Thread M) (pendOpt : Option (PendingStep M))
    (htid0 : 0 ≤ tid)
    (htid_get : m.threads[tid.toNat]? = some ta)
    (hpend_get : m.pending[tid.toNat]? = some pendOpt) :
    let self1 : Machine M := { m with active_thread := tid }
    let env := self1.toGlobalEnv
    let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
    let pool0 := self1.toSchedulerPool
    (do
      let pendOpt' ← liftM (SpecList.indexAtM self1.pending tid)
      let tr : PendingStep M ← match pendOpt' with
        | some k => pure k
        | none => do
          let thread0 ← liftM (SpecList.indexAtM self1.threads tid)
          pure (expandNonAtomic (thread0.stepLang env).run)
      let res ← ExceptT.mk (stepUntilYield tr shared0 pool0)
      pure (parRebuildMachine env res) : NdResultM inst.Provenance (Machine M)).run =
    (let tr : PendingStep M := match pendOpt with
       | some k => k
       | none => expandNonAtomic (ta.stepLang m.toGlobalEnv).run
     ExceptT.mk (stepUntilYield tr ⟨m.mem, m.intptrcast⟩ pool0) >>= fun res =>
       Pure.pure (parRebuildMachine m.toGlobalEnv res)).run := by
  have hidx_p : (liftM (SpecList.indexAtM m.pending tid) : NdResultM inst.Provenance (Option (PendingStep M))) =
      pure pendOpt := by
    unfold SpecList.indexAtM assertM
    simp only [decide_eq_true_eq, htid0, ↓reduceIte, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
    change ITree.liftPanic (Functor.map Except.ok ((m.pending[tid.toNat]?).unwrapM _)) = _
    rw [hpend_get]; rfl
  have hidx_t : (liftM (SpecList.indexAtM m.threads tid) : NdResultM inst.Provenance (Thread M)) =
      pure ta := by
    unfold SpecList.indexAtM assertM
    simp only [decide_eq_true_eq, htid0, ↓reduceIte, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
    change ITree.liftPanic (Functor.map Except.ok ((m.threads[tid.toNat]?).unwrapM _)) = _
    rw [htid_get]; rfl
  dsimp only [Machine.toGlobalEnv]
  rw [hidx_p, pure_bind]
  cases pendOpt with
  | some k => simp only [pure_bind]
  | none => rw [hidx_t, pure_bind]; simp only [pure_bind]

private theorem parThreadSlots_congr_threads {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (actOpt : Option Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M))) :
    ∀ (i : Nat) (ts₁ ts₂ : List (Thread M)) (hlen : ts₁.length = ts₂.length),
      (∀ k (hk1 : k < ts₁.length), actOpt ≠ some (i + k) →
        ts₁[k]'hk1 = ts₂[k]'(by rw [← hlen]; exact hk1)) →
      parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i ts₁ =
      parThreadSlots env H_mem H_raceMem TermPost actOpt sts ps i ts₂
  | _, [], [], _, _ => rfl
  | i, t₁ :: ts₁, t₂ :: ts₂, hlen, hagree => by
    have hlen' : ts₁.length = ts₂.length := by simpa using hlen
    have htail := parThreadSlots_congr_threads env H_mem H_raceMem TermPost actOpt sts ps (i + 1) ts₁ ts₂ hlen'
      (fun k hk hne => hagree (k + 1) (by simp only [List.length_cons]; omega) (by
        intro heq; apply hne; rw [heq]; congr 1; omega))
    dsimp only [parThreadSlots]
    by_cases ha : actOpt = some i
    · have hbeq : (actOpt == some i) = true := by simp [ha]
      simp only [hbeq, ↓reduceIte, htail]
    · have ht : t₁ = t₂ := hagree 0 (by simp) (by simpa using ha)
      subst ht
      simp only [htail]

private theorem parThreadFullSlot_enabled_elim {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (sts : List ThreadStatus) (ps : List (Option (PendingStep M)))
    (i : Nat) (t : Thread M) (ht : t.state = .Enabled) :
    parThreadFullSlot env H_mem H_raceMem TermPost sts ps i t ⊢
      ⌜sts[i]? = some .Running⌝ ∗
      thread_status i (.own (Qp.half 1)) .Running ∗
      ∃ pendOpt, ⌜ps[i]? = some pendOpt⌝ ∗
        match pendOpt with
        | none => par_thread_steps env H_mem TermPost (i : ThreadId) t
        | some k =>
            ⌜RaceTreeNoFinish k ∨ RaceTreeTerminatedOnly k⌝ ∗
            iwp_itree
              (((base_iHandler inst.Provenance).sum
                (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) (i : ThreadId)))).sum H_raceMem)
              TermPost k (parThreadPost env H_mem TermPost (i : ThreadId)) := by
  have hnt : (ThreadState.Enabled == ThreadState.Terminated) = false := rfl
  unfold parThreadFullSlot parThreadStateSlot
  rw [ht]
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%hs, Htok, %pendOpt, %hp, Hbody⟩
  isplit; · ipureintro; exact hs
  isplitl [Htok]; · iexact Htok
  iexists pendOpt
  isplit; · ipureintro; exact hp
  cases pendOpt <;> iexact Hbody

private theorem parThreadSlots_set_act_eq {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (act : Nat) (sts : List ThreadStatus) (ps : List (Option (PendingStep M)))
    (ts : List (Thread M)) (t1 : Thread M) :
    parThreadSlots env H_mem H_raceMem TermPost (some (0 + act)) sts ps 0 (ts.set act t1) =
    parThreadSlots env H_mem H_raceMem TermPost (some act) sts ps 0 ts := by
  rw [Nat.zero_add]
  refine parThreadSlots_congr_threads env H_mem H_raceMem TermPost (some act) sts ps 0 (ts.set act t1) ts (by simp) ?_
  intro k hk hne
  have hne' : k ≠ act := fun h => hne (by simp [h])
  exact List.getElem_set_ne (Ne.symm hne') _

private theorem parThreadPostBody_terminated {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread M) (ht : t.state = .Terminated) :
    parThreadPostBody env H_mem TermPost tid t ⊢
      thread_terminated tid.toNat := by
  unfold parThreadPostBody
  rw [ht]

private theorem parConc_machine_inv_elim {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (m : Machine M) :
    parConc_machine_inv env state_interp H_mem H_raceMem TermPost m ⊢
      ⌜m.toGlobalEnv = env⌝ ∗
      ⌜m.pending.length = m.threads.length⌝ ∗
      state_interp ⟨m.mem, m.intptrcast⟩ ∗
      par_lock_interp m.locks ∗
      ∃ (sts : List ThreadStatus),
        ⌜sts.length = m.threads.length⌝ ∗
        thread_status_auth sts ∗
        parThreadSlots env H_mem H_raceMem TermPost none sts m.pending 0 m.threads := by
  unfold parConc_machine_inv
  iintro H; iexact H

private theorem step_fupd_entails {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {P Q : IProp GF} (h : P ⊢ Q) :
    (|={⊤}[∅]▷=> P) ⊢ |={⊤}[∅]▷=> Q := by
  iintro H
  imod H; imodintro; imodintro; imod H; imodintro
  iapply h $$ H

private theorem step_fupd_frame_l' {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P Q : IProp GF) :
    P ∗ (|={⊤}[∅]▷=> Q) ⊢ |={⊤}[∅]▷=> (P ∗ Q) := by
  iintro ⟨Hp, Hq⟩
  imod Hq; imodintro; imodintro; imod Hq; imodintro
  isplitl [Hp] <;> iassumption

private theorem parConc_machine_inv_step {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq H_raceMem
      (base_iHandler inst.Provenance) TermPost)
    (hExpand : ∀ (H_conc : iHandler (ConcSig M) GF)
        (t : ITree (LangStepSig M) (Except TerminationInfo (Thread M))) (Φ : Thread M → IProp GF),
      iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem) TermPost t Φ ⊢
        iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
          TermPost (expandNonAtomic t) Φ)
    (hDeadlock : ⊢ TermPost .Deadlock)
    (m : Machine M) :
    parConc_machine_inv env state_interp H_mem H_raceMem TermPost m ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost (Machine.step m).run
        (fun m' => iprop(|={⊤}[∅]▷=> parConc_machine_inv env state_interp H_mem H_raceMem TermPost m')) := by
  cases heny : m.threads.any (fun thread => thread.state == .Enabled) with
  | false =>
    rw [step_deadlock_run m heny]
    dsimp only [iwp_itree]
    iintro _
    iapply hDeadlock
  | true =>
    rw [step_enabled_run m heny]
    dsimp only [iwp_itree]
    rw [base_iHandler_pick_eq]
    iintro Hm
    ihave ⟨%henv, %hplen, Hmem, Hlock, %sts, %hsts_len, Hauth, Hslots⟩ :=
      (parConc_machine_inv_elim env state_interp H_mem H_raceMem TermPost m) $$ Hm
    imodintro
    iintro %x
    have hpred := x.property
    dsimp only at hpred
    cases hget_x : SpecList.get? m.threads x.val with
    | none => simp [hget_x] at hpred
    | some ta =>
      have hx0 : 0 ≤ x.val := by
        unfold SpecList.get? at hget_x
        split at hget_x
        · cases hget_x
        · exact Int.not_lt.mp ‹_›
      have hget_nat : m.threads[x.val.toNat]? = some ta := by
        unfold SpecList.get? at hget_x
        have hnot : ¬ x.val < 0 := Int.not_lt.mpr hx0
        simpa [hnot] using hget_x
      have hta_en : ta.state = .Enabled := by
        have ht_en : (ta.state == .Enabled) = true := by simpa [hget_x] using hpred
        cases h : ta.state with
        | Enabled => rfl
        | Terminated | BlockedOnJoin _ | BlockedOnLock _ => rw [h] at ht_en; cases ht_en
      have hx_lt : x.val.toNat < m.threads.length :=
        (List.getElem?_eq_some_iff.mp hget_nat).1
      have hm_elem : m.threads[x.val.toNat]'hx_lt = ta := by
        have := List.getElem?_eq_getElem hx_lt
        rw [this] at hget_nat
        exact Option.some.inj hget_nat
      let tid := x.val
      let pool0 : SchedulerPool M := ({ m with active_thread := tid } : Machine M).toSchedulerPool
      let shared0 : SharedMem M := ⟨m.mem, m.intptrcast⟩
      have hset := parThreadSlots_set_act_some env H_mem H_raceMem TermPost sts m.pending 0 tid.toNat m.threads hx_lt
      rw [Nat.zero_add, hm_elem] at hset
      ihave ⟨Hslot_ta, Hslots_rem⟩ := hset.mp $$ Hslots
      ihave ⟨%hsts_tid, Hhalf_ta, %pendOpt, %hpend_get, Hbody⟩ :=
        (parThreadFullSlot_enabled_elim env H_mem H_raceMem TermPost sts m.pending tid.toNat ta hta_en) $$ Hslot_ta
      have hid_eq : ((tid.toNat : Nat) : ThreadId) = tid := Int.toNat_of_nonneg hx0
      rw [step_tid_body_eq m tid ta pendOpt hx0 hget_nat hpend_get, henv]
      have hpool0_act : pool0.active_thread = tid := rfl
      have hpool0_ths : pool0.threads = m.threads := rfl
      have hpool0_pend : pool0.pending = m.pending := rfl
      have hpool0_locks : pool0.locks = m.locks := rfl
      have hpool0_interp :
          par_lock_interp m.locks ∗ thread_status_auth sts ∗
            thread_status tid.toNat (.own (Qp.half 1)) .Running ∗
            parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts m.pending 0 m.threads ⊢
          parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool0 := by
        iintro ⟨Hl, Ha, Hhf, Hsl⟩
        unfold parConc_state_interpGen
        isplit; · ipureintro; exact hpool0_act
        isplit; · ipureintro; exact ⟨hx0, hx_lt⟩
        isplit; · ipureintro; exact hplen
        isplit; · ipureintro; exact ⟨ta, hget_nat, hta_en⟩
        isplitl [Hl]; · rw [← hpool0_locks]; iexact Hl
        iexists sts; isplit; · ipureintro; exact hsts_len
        isplitl [Ha]; · iexact Ha
        isplitl [Hhf]
        · unfold parActiveStatusSlotGen; ileft
          isplit; · ipureintro; exact hsts_tid
          iexact Hhf
        · rw [← hpool0_ths, ← hpool0_pend]; iexact Hsl
      have hstep_run : ∀ (tr : PendingStep M),
          (RaceTreeNoFinish tr ∨ RaceTreeTerminatedOnly tr) →
          parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool0 ∗
            state_interp shared0 ∗
            iwp_itree
              (((base_iHandler inst.Provenance).sum
                (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
              TermPost tr (parThreadPost env H_mem TermPost tid) ⊢
          iwp_itree (base_iHandler inst.Provenance) TermPost
            (ExceptT.mk (stepUntilYield tr shared0 pool0) >>= fun res =>
              Pure.pure (parRebuildMachine env res)).run
            (fun m' => iprop(|={⊤}[∅]▷=> parConc_machine_inv env state_interp H_mem H_raceMem TermPost m')) := by
        intro tr htr
        iintro ⟨Hpool0, Hshared0, Htr⟩
        iapply iwp_itree_bind
        have hrepack_yield : ∀ (k' : PendingStep M) (shared1 : SharedMem M) (pool1 : SchedulerPool M),
            (RaceTreeNoFinish k' ∨ RaceTreeTerminatedOnly k') →
            parConc_state_interpGen false env H_mem H_raceMem TermPost tid pool1 ∗
              state_interp shared1 ∗
              (|={⊤,∅}=> ▷ |={∅,⊤}=>
                iwp_itree
                  (((base_iHandler inst.Provenance).sum
                    (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
                  TermPost k' (parThreadPost env H_mem TermPost tid)) ⊢
            iwp_itree (base_iHandler inst.Provenance) TermPost
              (Pure.pure (f := NdResultM inst.Provenance) (parRebuildMachine env (.inr k', shared1, pool1)))
              (fun m' => iprop(|={⊤}[∅]▷=> parConc_machine_inv env state_interp H_mem H_raceMem TermPost m')) := by
          intro k' shared1 pool1 hk'
          iintro ⟨Hpool1, Hshared1, Hupd⟩
          dsimp only [iwp_itree, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk, ITree.pure]
          unfold parConc_state_interpGen
          icases Hpool1 with ⟨%hp1_act, ⟨%hp1_0, %hp1_lt⟩, %hp1_plen, %hp1_ta, Hlock1, %sts1, %hsts1_len, Hauth1, Hact1, Hslots1⟩
          dsimp only [parActiveStatusSlotGen]
          icases Hact1 with (⟨%hs1_run, Hhalf1⟩ | ⟨⟨%hfalse, _⟩, _⟩)
          · rcases hp1_ta with ⟨ta1, hta1_get, hta1_en⟩
            have hta1_elem : pool1.threads[tid.toNat]'hp1_lt = ta1 := by
              have h1 := List.getElem?_eq_getElem hp1_lt
              rw [h1] at hta1_get; exact Option.some.inj hta1_get
            let ps' := pool1.pending.set tid.toNat (some k')
            let P_st : IProp GF := iprop(state_interp shared1 ∗ par_lock_interp pool1.locks ∗
              thread_status_auth sts1 ∗ thread_status tid.toNat (.own (Qp.half 1)) .Running ∗
              parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 pool1.pending 0 pool1.threads)
            imodintro
            iapply (step_fupd_entails (P := iprop(P_st ∗
              iwp_itree
                (((base_iHandler inst.Provenance).sum
                  (raceConc_iHandler (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid))).sum H_raceMem)
                TermPost k' (parThreadPost env H_mem TermPost tid))))
            · iintro ⟨⟨Hs1, Hl1, Ha1, Hhf1, Hsl1⟩, Hk'⟩
              have hcongr_p :
                  parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 pool1.pending 0 pool1.threads ⊢
                    parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 ps' 0 pool1.threads :=
                parThreadSlots_congr env H_mem H_raceMem TermPost (some tid.toNat) 0 pool1.threads
                  (fun _ _ _ _ => rfl)
                  (fun k _ _ hne => List.getElem?_set_ne (fun h => hne (by rw [h])))
              have hmerge := (parThreadSlots_set_act_some env H_mem H_raceMem TermPost sts1 ps' 0 tid.toNat
                pool1.threads hp1_lt).mpr
              rw [Nat.zero_add, hta1_elem] at hmerge
              unfold parConc_machine_inv parRebuildMachine
              dsimp only
              isplit; · ipureintro; rfl
              isplit; · ipureintro; simp [hp1_plen]
              isplitl [Hs1]; · iexact Hs1
              isplitl [Hl1]; · iexact Hl1
              iexists sts1
              isplit; · ipureintro; exact hsts1_len
              isplitl [Ha1]; · iexact Ha1
              rw [hp1_act]
              iapply hmerge
              isplitr [Hsl1]
              · unfold parThreadFullSlot parThreadStateSlot
                have hnt1 : (ta1.state == .Terminated) = false := by rw [hta1_en]; rfl
                simp only [hnt1, Bool.false_eq_true, ↓reduceIte, hid_eq]
                rw [hta1_en]
                isplit; · ipureintro; exact hs1_run
                isplitl [Hhf1]; · iexact Hhf1
                iexists (some k')
                isplit; · ipureintro; simp [ps', hp1_plen, hp1_lt]
                isplit; · ipureintro; exact hk'
                iexact Hk'
              · iapply hcongr_p $$ Hsl1
            · iapply (step_fupd_frame_l' P_st _)
              isplitr [Hupd]
              · isplitl [Hshared1]; · iexact Hshared1
                isplitl [Hlock1]; · iexact Hlock1
                isplitl [Hauth1]; · iexact Hauth1
                isplitl [Hhalf1]; · iexact Hhalf1
                iexact Hslots1
              · iexact Hupd
          · cases hfalse
        rcases htr with hnf | hterm
        · ihave Hstep := iwp_stepUntilYield_noFinish env state_interp H_mem H_raceMem TermPost
            hRaceMemSound tid tr hnf shared0 pool0 (parThreadPost env H_mem TermPost tid) $$ [Hpool0 Hshared0 Htr]
          · isplitl [Hpool0]; · iexact Hpool0
            isplitl [Hshared0]; · iexact Hshared0
            iexact Htr
          dsimp only [ExceptT.run, ExceptT.mk]
          iapply iwp_itree_mono $$ Hstep
          intro ⟨outcome, shared1, pool1⟩
          cases outcome with
          | inr k' =>
            iintro ⟨Hpool1, Hshared1, %hnf', Hupd⟩
            iapply (hrepack_yield k' shared1 pool1 (Or.inl hnf'))
            isplitl [Hpool1]; · iexact Hpool1
            isplitl [Hshared1]; · iexact Hshared1
            iexact Hupd
          | inl t1 =>
            iintro ⟨Hpool1, Hshared1, Hpost⟩
            dsimp only [iwp_itree, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk, ITree.pure]
            unfold parConc_state_interpGen
            icases Hpool1 with ⟨%hp1_act, ⟨%hp1_0, %hp1_lt⟩, %hp1_plen, %hp1_ta, Hlock1, %sts1, %hsts1_len, Hauth1, Hact1, Hslots1⟩
            dsimp only [parActiveStatusSlotGen]
            icases Hact1 with (⟨%hs1_run, Hhalf1⟩ | ⟨⟨%hfalse, _⟩, _⟩)
            · let ps' := pool1.pending.set tid.toNat none
              let P_st : IProp GF := iprop(state_interp shared1 ∗ par_lock_interp pool1.locks ∗
                thread_status_auth sts1 ∗ thread_status tid.toNat (.own (Qp.half 1)) .Running ∗
                parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 pool1.pending 0 pool1.threads)
              imodintro
              iapply (step_fupd_entails (P := iprop(P_st ∗ parThreadPostBody env H_mem TermPost tid t1)))
              · iintro ⟨⟨Hs1, Hl1, Ha1, Hhf1, Hsl1⟩, Hpost'⟩
                unfold parThreadPostBody
                cases ht1 : t1.state with
                | Terminated =>
                  dsimp only
                  unfold thread_terminated
                  ihave %hcontra := thread_status_agree tid.toNat (.own (Qp.half 1)) .discard .Running .Terminated $$ Hhf1 Hpost'
                  cases hcontra
                | Enabled | BlockedOnJoin _ | BlockedOnLock _ =>
                  have ht1_nterm : (t1.state == .Terminated) = false := by rw [ht1]; rfl
                  have hcongr_p :
                      parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 pool1.pending 0 pool1.threads ⊢
                        parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 ps' 0 pool1.threads :=
                    parThreadSlots_congr env H_mem H_raceMem TermPost (some tid.toNat) 0 pool1.threads
                      (fun _ _ _ _ => rfl)
                      (fun k _ _ hne => List.getElem?_set_ne (fun h => hne (by rw [h])))
                  have hmerge := (parThreadSlots_set_act_some env H_mem H_raceMem TermPost sts1 ps' 0 tid.toNat
                    (pool1.threads.set tid.toNat t1) (by simpa using hp1_lt)).mpr
                  have hset_eq : (pool1.threads.set tid.toNat t1)[tid.toNat]'(by simp [hp1_lt]) = t1 := by simp
                  rw [hset_eq, parThreadSlots_set_act_eq] at hmerge
                  unfold parConc_machine_inv parRebuildMachine
                  dsimp only
                  isplit; · ipureintro; rfl
                  isplit; · ipureintro; simp [hp1_plen]
                  isplitl [Hs1]; · iexact Hs1
                  isplitl [Hl1]; · iexact Hl1
                  iexists sts1
                  isplit; · ipureintro; simp [hsts1_len]
                  isplitl [Ha1]; · iexact Ha1
                  rw [hp1_act]
                  iapply hmerge
                  isplitr [Hsl1]
                  · unfold parThreadFullSlot parThreadStateSlot
                    simp only [ht1_nterm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hid_eq]
                    rw [ht1]
                    isplit; · ipureintro; exact hs1_run
                    isplitl [Hhf1]; · iexact Hhf1
                    iexists none
                    isplit; · ipureintro; simp [ps', hp1_plen, hp1_lt]
                    iexact Hpost'
                  · iapply hcongr_p $$ Hsl1
              · iapply (step_fupd_frame_l' P_st (parThreadPostBody env H_mem TermPost tid t1))
                isplitr [Hpost]
                · isplitl [Hshared1]; · iexact Hshared1
                  isplitl [Hlock1]; · iexact Hlock1
                  isplitl [Hauth1]; · iexact Hauth1
                  isplitl [Hhalf1]; · iexact Hhalf1
                  iexact Hslots1
                · iexact Hpost
            · cases hfalse
        · ihave Hstep := iwp_stepUntilYield_terminatedOnly env state_interp H_mem H_raceMem TermPost
            hRaceMemSound tid tr hterm shared0 pool0 (parThreadPost env H_mem TermPost tid) $$ [Hpool0 Hshared0 Htr]
          · isplitl [Hpool0]; · iexact Hpool0
            isplitl [Hshared0]; · iexact Hshared0
            iexact Htr
          dsimp only [ExceptT.run, ExceptT.mk]
          iapply iwp_itree_mono $$ Hstep
          intro ⟨outcome, shared1, pool1⟩
          cases outcome with
          | inr k' =>
            iintro ⟨%hterm', Hpool1, Hshared1, Hupd⟩
            iapply (hrepack_yield k' shared1 pool1 (Or.inr hterm'))
            isplitl [Hpool1]; · iexact Hpool1
            isplitl [Hshared1]; · iexact Hshared1
            iexact Hupd
          | inl t1 =>
            iintro ⟨%ht1_term, Hpool1, Hshared1, Hpost⟩
            dsimp only [iwp_itree, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk, ITree.pure]
            unfold parConc_state_interpGen
            icases Hpool1 with ⟨%hp1_act, ⟨%hp1_0, %hp1_lt⟩, %hp1_plen, %hp1_ta, Hlock1, %sts1, %hsts1_len, Hauth1, Hact1, Hslots1⟩
            let ps' := pool1.pending.set tid.toNat none
            let P_st : IProp GF := iprop(state_interp shared1 ∗ par_lock_interp pool1.locks ∗
              thread_status_auth sts1 ∗ parActiveStatusSlotGen true tid.toNat sts1 ∗
              parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 pool1.pending 0 pool1.threads)
            imodintro
            iapply (step_fupd_entails (P := iprop(P_st ∗ parThreadPostBody env H_mem TermPost tid t1)))
            · iintro ⟨⟨Hs1, Hl1, Ha1, Hact1', Hsl1⟩, Hpost'⟩
              ihave #Hterm_wit := (parThreadPostBody_terminated env H_mem TermPost tid t1 ht1_term) $$ Hpost'
              unfold parActiveStatusSlotGen
              icases Hact1' with (⟨%hs1_run, Hhalf1⟩ | ⟨⟨_, %hne0, %hs1_term⟩, _⟩)
              · unfold thread_terminated
                ihave %hcontra := thread_status_agree tid.toNat (.own (Qp.half 1)) .discard .Running .Terminated $$ Hhalf1 Hterm_wit
                cases hcontra
              · have ht1_is_term : (t1.state == .Terminated) = true := by rw [ht1_term]; rfl
                have hcongr_p :
                    parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 pool1.pending 0 pool1.threads ⊢
                      parThreadSlots env H_mem H_raceMem TermPost (some tid.toNat) sts1 ps' 0 pool1.threads :=
                  parThreadSlots_congr env H_mem H_raceMem TermPost (some tid.toNat) 0 pool1.threads
                    (fun _ _ _ _ => rfl)
                    (fun k _ _ hne => List.getElem?_set_ne (fun h => hne (by rw [h])))
                have hmerge := (parThreadSlots_set_act_some env H_mem H_raceMem TermPost sts1 ps' 0 tid.toNat
                  (pool1.threads.set tid.toNat t1) (by simpa using hp1_lt)).mpr
                have hset_eq : (pool1.threads.set tid.toNat t1)[tid.toNat]'(by simp [hp1_lt]) = t1 := by simp
                rw [hset_eq, parThreadSlots_set_act_eq] at hmerge
                unfold parConc_machine_inv parRebuildMachine
                dsimp only
                isplit; · ipureintro; rfl
                isplit; · ipureintro; simp [hp1_plen]
                isplitl [Hs1]; · iexact Hs1
                isplitl [Hl1]; · iexact Hl1
                iexists sts1
                isplit; · ipureintro; simp [hsts1_len]
                isplitl [Ha1]; · iexact Ha1
                rw [hp1_act]
                iapply hmerge
                isplitr [Hsl1]
                · unfold parThreadFullSlot parThreadStateSlot
                  simp only [ht1_is_term, ↓reduceIte, Nat.zero_add]
                  isplit; · ipureintro; exact hs1_term
                  isplit; · iexact Hterm_wit
                  iexists none
                  isplit; · ipureintro; simp [ps', hp1_plen, hp1_lt]
                  rw [ht1_term]
                  dsimp only
                  itrivial
                · iapply hcongr_p $$ Hsl1
            · iapply (step_fupd_frame_l' P_st (parThreadPostBody env H_mem TermPost tid t1))
              isplitr [Hpost]
              · isplitl [Hshared1]; · iexact Hshared1
                isplitl [Hlock1]; · iexact Hlock1
                isplitl [Hauth1]; · iexact Hauth1
                isplitl [Hact1]; · iexact Hact1
                iexact Hslots1
              · iexact Hpost
      ihave Hpool0 := hpool0_interp $$ [Hlock Hauth Hhalf_ta Hslots_rem]
      · isplitl [Hlock]; · iexact Hlock
        isplitl [Hauth]; · iexact Hauth
        isplitl [Hhalf_ta]; · iexact Hhalf_ta
        iexact Hslots_rem
      cases pendOpt with
      | some k =>
        dsimp only
        icases Hbody with ⟨%htr_k, Hwp_k⟩
        iapply (hstep_run k htr_k)
        isplitl [Hpool0]; · iexact Hpool0
        isplitl [Hmem]; · iexact Hmem
        rw [hid_eq]; iexact Hwp_k
      | none =>
        dsimp only
        have htr_exp : RaceTreeNoFinish (expandNonAtomic (ta.stepLang env).run) ∨
            RaceTreeTerminatedOnly (expandNonAtomic (ta.stepLang env).run) :=
          match stepLang_finish_dichotomy ta env with
          | .inl hnf => .inl (expandNonAtomic_noFinish _ hnf)
          | .inr hterm => .inr (expandNonAtomic_terminatedOnly _ hterm)
        iapply (hstep_run (expandNonAtomic (ta.stepLang env).run) htr_exp)
        isplitl [Hpool0]; · iexact Hpool0
        isplitl [Hmem]; · iexact Hmem
        iapply (hExpand (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)
          (ta.stepLang env).run (parThreadPost env H_mem TermPost tid))
        rw [hid_eq]
        unfold parThreadPost parThreadPostBody
        iapply (par_thread_steps_unfold env H_mem TermPost tid ta) $$ Hbody

/-- Multi-threaded Iris WP adequacy bridge for split-step `Machine.step`:
lifts per-thread `par_thread_steps` plus initial memory, thread-status, and lock ghost state
to coinductive `iwp_steps` over `Machine.step`. -/
theorem parConc_step_iwp_bridge {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq H_raceMem
      (base_iHandler inst.Provenance) TermPost)
    (hExpand : ∀ (H_conc : iHandler (ConcSig M) GF)
        (t : ITree (LangStepSig M) (Except TerminationInfo (Thread M))) (Φ : Thread M → IProp GF),
      iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem) TermPost t Φ ⊢
        iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
          TermPost (expandNonAtomic t) Φ)
    (hDeadlock : ⊢ TermPost .Deadlock)
    (m₀ : Machine M) (t₀ : Thread M)
    (henv : m₀.toGlobalEnv = env)
    (hthreads : m₀.threads = [t₀])
    (hpending : m₀.pending = [none])
    (hstate : t₀.state = .Enabled)
    (hlocks : m₀.locks = []) :
    state_interp ⟨m₀.mem, m₀.intptrcast⟩ ∗
      thread_status_auth [.Running] ∗
      thread_status 0 (.own (Qp.half 1)) .Running ∗
      par_lock_interp [] ∗
      par_thread_steps env H_mem TermPost 0 t₀ ⊢
      iwp_steps (base_iHandler inst.Provenance) TermPost
        (fun s => (Machine.step s).run) m₀ := by
  iintro ⟨Hmem, Hauth, Hhalf, Hlock, Hsteps⟩
  iapply (iwp_steps_coind_entails (base_iHandler inst.Provenance) TermPost
    (fun s => (Machine.step s).run)
    (parConc_machine_inv env state_interp H_mem H_raceMem TermPost)
    (parConc_machine_inv_step env state_interp H_mem H_raceMem TermPost hRaceMemSound hExpand hDeadlock))
  unfold parConc_machine_inv
  isplit; · ipureintro; exact henv
  isplit; · ipureintro; simp [hthreads, hpending]
  isplitl [Hmem]; · iexact Hmem
  isplitl [Hlock]; · rw [hlocks]; iexact Hlock
  iexists [.Running]
  isplit; · ipureintro; simp [hthreads]
  isplitl [Hauth]; · iexact Hauth
  rw [hthreads, hpending]
  unfold parThreadSlots parThreadFullSlot parThreadStateSlot
  have hnone0 : (none == some 0) = false := rfl
  have h0_nterm : (ThreadState.Enabled == ThreadState.Terminated) = false := rfl
  rw [hstate]
  simp only [hnone0, h0_nterm, Bool.false_eq_true, ↓reduceIte]
  isplitl [Hhalf Hsteps]
  · isplit; · ipureintro; rfl
    isplitl [Hhalf]; · iexact Hhalf
    iexists none
    isplit; · ipureintro; rfl
    iexact Hsteps
  · dsimp only [parThreadSlots]; itrivial

end ParConcBridge

/-! ## 7. High-Level Derived Multi-Threaded Iris WP Rules -/

section ParConcWPRules

private theorem coPset_sub_top (N : Namespace) : ↑N ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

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

private theorem thread_status_running_terminated_absurd {GF : BundledGFunctors} [ThreadStatusGS GF]
    (tid : Nat) (dq : DFrac) :
    ⊢ (thread_status (GF := GF) tid dq .Running -∗ thread_terminated (GF := GF) tid -∗ ⌜False⌝) := by
  unfold thread_terminated
  iintro H1 H2
  ihave %h := thread_status_agree tid dq .discard .Running .Terminated $$ H1 H2
  cases h

instance thread_terminated_timeless_inst {GF : BundledGFunctors} [ThreadStatusGS GF] (tid : Nat) :
    Timeless (thread_terminated (GF := GF) tid) := by
  unfold thread_terminated
  infer_instance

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
    ihave %hcontra := thread_status_running_terminated_absurd target.toNat (.own (Qp.half 1)) $$ Hrun Hterm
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

/-- Direct `parConc_iHandler` rule for `.spawn initFrame` consuming `thread_count n` and allocating `join_inv`. -/
theorem parConc_handle_spawn {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (initFrame : StackFrame M)
    (n : Nat) (Q : ThreadId → IProp GF) (Φ : ThreadId → IProp GF) :
    ⊢ thread_count n -∗
      (∀ γ, ⌜0 < n⌝ -∗ finish_oblig N γ (n : Int) (Q (n : Int)) -∗
        par_thread_steps env H_mem TermPost (n : Int)
          { stack := [initFrame], state := .Enabled, unwind_payloads := [] }) -∗
      (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) -∗ Φ (n : Int)) -∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.spawn initFrame) Φ := by
  dsimp only [parConc_iHandler]
  iintro Hcnt Hchild Hcont
  iexists (⊤ : CoPset)
  imodintro
  iexists n
  isplitl [Hcnt]; · iexact Hcnt
  iintro %hgt Hcnt' Hhalf
  have hn_nat : (n : Int).toNat = n := Int.toNat_natCast n
  have hge0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have hne0 : (n : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hgt)
  imod (token_alloc (GF := GF)) with ⟨%γ_join, Hjoin⟩
  imod (token_alloc (GF := GF)) with ⟨%γ_fin, Hfin⟩
  let γ : GName × GName := (γ_join, γ_fin)
  imod (inv_alloc N ⊤ (join_inv_body γ n (Q (n : Int)))) $$ [Hhalf] with #Hinv
  · imodintro; unfold join_inv_body; ileft; iexact Hhalf
  ihave Hc := Hchild $$ %γ %hgt [Hfin]
  · unfold finish_oblig join_inv
    isplit; · ipureintro; exact hne0
    isplit; · rw [hn_nat]; iexact Hinv
    iexact Hfin
  ihave Hparent := Hcont $$ %γ %hgt Hcnt' [Hjoin]
  · unfold join_handle join_inv
    isplit; · ipureintro; exact hge0
    isplit; · rw [hn_nat]; iexact Hinv
    iexact Hjoin
  imodintro
  isplitl [Hc] <;> iassumption

/-- Derived high-level WP rule for spawning a child thread with impredicative join invariant `Q`. -/
theorem iwp_par_spawn {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (initFrame : StackFrame M)
    (n : Nat) (Q : ThreadId → IProp GF) (Φ : ThreadId → IProp GF) :
    ⊢ thread_count n -∗
      (∀ γ, ⌜0 < n⌝ -∗ finish_oblig N γ (n : Int) (Q (n : Int)) -∗
        par_thread_steps env H_mem TermPost (n : Int)
          { stack := [initFrame], state := .Enabled, unwind_payloads := [] }) -∗
      (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) -∗ Φ (n : Int)) -∗
      iwp_itree (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (triggerConcLang (.spawn initFrame)).run Φ := by
  dsimp only [triggerConcLang, liftThreadStep, triggerConc, iwp_itree, ExceptT.run, ExceptT.mk,
    ITree.inl, iHandler.sum]
  iintro Hcnt Hchild Hcont
  imodintro
  iapply ((parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).mono (.spawn initFrame) Φ
    (fun r => iprop(|={⊤}=> Φ r)))
  · iintro %r Hr; imodintro; iexact Hr
  · iapply (parConc_handle_spawn env H_mem TermPost N tid initFrame n Q Φ) $$ Hcnt Hchild Hcont

private theorem parConc_join_cont {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF] [TokenG GF]
    (N : Namespace) (γ : GName × GName) (target : ThreadId)
    (Q : IProp GF) (Φ : Bool → IProp GF) (h0 : 0 ≤ target) :
    ⊢ inv N (join_inv_body γ target.toNat Q) -∗
      token γ.1 -∗
      (∀ done : Bool,
        (match done with | true => ▷ Q | false => join_handle N γ target Q) -∗ Φ done) -∗
      (∀ done : Bool,
        (match done with | true => thread_terminated target.toNat | false => emp) -∗
          |={⊤}=> Φ done) := by
  iintro #Hinv Hjoin Hcont %done Hdone
  cases done with
  | false =>
    imodintro
    iapply Hcont $$ %false [Hjoin]
    unfold join_handle join_inv
    isplit; · ipureintro; exact h0
    isplit; · iexact Hinv
    iexact Hjoin
  | true =>
    ihave Hq := join_claim N γ target Q $$ [Hjoin] Hdone
    · unfold join_handle join_inv
      isplit; · ipureintro; exact h0
      isplit; · iexact Hinv
      iexact Hjoin
    imod Hq
    imodintro
    iapply Hcont $$ %true Hq

/-- Direct `parConc_iHandler` rule for `.join target` using `join_handle`. -/
theorem parConc_handle_join {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid target : ThreadId)
    (Q : IProp GF) (Φ : Bool → IProp GF) :
    ⊢ join_handle N γ target Q -∗
      (∀ done : Bool,
        (match done with | true => ▷ Q | false => join_handle N γ target Q) -∗ Φ done) -∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.join target) Φ := by
  dsimp only [parConc_iHandler]
  iintro Hjh Hcont
  ihave ⟨%h0, #Hinv, Hjoin⟩ :
      iprop(⌜0 ≤ target⌝ ∗ inv N (join_inv_body γ target.toNat Q) ∗ token γ.1) $$ [Hjh]
  · unfold join_handle join_inv; iexact Hjh
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hinv with ⟨Hbody, Hclose⟩
  icases (later_join_inv_body γ target.toNat Q) $$ Hbody with (Hrun | ⟨Hterm, Hfin, HQor⟩)
  · imod Hrun
    imodintro
    isplit; · ipureintro; exact h0
    iexists (.own (Qp.half 1)), .Running
    isplitl [Hrun]; · iexact Hrun
    iintro Hrun'
    imod Hclose $$ [Hrun']
    · imodintro; unfold join_inv_body; ileft; iexact Hrun'
    imodintro
    iapply (parConc_join_cont N γ target Q Φ h0) $$ Hinv Hjoin Hcont
  · imod Hterm
    imodintro
    isplit; · ipureintro; exact h0
    iexists .discard, .Terminated
    isplitl [Hterm]; · unfold thread_terminated; iexact Hterm
    iintro Hterm'
    imod Hclose $$ [Hterm' Hfin HQor]
    · unfold join_inv_body
      iright
      isplitl [Hterm']; · unfold thread_terminated; iexact Hterm'
      isplitl [Hfin]; · iexact Hfin
      iexact HQor
    imodintro
    iapply (parConc_join_cont N γ target Q Φ h0) $$ Hinv Hjoin Hcont

/-- Derived high-level WP rule for `.join target` using `join_handle`. -/
theorem iwp_par_join {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid target : ThreadId)
    (Q : IProp GF) (Φ : Bool → IProp GF) :
    ⊢ join_handle N γ target Q -∗
      (∀ done : Bool,
        (match done with | true => ▷ Q | false => join_handle N γ target Q) -∗ Φ done) -∗
      iwp_itree (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (triggerConcLang (.join target)).run Φ := by
  dsimp only [triggerConcLang, liftThreadStep, triggerConc, iwp_itree, ExceptT.run, ExceptT.mk,
    ITree.inl, iHandler.sum]
  iintro Hjh Hcont
  imodintro
  iapply ((parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).mono (.join target) Φ
    (fun r => iprop(|={⊤}=> Φ r)))
  · iintro %r Hr; imodintro; iexact Hr
  · iapply (parConc_handle_join env H_mem TermPost N γ tid target Q Φ) $$ Hjh Hcont

/-- Direct `parConc_iHandler` rule for `.finishBottomFrame`: fulfills `Q` in `join_inv`
and yields `thread_terminated tid.toNat`. -/
theorem parConc_handle_finishBottomFrame {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (Q : IProp GF) (Φ : Unit → IProp GF) :
    ⊢ finish_oblig N γ tid Q -∗
      ▷ Q -∗
      (thread_terminated tid.toNat -∗ Φ ()) -∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle .finishBottomFrame Φ := by
  dsimp only [parConc_iHandler]
  unfold finish_oblig join_inv
  iintro ⟨%hne0, #Hinv, Hfin⟩ HQ Hcont
  isplit; · ipureintro; exact hne0
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hinv with ⟨Hbody, Hclose⟩
  icases (later_join_inv_body γ tid.toNat Q) $$ Hbody with (Hrun | ⟨_, Hfin', _⟩)
  · imod Hrun
    imodintro
    isplitl [Hrun]; · iexact Hrun
    iintro #Hterm
    imod Hclose $$ [Hfin HQ]
    · unfold join_inv_body
      iright
      isplit; · iexact Hterm
      isplitl [Hfin]; · imodintro; iexact Hfin
      ileft; iexact HQ
    imodintro
    iapply Hcont $$ Hterm
  · imod Hfin'
    ihave %hcontra := token_exclusive γ.2 $$ [Hfin Hfin']
    · isplitl [Hfin] <;> iassumption
    cases hcontra

/-- Derived high-level WP rule for `.finishBottomFrame`: fulfills `Q` in `join_inv`
and returns `thread_terminated tid.toNat`. -/
theorem iwp_par_finishBottomFrame {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (Q : IProp GF) (Φ : Unit → IProp GF) :
    ⊢ finish_oblig N γ tid Q -∗
      ▷ Q -∗
      (thread_terminated tid.toNat -∗ Φ ()) -∗
      iwp_itree (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (triggerConcLang .finishBottomFrame).run Φ := by
  dsimp only [triggerConcLang, liftThreadStep, triggerConc, iwp_itree, ExceptT.run, ExceptT.mk,
    ITree.inl, iHandler.sum]
  iintro Hfin HQ Hcont
  imodintro
  iapply ((parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).mono .finishBottomFrame Φ
    (fun r => iprop(|={⊤}=> Φ r)))
  · iintro %r Hr; imodintro; iexact Hr
  · iapply (parConc_handle_finishBottomFrame env H_mem TermPost N γ tid Q Φ) $$ Hfin HQ Hcont

/-- Direct `parConc_iHandler` rule for `.lockCreate`, consuming `par_lock_count n` and allocating `is_par_lock N n R`. -/
theorem parConc_handle_lockCreate {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (n : Nat) (R : IProp GF) (Φ : LockId → IProp GF) :
    ⊢ par_lock_count n -∗
      ▷ R -∗
      (par_lock_count (n + 1) -∗ is_par_lock N n R -∗ Φ (n : Int)) -∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle .lockCreate Φ := by
  dsimp only [parConc_iHandler]
  iintro Hcnt HR Hcont
  iexists (⊤ : CoPset)
  imodintro
  iexists n
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt' Hlog
  imod (inv_alloc N ⊤ (par_lock_inv n R)) $$ [HR Hlog] with #Hlock
  · unfold par_lock_inv
    iright
    isplitl [Hlog]; · imodintro; iexact Hlog
    iexact HR
  imodintro
  unfold is_par_lock
  iapply Hcont $$ Hcnt' Hlock

/-- Derived high-level WP rule for `.lockCreate`, consuming `par_lock_count n` and allocating `is_par_lock N n R`. -/
theorem iwp_par_lockCreate {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (n : Nat) (R : IProp GF) (Φ : LockId → IProp GF) :
    ⊢ par_lock_count n -∗
      ▷ R -∗
      (par_lock_count (n + 1) -∗ is_par_lock N n R -∗ Φ (n : Int)) -∗
      iwp_itree (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (triggerConcLang .lockCreate).run Φ := by
  dsimp only [triggerConcLang, liftThreadStep, triggerConc, iwp_itree, ExceptT.run, ExceptT.mk,
    ITree.inl, iHandler.sum]
  iintro Hcnt HR Hcont
  imodintro
  iapply ((parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).mono .lockCreate Φ
    (fun r => iprop(|={⊤}=> Φ r)))
  · iintro %r Hr; imodintro; iexact Hr
  · iapply (parConc_handle_lockCreate env H_mem TermPost N tid n R Φ) $$ Hcnt HR Hcont

/-- Claim ownership of lock `lid` (`par_lock_owner` and `▷ R`) upon wake-up
from `.BlockedOnLock lid` with `par_lock_woken lid.toNat tid`. -/
theorem par_lock_claim_woken {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ParLockGS GF]
    (N : Namespace) (lid : LockId) (tid : ThreadId) (R : IProp GF) :
    ⊢ is_par_lock N lid.toNat R -∗
      par_lock_woken lid.toNat tid -∗
      ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
        (par_lock_interp physLocks ∗ par_lock_owner lid.toNat tid ∗ ▷ R) := by
  unfold is_par_lock
  iintro #Hlock Hwok %physLocks Hinterp
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_par_lock_inv lid.toNat R) $$ Hinv with (⟨%owner, Hlog_l⟩ | ⟨Hlog_u, HR⟩)
  · imod Hlog_l
    ihave %hcontra := par_lock_woken_logical_unlocked physLocks lid.toNat tid (.LockedBy owner) $$
      Hinterp Hwok Hlog_l
    cases hcontra.1
  · imod Hlog_u
    imod (par_lock_claim physLocks lid.toNat tid) $$ Hinterp Hwok Hlog_u with ⟨Hinterp', Hown, Hlog'⟩
    imod Hclose $$ [Hlog']
    · imodintro; unfold par_lock_inv; ileft; iexists tid; iexact Hlog'
    imodintro
    isplitl [Hinterp']; · iexact Hinterp'
    isplitl [Hown]; · iexact Hown
    iexact HR

/-- Direct `parConc_iHandler` rule for `.lockAcquire lockId`. -/
theorem parConc_handle_lockAcquire {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lockId : LockId) (R : IProp GF) (Φ : Bool → IProp GF) :
    ⊢ ⌜0 ≤ lockId⌝ -∗
      is_par_lock N lockId.toNat R -∗
      (∀ acq : Bool,
        (match acq with
         | true => par_lock_owner lockId.toNat tid ∗ ▷ R
         | false => emp) -∗ Φ acq) -∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.lockAcquire lockId) Φ := by
  dsimp only [parConc_iHandler, is_par_lock]
  iintro %h0 #Hlock Hcont
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_par_lock_inv lockId.toNat R) $$ Hinv with (⟨%owner, Hlog⟩ | ⟨Hlog, HR⟩)
  · imod Hlog
    imodintro
    isplit; · ipureintro; exact h0
    iexists (.LockedBy owner)
    isplitl [Hlog]; · iexact Hlog
    iintro Hlog'
    imod Hclose $$ [Hlog']
    · imodintro; unfold par_lock_inv; ileft; iexists owner; iexact Hlog'
    imodintro
    iapply Hcont $$ %false
    itrivial
  · imod Hlog
    imodintro
    isplit; · ipureintro; exact h0
    iexists .Unlocked
    isplitl [Hlog]; · iexact Hlog
    iintro %acq Hlog'
    cases acq with
    | true =>
      imod Hclose $$ [Hlog']
      · imodintro; unfold par_lock_inv; ileft; iexists tid; iexact Hlog'
      imodintro
      iintro Hown
      iapply Hcont $$ %true [Hown HR]
      isplitl [Hown]; · iexact Hown
      iexact HR
    | false =>
      imod Hclose $$ [Hlog' HR]
      · unfold par_lock_inv; iright; isplitl [Hlog']; · imodintro; iexact Hlog'
        iexact HR
      imodintro
      iintro _
      iapply Hcont $$ %false
      itrivial

/-- Derived high-level WP rule for `.lockAcquire lockId`. -/
theorem iwp_par_lockAcquire {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lockId : LockId) (R : IProp GF) (Φ : Bool → IProp GF) :
    ⊢ ⌜0 ≤ lockId⌝ -∗
      is_par_lock N lockId.toNat R -∗
      (∀ acq : Bool,
        (match acq with
         | true => par_lock_owner lockId.toNat tid ∗ ▷ R
         | false => emp) -∗ Φ acq) -∗
      iwp_itree (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (triggerConcLang (.lockAcquire lockId)).run Φ := by
  dsimp only [triggerConcLang, liftThreadStep, triggerConc, iwp_itree, ExceptT.run, ExceptT.mk,
    ITree.inl, iHandler.sum]
  iintro %h0 #Hlock Hcont
  imodintro
  iapply ((parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).mono (.lockAcquire lockId) Φ
    (fun r => iprop(|={⊤}=> Φ r)))
  · iintro %r Hr; imodintro; iexact Hr
  · iapply (parConc_handle_lockAcquire env H_mem TermPost N tid lockId R Φ) $$ %h0 Hlock Hcont

/-- Direct `parConc_iHandler` rule for `.lockRelease lockId`. -/
theorem parConc_handle_lockRelease {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lockId : LockId) (R : IProp GF) (Φ : Unit → IProp GF) :
    ⊢ ⌜0 ≤ lockId⌝ -∗
      is_par_lock N lockId.toNat R -∗
      par_lock_owner lockId.toNat tid -∗
      ▷ R -∗
      Φ () -∗
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).handle (.lockRelease lockId) Φ := by
  dsimp only [parConc_iHandler, is_par_lock]
  iintro %h0 #Hlock Hown HR Hϕ
  isplit; · ipureintro; exact h0
  isplitl [Hown]; · iexact Hown
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (coPset_sub_top N)) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_par_lock_inv lockId.toNat R) $$ Hinv with (⟨%owner, Hlog⟩ | ⟨Hlog, HR_old⟩)
  · imod Hlog
    imodintro
    iexists (.LockedBy owner)
    isplitl [Hlog]; · iexact Hlog
    iintro Hlog'
    imod Hclose $$ [Hlog' HR]
    · unfold par_lock_inv; iright; isplitl [Hlog']; · imodintro; iexact Hlog'
      iexact HR
    imodintro
    iexact Hϕ
  · imod Hlog
    imodintro
    iexists .Unlocked
    isplitl [Hlog]; · iexact Hlog
    iintro Hlog'
    imod Hclose $$ [Hlog' HR]
    · unfold par_lock_inv; iright; isplitl [Hlog']; · imodintro; iexact Hlog'
      iexact HR
    imodintro
    iexact Hϕ

/-- Derived high-level WP rule for `.lockRelease lockId`. -/
theorem iwp_par_lockRelease {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M) (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lockId : LockId) (R : IProp GF) (Φ : Unit → IProp GF) :
    ⊢ ⌜0 ≤ lockId⌝ -∗
      is_par_lock N lockId.toNat R -∗
      par_lock_owner lockId.toNat tid -∗
      ▷ R -∗
      Φ () -∗
      iwp_itree (((base_iHandler inst.Provenance).sum
          (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
        TermPost (triggerConcLang (.lockRelease lockId)).run Φ := by
  dsimp only [triggerConcLang, liftThreadStep, triggerConc, iwp_itree, ExceptT.run, ExceptT.mk,
    ITree.inl, iHandler.sum]
  iintro %h0 #Hlock Hown HR Hϕ
  imodintro
  iapply ((parConc_iHandler M (par_thread_steps env H_mem TermPost) tid).mono (.lockRelease lockId) Φ
    (fun r => iprop(|={⊤}=> Φ r)))
  · iintro %r Hr; imodintro; iexact Hr
  · iapply (parConc_handle_lockRelease env H_mem TermPost N tid lockId R Φ) $$ %h0 Hlock Hown HR Hϕ

end ParConcWPRules

end MiniRust.Iris
