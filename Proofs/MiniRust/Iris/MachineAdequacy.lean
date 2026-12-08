import Iris.Instances.Lib.Token
import Proofs.MiniRust.Iris.ITreeBase
import Proofs.MiniRust.Iris.MiniRustConc
import Proofs.MiniRust.Iris.BasicMemITree
import Proofs.MiniRust.Iris.LangStepITree
import Proofs.MiniRust.Iris.StepLemmas

/-!
# End-to-End Multi-Threaded `IrisITree` Machine Adequacy (`MiniRust.Iris.MachineAdequacy`)

Connects `MiniRust.Iris.LangStepITree` (`machineE`, `machineH`, `threadITree`, `threadWP`),
`MiniRust.Iris.MiniRustConc` (`miniRustConcEH`, `miniRustConcEH_adequate`),
`MiniRust.Iris.BasicMemITree` (`raceMemCastEH`, `raceMemCastEH_adequate`), and
`MiniRust.Iris.ITreeBase` (`baseTermEH`, `safeStepsIO_of_safeStepsION_inv`) to prove closed,
coinductive whole-program I/O safety (`Specr.SafeStepsIO`) for `Machine.new` + `Machine.step`:

1. **`BottomOfStackOnlyAtZero` & `stepLang_pendingFinishOk`**: proves every `.finishBottomFrame`
   event in `Thread.stepLang` occurs solely at the bottom stack frame and transitions immediately
   to `.Terminated`, while every normal return stays non-`.Terminated`.
2. **Operational `machineEH` & `EHandlerAdequate`**: combines `miniRustConcEH`, `stepEH`,
   `baseTermEH`, and `raceMemCastEH` with synthesized `EHandlerAdequate`.
3. **`[Memory M]`-Generic Pure Simulation (`exec_of_not_safeStepsION_machine`)**: contrapositive
   step-by-step simulation turning `¬ SafeStepsION n ...` into an adversarial `ITree.Exec.exec`
   trace under `machineEH`.
4. **Initialization Bridge (`initMemE` / `initMachineEH`)**: threads `Machine.new` into
   `threadITree` inside a single `IrisITree.wpi_adequate_pure` call.
5. **Unified Ghost Functor Bundle (`MiniRustParGF`, `extendMiniRustParGF`)**.
6. **Closed Top-Level Adequacy (`minirust_iris_machine_adequacy_io_lc`)**: lifts bounded
   `∀ n, SafeStepsION n` via König's lemma to coinductive `Specr.SafeStepsIO`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.Iris.Algebra _root_.Auth _root_.Iris.ORA _root_.Iris.COFE
open _root_.IrisITree
open _root_.ITree (Effect Subeffect)
open _root_.ITree.Effects
open Specr MiniRust

/-! ## 1. `BottomOfStackOnlyAtZero`, `PendingFinishOk`, & `stepLang_pendingFinishOk` -/

section PendingFinishInvariant

/-- Every frame above stack index `0` has `stack_pop_action ≠ .BottomOfStack`. -/
def BottomOfStackOnlyAtZero {M : Type} [Memory M] (th : Thread M) : Prop :=
  ∀ (i : Nat) (hi : i < th.stack.length), 0 < i → (th.stack[i]'hi).stack_pop_action ≠ .BottomOfStack

theorem bottomOfStackOnlyAtZero_nil {M : Type} [Memory M]
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance (M := M)))) :
    BottomOfStackOnlyAtZero ({ stack := [], state := st, unwind_payloads := up } : Thread M) := by
  intro i hi; simp at hi

theorem bottomOfStackOnlyAtZero_singleton {M : Type} [Memory M]
    (fr : StackFrame M) (st : ThreadState)
    (up : SpecList (ThinPointer (Memory.Provenance (M := M)))) :
    BottomOfStackOnlyAtZero ({ stack := [fr], state := st, unwind_payloads := up } : Thread M) := by
  intro i hi hpos; simp at hi; omega

theorem bottomOfStackOnlyAtZero_with_state {M : Type} [Memory M]
    {th : Thread M} (h : BottomOfStackOnlyAtZero th) (st : ThreadState) :
    BottomOfStackOnlyAtZero { th with state := st } := h

theorem bottomOfStackOnlyAtZero_push {M : Type} [Memory M]
    {th : Thread M} (h : BottomOfStackOnlyAtZero th)
    (fr : StackFrame M) (hfr : fr.stack_pop_action ≠ .BottomOfStack) :
    BottomOfStackOnlyAtZero { th with stack := SpecList.push th.stack fr } := by
  intro i hi hpos
  dsimp only [SpecList.push] at hi ⊢
  by_cases hlt : i < th.stack.length
  · rw [List.getElem_append_left hlt]
    exact h i hlt hpos
  · have heq : i = th.stack.length := by simp at hi; omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hfr

private theorem pop_spec {α : Type} :
    ∀ (l : List α) (x : α) (rest : List α), SpecList.pop l = (some x, rest) → l = rest ++ [x]
  | [], _, _, h => by simp [SpecList.pop] at h
  | [a], x, rest, h => by
    simp only [SpecList.pop, List.getLast?_singleton, List.dropLast_singleton, Prod.mk.injEq,
      Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | a :: b :: tl, x, rest, h => by
    have hlast : (a :: b :: tl).getLast? = (b :: tl).getLast? := by simp
    have hdrop : (a :: b :: tl).dropLast = a :: (b :: tl).dropLast := rfl
    unfold SpecList.pop at h
    rw [hlast, hdrop] at h
    cases hsub : (b :: tl).getLast? with
    | none => rw [hsub] at h; cases h
    | some y =>
      rw [hsub] at h
      injection h with h1 h2
      injection h1 with hxy
      subst hxy h2
      have ih := pop_spec (b :: tl) y (b :: tl).dropLast (by unfold SpecList.pop; rw [hsub])
      exact congrArg (a :: ·) ih

theorem bottomOfStackOnlyAtZero_pop {M : Type} [Memory M]
    {th : Thread M} (h : BottomOfStackOnlyAtZero th)
    {fr : StackFrame M} {rest : SpecList (StackFrame M)}
    (hpop : SpecList.pop th.stack = (some fr, rest)) :
    BottomOfStackOnlyAtZero { th with stack := rest } ∧
      (fr.stack_pop_action = .BottomOfStack → rest = []) := by
  have heq := pop_spec th.stack fr rest hpop
  constructor
  · intro i hi hpos
    dsimp only at hi ⊢
    have hi' : i < th.stack.length := by rw [heq]; simp; omega
    have hget : th.stack[i]'hi' = rest[i]'hi := by
      have h1 : (rest ++ [fr])[i]'(by simp; omega) = rest[i]'hi := List.getElem_append_left hi
      simpa [heq] using h1
    rw [← hget]
    exact h i hi' hpos
  · intro hbot
    cases hlen : rest.length with
    | zero => exact List.eq_nil_of_length_eq_zero hlen
    | succ n =>
      have hpos : 0 < rest.length := by omega
      have hi' : rest.length < th.stack.length := by rw [heq]; simp
      have hget : th.stack[rest.length]'hi' = fr := by
        have h1 : (rest ++ [fr])[rest.length]'(by simp) = fr := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        simp [heq]
      exact absurd (hget ▸ hbot) (h rest.length hi' hpos)

theorem bottomOfStackOnlyAtZero_set {M : Type} [Memory M]
    {th : Thread M} (h : BottomOfStackOnlyAtZero th)
    (idx : Nat) (hidx : idx < th.stack.length) (fr' : StackFrame M)
    (hpop : fr'.stack_pop_action = (th.stack[idx]'hidx).stack_pop_action) :
    BottomOfStackOnlyAtZero { th with stack := th.stack.set idx fr' } := by
  intro i hi hpos
  have hi' : i < th.stack.length := by simpa using hi
  by_cases heq : idx = i
  · subst heq
    simp only [List.getElem_set_self, hpop]
    exact h idx hi' hpos
  · rw [List.getElem_set_ne heq]
    exact h i hi' hpos

/-- No `.finishBottomFrame` occurs anywhere in a `LangStepSig M` tree, and every `.ok a` leaf
satisfies `P a`. -/
def LangNoFinish {M α : Type} [Memory M] (P : α → Prop) :
    Specr.ITree (LangStepSig M) (Except TerminationInfo α) → Prop
  | .ret (.ok a) => P a
  | .ret (.error _) => True
  | .vis (.inl (.inr .finishBottomFrame)) _ => False
  | .vis _ k => ∀ r, LangNoFinish P (k r)

/-- Well-formedness of a `LangStepSig M` thread step: `.ok th` leaves are non-terminated and
preserve `BottomOfStackOnlyAtZero`, while `.finishBottomFrame` immediately returns a terminated
thread with `BottomOfStackOnlyAtZero`. -/
def LangFinishOk {M : Type} [Memory M] :
    Specr.ITree (LangStepSig M) (Except TerminationInfo (Thread M)) → Prop
  | .ret (.ok th) => BottomOfStackOnlyAtZero th ∧ th.state ≠ .Terminated
  | .ret (.error _) => True
  | .vis (.inl (.inr .finishBottomFrame)) k =>
    ∃ th_term, k () = .ret (.ok th_term) ∧
      th_term.state = .Terminated ∧ BottomOfStackOnlyAtZero th_term
  | .vis _ k => ∀ r, LangFinishOk (k r)

/-- Split-step counterpart of `LangFinishOk` for `PendingStep M` (`RaceLangSig M`). -/
def PendingFinishOk {M : Type} [Memory M] :
    PendingStep M → Prop
  | .ret (.ok th) => BottomOfStackOnlyAtZero th ∧ th.state ≠ .Terminated
  | .ret (.error _) => True
  | .vis (.inl (.inr (.base .finishBottomFrame))) k =>
    ∃ th_term, k () = .ret (.ok th_term) ∧
      th_term.state = .Terminated ∧ BottomOfStackOnlyAtZero th_term
  | .vis _ k => ∀ r, PendingFinishOk (k r)

theorem expandNonAtomic_pendingFinishOk {M : Type} [inst : Memory M]
    (t : Specr.ITree (LangStepSig M) (Except TerminationInfo (Thread M)))
    (h : LangFinishOk t) :
    PendingFinishOk (expandNonAtomic t) := by
  induction t with
  | ret res =>
    cases res with
    | ok th => exact h
    | error _ => trivial
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | castq⟩)
    · intro r; exact ih r (h r)
    · cases cq with
      | finishBottomFrame =>
        rcases h with ⟨th_term, hk, hterm, hbos⟩
        exact ⟨th_term, by dsimp only; rw [hk]; rfl, hterm, hbos⟩
      | spawn _ | join _ | lockCreate | lockAcquire _ | lockRelease _ =>
        intro r; exact ih r (h r)
    · cases mq with
      | store ptr bytes align atom =>
        cases atom with
        | Atomic => intro r; exact ih r (h r)
        | None =>
          intro tokOpt
          cases tokOpt with
          | none => exact ih () (h ())
          | some _ => intro () (); exact ih () (h ())
      | storeUnwrap ptr bytes align atom =>
        cases atom with
        | Atomic => intro r; exact ih r (h r)
        | None =>
          intro tokOpt
          cases tokOpt with
          | none => exact ih () (h ())
          | some _ => intro () (); exact ih () (h ())
      | load ptr len align atom =>
        cases atom with
        | Atomic => intro r; exact ih r (h r)
        | None =>
          intro ⟨bs, tokOpt⟩
          cases tokOpt with
          | none => exact ih bs (h bs)
          | some _ => intro () (); exact ih bs (h bs)
      | allocate _ _ _ | deallocate _ _ _ _ | atomicRmw _ _ _ _
      | isDereferenceable _ _ | dereferenceable _ _ | retagPtr _ _ _ _ _ _
      | endCall _ | leakCheck =>
        intro r; exact ih r (h r)
    · intro r; exact ih r (h r)

private theorem langNoFinish_mono {M α : Type} [Memory M] {P Q : α → Prop}
    (himp : ∀ a, P a → Q a)
    {t : Specr.ITree (LangStepSig M) (Except TerminationInfo α)}
    (ht : LangNoFinish P t) : LangNoFinish Q t := by
  induction t with
  | ret res => cases res with | ok a => exact himp a ht | error _ => trivial
  | vis q k ih =>
    rcases q with (⟨_ | cq⟩ | _)
    · intro r; exact ih r (ht r)
    · cases cq with
      | finishBottomFrame => exact False.elim ht
      | _ => intro r; exact ih r (ht r)
    · intro r; exact ih r (ht r)

private theorem langNoFinish_to_langFinishOk {M : Type} [Memory M]
    {t : Specr.ITree (LangStepSig M) (Except TerminationInfo (Thread M))}
    (ht : LangNoFinish (fun th => BottomOfStackOnlyAtZero th ∧ th.state ≠ .Terminated) t) :
    LangFinishOk t := by
  induction t with
  | ret res => cases res with | ok th => exact ht | error _ => trivial
  | vis q k ih =>
    rcases q with (⟨_ | cq⟩ | _)
    · intro r; exact ih r (ht r)
    · cases cq with
      | finishBottomFrame => exact False.elim ht
      | _ => intro r; exact ih r (ht r)
    · intro r; exact ih r (ht r)

private theorem langNoFinish_bind {M α β : Type} [Memory M] {Q : α → Prop} {P : β → Prop}
    (m : LangStepM M α) (f : α → LangStepM M β)
    (hm : LangNoFinish Q m.run) (hf : ∀ a, Q a → LangNoFinish P (f a).run) :
    LangNoFinish P (m >>= f).run := by
  have aux : ∀ t : Specr.ITree (LangStepSig M) (Except TerminationInfo α),
      LangNoFinish Q t → LangNoFinish P (Specr.ITree.bind t (ExceptT.bindCont f)) := by
    intro t ht
    induction t with
    | ret res =>
      cases res with
      | ok a => exact hf a ht
      | error _ => trivial
    | vis q k ih =>
      rcases q with (⟨_ | cq⟩ | _)
      · intro r; exact ih r (ht r)
      · cases cq with
        | finishBottomFrame => exact False.elim ht
        | _ => intro r; exact ih r (ht r)
      · intro r; exact ih r (ht r)
  exact aux m.run hm

private theorem langFinishOk_bind_noFinish {M α : Type} [Memory M] {Q : α → Prop}
    (m : LangStepM M α) (f : α → LangStepM M (Thread M))
    (hm : LangNoFinish Q m.run) (hf : ∀ a, Q a → LangFinishOk (f a).run) :
    LangFinishOk (m >>= f).run := by
  have aux : ∀ t : Specr.ITree (LangStepSig M) (Except TerminationInfo α),
      LangNoFinish Q t → LangFinishOk (Specr.ITree.bind t (ExceptT.bindCont f)) := by
    intro t ht
    induction t with
    | ret res =>
      cases res with
      | ok a => exact hf a ht
      | error _ => trivial
    | vis q k ih =>
      rcases q with (⟨_ | cq⟩ | _)
      · intro r; exact ih r (ht r)
      · cases cq with
        | finishBottomFrame => exact False.elim ht
        | _ => intro r; exact ih r (ht r)
      · intro r; exact ih r (ht r)
  exact aux m.run hm

private theorem langNoFinish_pure {M α : Type} [Memory M] {P : α → Prop} {a : α} (h : P a) :
    LangNoFinish P (Pure.pure a : LangStepM M α).run := h

private theorem langNoFinish_throwUb {M α : Type} [Memory M] {P : α → Prop} (msg : String) :
    LangNoFinish P (MiniRust.throwUb msg : LangStepM M α).run := trivial

private theorem langNoFinish_throwUb_bind {M α β : Type} [Memory M] {P : β → Prop}
    (msg : String) (f : α → LangStepM M β) :
    LangNoFinish P ((MiniRust.throwUb msg : LangStepM M α) >>= f).run :=
  langNoFinish_bind _ _ (langNoFinish_throwUb (P := fun _ => False) msg) fun _ h => False.elim h

private theorem langNoFinish_throw {M α : Type} [Memory M] {P : α → Prop} (info : TerminationInfo) :
    LangNoFinish P (MonadExceptOf.throw info : LangStepM M α).run := trivial

private theorem langNoFinish_ensureElseUb {M : Type} [Memory M] (c : Bool) (msg : String) :
    LangNoFinish (fun _ => True) (ensureElseUb (m := LangStepM M) c msg).run := by
  unfold ensureElseUb; split <;> trivial

private theorem langNoFinish_liftM_panic {M α : Type} [Memory M] (p : PanicM α) :
    LangNoFinish (fun _ => True) (liftM p : LangStepM M α).run := by
  cases p with
  | ret _ => trivial
  | vis q _ => cases q with | panic _ => intro r; exact Empty.elim r

private theorem langNoFinish_liftM_panic_pred {M α : Type} [Memory M] {P : α → Prop}
    (p : PanicM α) (hp : ∀ a, p = .ret a → P a) :
    LangNoFinish P (liftM p : LangStepM M α).run := by
  cases p with
  | ret a => exact hp a rfl
  | vis q _ => cases q with | panic _ => intro r; exact Empty.elim r

private theorem langNoFinish_liftM_resultPanic {M α : Type} [Memory M] (r : ResultPanicM α) :
    LangNoFinish (fun _ => True) (liftM r : LangStepM M α).run := by
  cases h : r.run with
  | ret res =>
    change LangNoFinish _ (Specr.ITree.liftPanic r.run)
    rw [h]; cases res <;> trivial
  | vis q _ =>
    change LangNoFinish _ (Specr.ITree.liftPanic r.run)
    rw [h]; cases q with | panic _ => intro x; exact Empty.elim x

private theorem langNoFinish_liftSpecLang {M α : Type} [inst : Memory M]
    (m : NdResultM inst.Provenance α) :
    LangNoFinish (fun _ => True) (liftSpecLang (M := M) m).run := by
  have aux : ∀ t : SpecTree inst.Provenance (Except TerminationInfo α),
      LangNoFinish (M := M) (fun _ => True) (Specr.ITree.inl (Specr.ITree.inl t)) := by
    intro t
    induction t with
    | ret res => cases res <;> trivial
    | vis _ _ ih => intro r; exact ih r
  exact aux m.run

private theorem langNoFinish_triggerMem {M : Type} [inst : Memory M]
    (q : MemReq inst.Provenance inst.FrameExtra) :
    LangNoFinish (fun _ => True) (triggerMem (M := M) q).run :=
  fun _ => trivial

private theorem langNoFinish_triggerCast {M : Type} [inst : Memory M]
    (q : CastReq inst.Provenance) :
    LangNoFinish (fun _ => True) (triggerCast (M := M) q).run :=
  fun _ => trivial

private theorem langNoFinish_list_forIn {M α β : Type} [Memory M] {P : β → Prop}
    (l : List α) (init : β) (hinit : P init)
    (body : α → β → LangStepM M (ForInStep β))
    (hbody : ∀ a b, P b → LangNoFinish (fun s => match s with | .done b' | .yield b' => P b') (body a b).run) :
    LangNoFinish P (ForIn.forIn l init body).run := by
  have aux : ∀ (l0 : List α) (b : (a : α) → a ∈ l0 → β → LangStepM M (ForInStep β))
      (_hb : ∀ a (ha : a ∈ l0) s, P s →
        LangNoFinish (fun r => match r with | .done s' | .yield s' => P s') (b a ha s).run)
      (xs : List α) (st : β) (_hst : P st) (hl : ∃ bs, bs ++ xs = l0),
      LangNoFinish P (List.forIn'.loop l0 b xs st hl).run := by
    intro l0 b hb xs
    induction xs with
    | nil => intro st hst _; exact hst
    | cons a rest ih =>
      intro st hst hl
      dsimp only [List.forIn'.loop]
      refine langNoFinish_bind _ _ (hb a _ st hst) fun step hstep => ?_
      cases step with
      | done st' => exact hstep
      | yield st' => exact ih st' hstep _
  exact aux l (fun a _ s => body a s) (fun a _ s hs => hbody a s hs) l init hinit ⟨[], rfl⟩

private theorem langNoFinish_specList_mapStateM {M S A B : Type} [Memory M] {P : S → Prop}
    (xs : SpecList A) (s : S) (hs : P s)
    (f : A → S → LangStepM M (B × S))
    (hf : ∀ a s0, P s0 → LangNoFinish (fun p => P p.2) (f a s0).run) :
    LangNoFinish (fun p => P p.2) (SpecList.mapStateM xs s f).run := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a rest ih =>
    unfold SpecList.mapStateM
    refine langNoFinish_bind _ _ (hf a s hs) fun (b, s1) hs1 => ?_
    refine langNoFinish_bind _ _ (ih s1 hs1) fun (bs, s2) hs2 => ?_
    exact hs2

private theorem langNoFinish_mutateCurFrame {M O : Type} [Memory M] {th : Thread M}
    (hbo : BottomOfStackOnlyAtZero th)
    (f : StackFrame M → LangStepM M (O × StackFrame M))
    (hf : ∀ fr, LangNoFinish (fun p => p.2.stack_pop_action = fr.stack_pop_action) (f fr).run) :
    LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = th.state)
      (th.mutateCurFrame f).run := by
  unfold Thread.mutateCurFrame
  by_cases hempty : th.stack.isEmpty
  · simp only [hempty, ↓reduceIte]
    exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    unfold SpecList.mutateAtM
    have hpos : 0 < th.stack.length := by
      cases hst : th.stack with
      | nil => simp [hst] at hempty
      | cons _ _ => simp
    have hidx_ge : SpecList.len th.stack - 1 ≥ 0 := by
      simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
    have hidx_nat : (SpecList.len th.stack - 1).toNat = th.stack.length - 1 := by
      simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
    have hlt : th.stack.length - 1 < th.stack.length := by omega
    have hidx_eq : SpecList.indexAtM th.stack (SpecList.len th.stack - 1) =
        .ret (th.stack[th.stack.length - 1]'hlt) := by
      unfold SpecList.indexAtM assertM
      simp only [hidx_ge, _root_.decide_true, hidx_nat, List.getElem?_eq_getElem hlt]
      rfl
    have hlift : (liftM (SpecList.indexAtM th.stack (SpecList.len th.stack - 1)) :
        LangStepM M (StackFrame M)) = pure (th.stack[th.stack.length - 1]'hlt) := by
      change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok (SpecList.indexAtM th.stack _))) = _
      rw [hidx_eq]; rfl
    rw [hlift, pure_bind]
    refine langNoFinish_bind (Q := fun (p : O × SpecList (StackFrame M)) =>
        ∃ fr', p.2 = th.stack.set (SpecList.len th.stack - 1).toNat fr' ∧
          fr'.stack_pop_action = (th.stack[th.stack.length - 1]'hlt).stack_pop_action) _ _
      (langNoFinish_bind _ _ (hf (th.stack[th.stack.length - 1]'hlt))
        fun (_, fr') hfr' => langNoFinish_pure ⟨fr', rfl, hfr'⟩)
      fun (_, st') ⟨fr', hst', hfr'⟩ => ?_
    rw [hst']
    refine langNoFinish_pure ⟨?_, rfl⟩
    rw [hidx_nat]
    exact bottomOfStackOnlyAtZero_set hbo (th.stack.length - 1) hlt fr' hfr'

private theorem mutateCurFrame_panic_preserves {M O : Type} [Memory M]
    {th : Thread M} (hbo : BottomOfStackOnlyAtZero th)
    (f : StackFrame M → O × StackFrame M)
    (hf : ∀ fr, (f fr).2.stack_pop_action = fr.stack_pop_action)
    {res : O × Thread M}
    (h : th.mutateCurFrame (m := PanicM) (fun fr => pure (f fr)) = .ret res) :
    BottomOfStackOnlyAtZero res.2 ∧ res.2.state = th.state := by
  unfold Thread.mutateCurFrame at h
  by_cases hempty : th.stack.isEmpty
  · simp only [hempty, ↓reduceIte] at h; cases h
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
    unfold SpecList.mutateAtM at h
    have hpos : 0 < th.stack.length := by
      cases hst : th.stack with
      | nil => simp [hst] at hempty
      | cons _ _ => simp
    have hidx_ge : SpecList.len th.stack - 1 ≥ 0 := by
      simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
    have hidx_nat : (SpecList.len th.stack - 1).toNat = th.stack.length - 1 := by
      simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
    have hlt : th.stack.length - 1 < th.stack.length := by omega
    have hidx_eq : SpecList.indexAtM th.stack (SpecList.len th.stack - 1) =
        .ret (th.stack[th.stack.length - 1]'hlt) := by
      unfold SpecList.indexAtM assertM
      simp only [hidx_ge, _root_.decide_true, hidx_nat, List.getElem?_eq_getElem hlt]
      rfl
    have hlift : (liftM (SpecList.indexAtM th.stack (SpecList.len th.stack - 1)) :
        PanicM (StackFrame M)) = pure (th.stack[th.stack.length - 1]'hlt) := by
      change SpecList.indexAtM th.stack _ = _; rw [hidx_eq]; rfl
    rw [hlift] at h
    simp only [Pure.pure, Specr.ITree.pure, Bind.bind, Specr.ITree.bind] at h
    injection h with hp
    let fr' := (f (th.stack[th.stack.length - 1]'hlt)).2
    have hs2 : res.2 = { th with stack := th.stack.set (SpecList.len th.stack - 1).toNat fr' } :=
      (congrArg Prod.snd hp).symm
    rw [hs2, hidx_nat]
    exact ⟨bottomOfStackOnlyAtZero_set hbo (th.stack.length - 1) hlt fr' (hf _), rfl⟩

private theorem jumpToBlock_preserves {M : Type} [Memory M]
    {th th' : Thread M} (hbo : BottomOfStackOnlyAtZero th) (b : BbName)
    (h : th.jumpToBlock b = .ret th') :
    BottomOfStackOnlyAtZero th' ∧ th'.state = th.state := by
  unfold Thread.jumpToBlock at h
  cases hmut : th.mutateCurFrame (m := PanicM)
      (fun frame => pure ((), frame.jumpToBlock b)) with
  | ret p =>
    rw [hmut] at h
    simp only [Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure] at h
    injection h with hp
    subst hp
    exact mutateCurFrame_panic_preserves hbo
      (fun frame => ((), frame.jumpToBlock b)) (fun _ => rfl) hmut
  | vis q _ =>
    rw [hmut] at h; cases h

private theorem langNoFinish_storageDeadLang {M : Type} [Memory M]
    (frame : StackFrame M) (loc : LocalName) :
    LangNoFinish (fun fr' => fr'.stack_pop_action = frame.stack_pop_action)
      (frame.storageDeadLang loc).run := by
  unfold StackFrame.storageDeadLang
  refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ => ?_
  dsimp only
  cases (frame.locals.remove loc).1 with
  | some ptr =>
    exact langNoFinish_bind _ _ (langNoFinish_triggerMem _) fun _ _ => langNoFinish_pure rfl
  | none =>
    exact langNoFinish_pure rfl

private theorem langNoFinish_storageLiveLang {M : Type} [Memory M]
    (frame : StackFrame M) (loc : LocalName) :
    LangNoFinish (fun fr' => fr'.stack_pop_action = frame.stack_pop_action)
      (frame.storageLiveLang loc).run := by
  unfold StackFrame.storageLiveLang
  refine langNoFinish_bind _ _ (langNoFinish_storageDeadLang frame loc) fun fr1 hfr1 =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_triggerMem _) fun _ _ => ?_
  exact hfr1

private theorem langNoFinish_teardownLocalsLang {M : Type} [Memory M]
    (frame : StackFrame M) :
    LangNoFinish (fun _ => True) frame.teardownLocalsLang.run := by
  unfold StackFrame.teardownLocalsLang
  refine langNoFinish_bind _ _ (langNoFinish_list_forIn (P := fun _ => True) _ _ trivial _ fun _ _ _ =>
    langNoFinish_bind _ _ (langNoFinish_storageDeadLang _ _) fun _ _ => langNoFinish_pure trivial) fun _ _ =>
    langNoFinish_triggerMem _

private theorem langNoFinish_decodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → Size → LangStepM M (SpecList (AbstractByte inst.Provenance)))
    (hacc : ∀ o sz, LangNoFinish (fun _ => True) (accessor o sz).run)
    (d : Discriminator) :
    LangNoFinish (fun _ => True) (decodeDiscriminant T accessor d).run := by
  cases d with
  | Known _ => rw [decodeDiscriminant.eq_def]; trivial
  | Invalid => rw [decodeDiscriminant.eq_def]; trivial
  | Branch offset value_type fallback children =>
    cases children with
    | mk entries =>
      rw [decodeDiscriminant.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (hacc offset value_type.size) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun valOpt _ => ?_
      cases valOpt with
      | none => trivial
      | some v =>
        dsimp only
        cases hfind : entries.find? (fun ((s, e), _) => s ≤ v && v < e) with
        | none => exact langNoFinish_decodeDiscriminant T accessor hacc fallback
        | some entry =>
          rcases entry with ⟨⟨s, e⟩, child⟩
          have _hlt : sizeOf child < sizeOf entries := by
            have hmem := List.mem_of_find?_eq_some hfind
            have h1 := List.sizeOf_lt_of_mem hmem
            simp only [Prod.mk.sizeOf_spec] at h1; omega
          exact langNoFinish_decodeDiscriminant T accessor hacc child
termination_by sizeOf d
decreasing_by
  all_goals
    simp_wf; omega

private theorem langNoFinish_encodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → SpecList (AbstractByte inst.Provenance) → LangStepM M Unit)
    (hacc : ∀ o bs, LangNoFinish (fun _ => True) (accessor o bs).run)
    (tagger : SpecMap Offset (IntType × Int)) :
    LangNoFinish (fun _ => True) (encodeDiscriminant T accessor tagger).run := by
  unfold encodeDiscriminant
  refine langNoFinish_bind _ _ (langNoFinish_list_forIn (P := fun _ => True) _ _ trivial _ fun entry _ _ => by
    rcases entry with ⟨o, vt, v⟩
    exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun bytes _ =>
      langNoFinish_bind _ _ (hacc o bytes) fun _ _ => langNoFinish_pure trivial) fun _ _ => trivial

local macro "prove_nf" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply langNoFinish_pure (P := fun _ => True)
    | apply langNoFinish_bind (Q := fun _ => True)
    | apply langNoFinish_liftM_panic
    | apply langNoFinish_liftM_resultPanic
    | apply langNoFinish_liftSpecLang
    | apply langNoFinish_throwUb
    | apply langNoFinish_throw
    | apply langNoFinish_ensureElseUb
    | apply langNoFinish_triggerMem
    | apply langNoFinish_triggerCast
    | apply langNoFinish_list_forIn (P := fun _ => True)
    | split
    | intro _))

private theorem langNoFinish_signedDereferenceableLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Int) :
    LangNoFinish (fun _ => True) (signedDereferenceableLang (M := M) ptr len).run := by
  unfold signedDereferenceableLang; prove_nf

private theorem langNoFinish_deinitLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    LangNoFinish (fun _ => True) (deinitLang (M := M) ptr len align).run := by
  unfold deinitLang; prove_nf

private theorem langNoFinish_checkPtrDerefLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    LangNoFinish (fun _ => True) (env.checkPtrDerefLang ptr ptr_ty).run := by
  unfold GlobalEnv.checkPtrDerefLang; cases ptr_ty <;> prove_nf

mutual
  private theorem langNoFinish_checkValueDerefLang {M : Type} [inst : Memory M]
      (env : GlobalEnv M) (val : Value inst.Provenance) (ty : Ty) :
      LangNoFinish (fun _ => True) (env.checkValueDerefLang val ty).run := by
    cases ty with
    | PatternedPrim innerTy _ =>
      cases val <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;>
        exact langNoFinish_checkValueDerefLang env _ innerTy
    | Ptr ptr_ty =>
      cases val <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langNoFinish_checkPtrDerefLang env _ _ | exact langNoFinish_liftM_panic _
    | Tuple sized_fields _ unsized_opt =>
      cases val <;> cases unsized_opt <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langNoFinish_checkTupleFieldsDerefLang env _ _ | exact langNoFinish_liftM_panic _
    | Array elem _ =>
      cases val <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langNoFinish_checkArrayValsDerefLang env _ _ | exact langNoFinish_liftM_panic _
    | Enum variants _ _ _ _ =>
      cases val with
      | Variant d data =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; dsimp only
        cases hvar : variants.get d with
        | none => exact langNoFinish_throwUb _
        | some v =>
          cases v with
          | mk vty _ =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact langNoFinish_checkValueDerefLang env data vty
      | Ptr _ | Tuple _ | Int _ | Bool | Union _ =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; exact langNoFinish_liftM_panic _
    | Int _ | Bool | Union _ =>
      cases val <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact langNoFinish_liftM_panic _
    | Slice _ | TraitObject _ =>
      cases val <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> exact langNoFinish_liftM_panic _
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      apply Prod.Lex.left; simp_wf; omega

  private theorem langNoFinish_checkTupleFieldsDerefLang {M : Type} [inst : Memory M]
      (env : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)),
        LangNoFinish (fun _ => True) (env.checkTupleFieldsDerefLang vals fields).run
    | [], _ => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | _ :: _, [] => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | v :: vs, (_, fty) :: rest => by
      rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_checkValueDerefLang env v fty) fun _ _ =>
        langNoFinish_checkTupleFieldsDerefLang env vs rest
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals apply Prod.Lex.left; simp_wf; omega

  private theorem langNoFinish_checkArrayValsDerefLang {M : Type} [inst : Memory M]
      (env : GlobalEnv M) (elem : Ty) (vals : List (Value inst.Provenance)) :
      LangNoFinish (fun _ => True) (env.checkArrayValsDerefLang elem vals).run := by
    cases vals <;> rw [GlobalEnv.checkArrayValsDerefLang.eq_def] <;> prove_nf
    · exact langNoFinish_checkValueDerefLang env _ elem
    · exact langNoFinish_checkArrayValsDerefLang env elem _
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals apply Prod.Lex.right; simp_wf; omega
end

private theorem langNoFinish_typedStoreLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangNoFinish (fun _ => True) (env.typedStoreLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreLang; prove_nf

private theorem langNoFinish_typedStoreUnwrapLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangNoFinish (fun _ => True) (env.typedStoreUnwrapLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreUnwrapLang; prove_nf

private theorem langNoFinish_typedLoadLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangNoFinish (fun _ => True) (env.typedLoadLang ptr ty align atomicity).run := by
  unfold GlobalEnv.typedLoadLang; prove_nf
  exact langNoFinish_checkValueDerefLang env _ _

private theorem langNoFinish_transmuteLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (val : Value inst.Provenance) (t1 t2 : Ty) :
    LangNoFinish (fun _ => True) (env.transmuteLang val t1 t2).run := by
  unfold GlobalEnv.transmuteLang; prove_nf
  exact langNoFinish_checkValueDerefLang env _ _

private theorem langNoFinish_ptrOffsetInboundsLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (off : Int) :
    LangNoFinish (fun _ => True) (env.ptrOffsetInboundsLang ptr off).run := by
  unfold GlobalEnv.ptrOffsetInboundsLang
  exact langNoFinish_bind _ _ (langNoFinish_signedDereferenceableLang ptr off) fun _ _ => by prove_nf

private theorem langNoFinish_evalCastOpLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (op : CastOp) (x : Value inst.Provenance × Ty) :
    LangNoFinish (fun _ => True) (env.evalCastOpLang op x).run := by
  unfold GlobalEnv.evalCastOpLang
  cases op <;> dsimp only <;>
    repeat' (first
      | exact trivial | apply langNoFinish_pure | apply langNoFinish_bind
      | apply langNoFinish_liftM_panic | apply langNoFinish_liftM_resultPanic
      | apply langNoFinish_liftSpecLang | apply langNoFinish_throwUb
      | apply langNoFinish_throw | apply langNoFinish_ensureElseUb
      | apply langNoFinish_triggerMem | apply langNoFinish_triggerCast
      | apply langNoFinish_transmuteLang | apply langNoFinish_checkValueDerefLang
      | split | intro _)

private theorem langNoFinish_evalUnOpLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (op : UnOp) (x : Value inst.Provenance × Ty) :
    LangNoFinish (fun _ => True) (env.evalUnOpLang op x).run := by
  unfold GlobalEnv.evalUnOpLang
  cases op with
  | Cast cop => exact langNoFinish_evalCastOpLang env cop x
  | _ => dsimp only; prove_nf

private theorem langNoFinish_evalBinOpLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (op : BinOp) (x y : Value inst.Provenance × Ty) :
    LangNoFinish (fun _ => True) (env.evalBinOpLang op x y).run := by
  unfold GlobalEnv.evalBinOpLang
  cases op <;> dsimp only <;>
    repeat' (first
      | exact trivial | apply langNoFinish_pure (P := fun _ => True)
      | apply langNoFinish_bind (Q := fun _ => True)
      | apply langNoFinish_liftM_panic | apply langNoFinish_liftM_resultPanic
      | apply langNoFinish_liftSpecLang | apply langNoFinish_throwUb
      | apply langNoFinish_throw | apply langNoFinish_ensureElseUb
      | apply langNoFinish_triggerMem | apply langNoFinish_triggerCast
      | apply langNoFinish_ptrOffsetInboundsLang | apply langNoFinish_checkPtrDerefLang
      | apply langNoFinish_signedDereferenceableLang
      | split | intro _)

private theorem langNoFinish_placeLoadLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    LangNoFinish (fun _ => True) (env.placeLoadLang place ty).run := by
  unfold GlobalEnv.placeLoadLang
  split; · exact langNoFinish_throwUb _
  exact langNoFinish_typedLoadLang env _ ty _ _

private theorem langNoFinish_placeStoreLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    LangNoFinish (fun _ => True) (env.placeStoreLang place val ty).run := by
  unfold GlobalEnv.placeStoreLang
  split; · exact langNoFinish_throwUb _
  exact langNoFinish_typedStoreLang env _ val ty _ _

private theorem langNoFinish_prepareForInplacePassingLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    LangNoFinish (fun _ => True) (env.prepareForInplacePassingLang place ty).run := by
  unfold GlobalEnv.prepareForInplacePassingLang
  refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_deinitLang _ _ _

private theorem langNoFinish_createFrameLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (func : Function) (pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    LangNoFinish (fun fr => fr.stack_pop_action = pop_action)
      (env.createFrameLang func pop_action caller_conv caller_ret_ty caller_args).run := by
  unfold GlobalEnv.createFrameLang
  refine langNoFinish_bind _ _ (langNoFinish_storageLiveLang _ _) fun fr1 hfr1 => ?_
  refine langNoFinish_bind _ _ (langNoFinish_list_forIn (P := fun fr => fr.stack_pop_action = pop_action)
    _ fr1 hfr1 _ fun arg fr hfr =>
      langNoFinish_bind _ _ (langNoFinish_storageLiveLang fr arg) fun fr' hfr' =>
        langNoFinish_pure (hfr'.trans hfr)) fun fr2 hfr2 => ?_
  dsimp only
  split; · exact langNoFinish_throwUb_bind _ _
  refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
    langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ => ?_
  split; · exact langNoFinish_throwUb_bind _ _
  split; · exact langNoFinish_throwUb_bind _ _
  refine langNoFinish_bind _ _ (langNoFinish_list_forIn (P := fun _ => True) _ () trivial _ fun entry _ _ => by
    rcases entry with ⟨callee_local, caller_val, caller_ty⟩
    dsimp only
    refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ => ?_
    split; · exact langNoFinish_throwUb_bind _ _
    refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_typedStoreUnwrapLang env _ _ _ _ _) fun _ _ =>
      langNoFinish_pure trivial) fun _ _ => ?_
  exact langNoFinish_pure hfr2

private theorem langNoFinish_evalSharedIntrinsicLang {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (intrinsic : IntrinsicOp)
    (args : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    LangNoFinish (fun _ => True) (env.evalSharedIntrinsicLang intrinsic args ret_ty).run := by
  unfold GlobalEnv.evalSharedIntrinsicLang
  cases intrinsic with
  | Exit => unfold GlobalEnv.exitLang; prove_nf
  | Abort => unfold MiniRust.throwAbort; prove_nf
  | PrintStdout => dsimp only; prove_nf
  | PrintStderr => dsimp only; prove_nf
  | Allocate => dsimp only; prove_nf
  | Deallocate => dsimp only; prove_nf
  | Assume => dsimp only; prove_nf
  | RawEq =>
    dsimp only
    unfold GlobalEnv.loadRawDataLang
    prove_nf
  | AtomicStore =>
    dsimp only
    repeat' (first
      | exact trivial | apply langNoFinish_pure (P := fun _ => True)
      | apply langNoFinish_bind (Q := fun _ => True)
      | apply langNoFinish_liftM_panic | apply langNoFinish_throwUb
      | apply langNoFinish_typedStoreLang | split | intro _)
  | AtomicLoad =>
    dsimp only
    repeat' (first
      | exact trivial | apply langNoFinish_pure (P := fun _ => True)
      | apply langNoFinish_bind (Q := fun _ => True)
      | apply langNoFinish_liftM_panic | apply langNoFinish_liftM_resultPanic
      | apply langNoFinish_throwUb | apply langNoFinish_typedLoadLang
      | apply langNoFinish_checkValueDerefLang | split | intro _)
  | AtomicCompareExchange =>
    dsimp only
    repeat' (first
      | exact trivial | apply langNoFinish_pure (P := fun _ => True)
      | apply langNoFinish_bind (Q := fun _ => True)
      | apply langNoFinish_liftM_panic | apply langNoFinish_throwUb
      | apply langNoFinish_triggerMem | split | intro _)
  | AtomicFetchAndOp op =>
    dsimp only
    split; · exact langNoFinish_throwUb_bind _ _
    refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun p0 _ => ?_
    rcases p0 with ⟨arg0, _⟩
    cases arg0 with
    | Ptr ptr =>
      cases ptr with
      | mk thin mdata =>
        cases mdata with
        | none =>
          dsimp only
          refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun p1 _ => ?_
          split; · exact langNoFinish_throwUb_bind _ _
          cases ret_ty with
          | Int int_ty =>
            dsimp only
            refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
              langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
              langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ => ?_
            split; · exact langNoFinish_throwUb_bind _ _
            refine langNoFinish_bind _ _ (langNoFinish_triggerMem (MemReq.atomicRmw _ _ _ _)) fun _ _ =>
              langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun prevOpt _ => ?_
            cases prevOpt with
            | none => exact langNoFinish_liftM_panic _
            | some _ => exact trivial
          | _ => exact langNoFinish_throwUb _
        | some _ => exact langNoFinish_throwUb _
    | _ => exact langNoFinish_throwUb _
  | PointerExposeProvenance | PointerWithExposedProvenance =>
    dsimp only; prove_nf
  | Lock _ | Spawn | Join | GetUnwindPayload =>
    exact langNoFinish_liftM_panic _

mutual
  private theorem langNoFinish_evalValueLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : ValueExpr)
      (hbo : BottomOfStackOnlyAtZero self) :
      LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
        (self.evalValueLang env val).run := by
    cases val with
    | Constant c ty =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_liftM_resultPanic _) fun _ _ => langNoFinish_pure ⟨hbo, rfl⟩
    | Tuple exprs ty =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_evalValueListLang self env exprs hbo) fun (_, self') h' =>
        langNoFinish_pure h'
    | Union field expr union_ty =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      cases union_ty <;> dsimp only
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_evalValueLang self env expr hbo) fun (_, self') h' =>
        langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
        langNoFinish_pure h'
    | Variant d data enum_ty =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_evalValueLang self env data hbo) fun (_, self') h' =>
        langNoFinish_pure h'
    | GetDiscriminant placeExpr =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env placeExpr hbo) fun ((place, ty), self1) h1 => ?_
      cases ty <;> dsimp only
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      split; · exact langNoFinish_throwUb _
      refine langNoFinish_bind _ _ (langNoFinish_decodeDiscriminant inst.T _
        (fun idx sz => langNoFinish_bind _ _ (langNoFinish_ptrOffsetInboundsLang env _ _) fun _ _ =>
          langNoFinish_triggerMem (MemReq.load _ _ _ _)) _) fun discOpt _ => ?_
      cases discOpt with
      | none => exact langNoFinish_throwUb _
      | some _ => exact langNoFinish_pure h1
    | Load source =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env source hbo) fun ((p, ty), self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_placeLoadLang env p ty) fun _ _ => langNoFinish_pure h1
    | AddrOf target ptr_ty =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env target hbo) fun ((p, _), self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_liftM_resultPanic _) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_checkPtrDerefLang env _ _) fun _ _ =>
        langNoFinish_bind _ _ (langNoFinish_mutateCurFrame h1.1 _ fun fr =>
          langNoFinish_bind _ _ (langNoFinish_triggerMem _) fun _ _ => langNoFinish_pure rfl) fun (_, self2) h2 =>
        langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩
    | UnOp op operand =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_evalValueLang self env operand hbo) fun (v, self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_evalUnOpLang env op v) fun _ _ => langNoFinish_pure h1
    | BinOp op left right =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_evalValueLang self env left hbo) fun (lv, self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_evalValueLang self1 env right h1.1) fun (rv, self2) h2 =>
        langNoFinish_bind _ _ (langNoFinish_evalBinOpLang env op lv rv) fun _ _ =>
        langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩

  private theorem langNoFinish_evalValueListLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (exprs : List ValueExpr), BottomOfStackOnlyAtZero self →
        LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
          (self.evalValueListLang env exprs).run
    | [], hbo => by rw [Thread.evalValueListLang.eq_def]; exact langNoFinish_pure ⟨hbo, rfl⟩
    | e :: rest, hbo => by
      rw [Thread.evalValueListLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_evalValueLang self env e hbo) fun (_, self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_evalValueListLang self1 env rest h1.1) fun (_, self2) h2 =>
        langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩

  private theorem langNoFinish_evalPlaceLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (place : PlaceExpr)
      (hbo : BottomOfStackOnlyAtZero self) :
      LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
        (self.evalPlaceLang env place).run := by
    cases place with
    | Local name =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun cur _ =>
        langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ => ?_
      cases cur.locals.get name with
      | none => exact langNoFinish_throwUb _
      | some _ => exact langNoFinish_pure ⟨hbo, rfl⟩
    | Deref operand ty =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_evalValueLang self env operand hbo) fun ((val, opTy), self1) h1 => ?_
      cases val <;> cases opTy <;> dsimp only
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      rename_i ptr ptr_type
      cases ptr_type.safePointee <;> dsimp only
      · exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_pure h1
      · exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_triggerMem (MemReq.dereferenceable _ _)) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_pure h1
    | Field rootExpr field =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env rootExpr hbo) fun ((root, ty), self1) h1 => ?_
      have htail : ∀ (m : LangStepM M (Offset × Ty)),
          LangNoFinish (fun _ => True) m.run →
          LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
            (m >>= fun (offset, field_ty) => do
              let tyLay ← liftM (ty.layout inst.T)
              let totalSize ← liftM (env.computeSize tyLay root.ptr.metadata)
              liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size")
              let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
              let fieldLay ← liftM (field_ty.layout inst.T)
              let ptr' := if !fieldLay.isSized then ptr.widen root.ptr.metadata else ptr.widen none
              return (({ root with ptr := ptr' }, field_ty), self1)).run := fun m hm =>
        langNoFinish_bind m _ hm fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_ptrOffsetInboundsLang env _ _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_pure h1
      cases ty <;> dsimp only
      all_goals try exact htail _ (langNoFinish_liftM_panic _)
      split
      · exact htail _ (langNoFinish_liftM_panic _)
      · split
        · exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
            langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
            langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
            htail _ (langNoFinish_pure trivial)
        · exact htail _ (langNoFinish_liftM_panic _)
    | Index rootExpr indexExpr =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env rootExpr hbo) fun ((root, ty), self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_evalValueLang self1 env indexExpr h1.1) fun ((idxVal, _), self2) h2 => ?_
      cases idxVal <;> dsimp only
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      rename_i index
      have hcont : ∀ (md : Option (PointerMeta inst.Provenance)) (p : Ty × Int),
          LangNoFinish (fun r => BottomOfStackOnlyAtZero r.2 ∧ r.2.state = self.state) (ExceptT.run
            (if (decide (index < 0) || decide (index ≥ p.2)) = true then do
                throwUb "access to out-of-bounds index"
                let elemLay ← liftM (p.1.layout inst.T)
                let elem_size ← liftM (elemLay.expectSize "WF ensures array & slice elements are sized")
                let offset ← liftM (elem_size.mulM index)
                let tyLay ← liftM (ty.layout inst.T)
                let totalSize ← liftM (env.computeSize tyLay md)
                liftM (assertM (decide (offset ≤ totalSize))
                  "sanity check: the indexed offset should not be outside what the type allows.")
                let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
                Pure.pure ((({ ptr := ptr.widen none, aligned := root.aligned } : Place inst.Provenance), p.1), self2)
              else do
                let elemLay ← liftM (p.1.layout inst.T)
                let elem_size ← liftM (elemLay.expectSize "WF ensures array & slice elements are sized")
                let offset ← liftM (elem_size.mulM index)
                let tyLay ← liftM (ty.layout inst.T)
                let totalSize ← liftM (env.computeSize tyLay md)
                liftM (assertM (decide (offset ≤ totalSize))
                  "sanity check: the indexed offset should not be outside what the type allows.")
                let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
                Pure.pure ((({ ptr := ptr.widen none, aligned := root.aligned } : Place inst.Provenance), p.1), self2))) := by
        intro md p
        split; · exact langNoFinish_throwUb_bind _ _
        exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langNoFinish_bind _ _ (langNoFinish_ptrOffsetInboundsLang env _ _) fun _ _ =>
          langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩
      cases ty <;> dsimp only
      all_goals try exact langNoFinish_bind (Q := fun _ => True) _ _ (langNoFinish_liftM_panic _) fun p _ => hcont root.ptr.metadata p
      · exact langNoFinish_bind (Q := fun _ => True) _ _ (langNoFinish_pure trivial) fun p _ => hcont root.ptr.metadata p
      · cases root.ptr.metadata with
        | none => exact langNoFinish_bind (Q := fun _ => True) _ _ (langNoFinish_liftM_panic _) fun p _ => hcont none p
        | some mdata => cases mdata with
          | ElementCount c => exact langNoFinish_bind (Q := fun _ => True) _ _ (langNoFinish_pure trivial) fun p _ => hcont (some (.ElementCount c)) p
          | VTablePointer v => exact langNoFinish_bind (Q := fun _ => True) _ _ (langNoFinish_liftM_panic _) fun p _ => hcont (some (.VTablePointer v)) p
    | Downcast rootExpr disc =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env rootExpr hbo) fun ((root, ty), self1) h1 => ?_
      cases ty <;> dsimp only
      all_goals exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ => langNoFinish_pure h1
end

mutual
  private theorem langNoFinish_retagValLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool)
      (hbo : BottomOfStackOnlyAtZero self) :
      LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
        (self.retagValLang env val ty fn_entry).run := by
    cases ty with
    | Int _ | Bool | Union _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact langNoFinish_pure ⟨hbo, rfl⟩ | exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
    | Ptr _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only
      all_goals try exact langNoFinish_pure ⟨hbo, rfl⟩
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      exact langNoFinish_bind _ _ (langNoFinish_mutateCurFrame hbo _ fun fr =>
        langNoFinish_bind _ _ (langNoFinish_triggerMem _) fun _ _ => langNoFinish_pure rfl) fun (_, self') h' =>
        langNoFinish_pure h'
    | PatternedPrim innerTy _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact langNoFinish_pure ⟨hbo, rfl⟩ | exact langNoFinish_retagValLang self env _ innerTy fn_entry hbo
    | Tuple sized_fields _ _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only
      all_goals try exact langNoFinish_pure ⟨hbo, rfl⟩
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      exact langNoFinish_bind _ _ (langNoFinish_retagTupleFieldsLang self env _ sized_fields fn_entry hbo) fun (_, self') h' =>
        langNoFinish_pure h'
    | Array elem _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only
      all_goals try exact langNoFinish_pure ⟨hbo, rfl⟩
      all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      exact langNoFinish_bind _ _ (langNoFinish_retagArrayValsLang self env _ elem fn_entry hbo) fun (_, self') h' =>
        langNoFinish_pure h'
    | Enum variants _ _ _ _ =>
      cases val with
      | Variant d data =>
        rw [Thread.retagValLang.eq_def]; dsimp only
        cases hvar : variants.get d with
        | none => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
        | some v =>
          cases v with
          | mk vty _ =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact langNoFinish_bind _ _ (langNoFinish_retagValLang self env data vty fn_entry hbo) fun (_, self') h' =>
              langNoFinish_pure h'
      | Int _ | Bool | Union _ =>
        rw [Thread.retagValLang.eq_def]; exact langNoFinish_pure ⟨hbo, rfl⟩
      | Ptr _ | Tuple _ =>
        rw [Thread.retagValLang.eq_def]; exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
    | Slice _ | TraitObject _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact langNoFinish_pure ⟨hbo, rfl⟩ | exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      apply Prod.Lex.left; simp_wf; omega

  private theorem langNoFinish_retagTupleFieldsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)) (fn_entry : Bool),
        BottomOfStackOnlyAtZero self →
        LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
          (self.retagTupleFieldsLang env vals fields fn_entry).run
    | [], _, _, hbo => by rw [Thread.retagTupleFieldsLang.eq_def]; exact langNoFinish_pure ⟨hbo, rfl⟩
    | _ :: _, [], _, hbo => by rw [Thread.retagTupleFieldsLang.eq_def]; exact langNoFinish_pure ⟨hbo, rfl⟩
    | v :: vs, (_, fty) :: fs, fn_entry, hbo => by
      rw [Thread.retagTupleFieldsLang.eq_def]; dsimp only
      exact langNoFinish_bind _ _ (langNoFinish_retagValLang self env v fty fn_entry hbo) fun (_, self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_retagTupleFieldsLang self1 env vs fs fn_entry h1.1) fun (_, self2) h2 =>
        langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩
  termination_by _ fields _ _ => (sizeOf fields, 0)
  decreasing_by
    all_goals apply Prod.Lex.left; simp_wf; omega

  private theorem langNoFinish_retagArrayValsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (vals : List (Value inst.Provenance)) (elem : Ty)
      (fn_entry : Bool) (hbo : BottomOfStackOnlyAtZero self) :
      LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
        (self.retagArrayValsLang env vals elem fn_entry).run := by
    cases vals <;> rw [Thread.retagArrayValsLang.eq_def] <;> dsimp only
    · exact langNoFinish_pure ⟨hbo, rfl⟩
    · exact langNoFinish_bind _ _ (langNoFinish_retagValLang self env _ elem fn_entry hbo) fun (_, self1) h1 =>
        langNoFinish_bind _ _ (langNoFinish_retagArrayValsLang self1 env _ elem fn_entry h1.1) fun (_, self2) h2 =>
        langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals apply Prod.Lex.right; simp_wf; omega
end

private theorem langNoFinish_evalStatementLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (stmt : Statement)
    (hbo : BottomOfStackOnlyAtZero self) :
    LangNoFinish (fun th' => BottomOfStackOnlyAtZero th' ∧ th'.state = self.state)
      (self.evalStatementLang env stmt).run := by
  unfold Thread.evalStatementLang
  cases stmt with
  | Assign dst src =>
    exact langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env dst hbo) fun ((p, ty), self1) h1 =>
      langNoFinish_bind _ _ (langNoFinish_evalValueLang self1 env src h1.1) fun ((val, _), self2) h2 =>
      langNoFinish_bind _ _ (langNoFinish_placeStoreLang env p val ty) fun _ _ =>
      langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩
  | PlaceMention p =>
    exact langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env p hbo) fun (_, self1) h1 =>
      langNoFinish_pure h1
  | SetDiscriminant dst value =>
    refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env dst hbo) fun ((p, ty), self1) h1 => ?_
    cases ty with
    | Enum variants _ _ _ _ =>
      dsimp only
      split; · exact langNoFinish_throwUb_bind _ _
      cases variants.get value with
      | none => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      | some variant =>
        exact langNoFinish_bind _ _ (langNoFinish_encodeDiscriminant inst.T _
          (fun off bs => langNoFinish_bind _ _ (langNoFinish_ptrOffsetInboundsLang env _ _) fun _ _ =>
            langNoFinish_triggerMem (MemReq.store _ _ _ _)) variant.tagger) fun _ _ => langNoFinish_pure h1
    | _ => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
  | Validate place fn_entry =>
    exact langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env place hbo) fun ((p, ty), self1) h1 =>
      langNoFinish_bind _ _ (langNoFinish_placeLoadLang env p ty) fun val0 _ =>
      langNoFinish_bind _ _ (langNoFinish_retagValLang self1 env val0 ty fn_entry h1.1) fun (val1, self2) h2 =>
      langNoFinish_bind _ _ (langNoFinish_placeStoreLang env p val1 ty) fun _ _ =>
      langNoFinish_pure ⟨h2.1, h2.2.trans h1.2⟩
  | Deinit place =>
    refine langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env place hbo) fun ((p, ty), self1) h1 => ?_
    dsimp only
    split; · exact langNoFinish_throwUb_bind _ _
    exact langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_deinitLang _ _ _) fun _ _ => langNoFinish_pure h1
  | StorageLive loc =>
    exact langNoFinish_bind _ _ (langNoFinish_mutateCurFrame hbo _ fun fr =>
      langNoFinish_bind _ _ (langNoFinish_storageLiveLang fr loc) fun fr' hfr' =>
        langNoFinish_pure hfr') fun (_, self1) h1 => langNoFinish_pure h1
  | StorageDead loc =>
    exact langNoFinish_bind _ _ (langNoFinish_mutateCurFrame hbo _ fun fr =>
      langNoFinish_bind _ _ (langNoFinish_storageDeadLang fr loc) fun fr' hfr' =>
        langNoFinish_pure hfr') fun (_, self1) h1 => langNoFinish_pure h1

private theorem langNoFinish_evalIntrinsicLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (intrinsic : IntrinsicOp)
    (args : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty)
    (hbo : BottomOfStackOnlyAtZero self) (hnt : self.state ≠ .Terminated) :
    LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state ≠ .Terminated)
      (self.evalIntrinsicLang env intrinsic args ret_ty).run := by
  unfold Thread.evalIntrinsicLang
  cases intrinsic with
  | Lock lk =>
    cases lk with
    | Create =>
      dsimp only; split; · exact langNoFinish_throwUb _
      cases ret_ty <;> dsimp only
      all_goals try exact langNoFinish_throwUb _
      exact fun _ => ⟨hbo, hnt⟩
    | Acquire =>
      dsimp only; split; · exact langNoFinish_throwUb _
      refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun (arg0, _) _ => ?_
      cases arg0 <;> dsimp only
      all_goals try exact langNoFinish_throwUb _
      split; · exact langNoFinish_throwUb _
      intro acq
      cases acq
      · exact ⟨hbo, fun h => by cases h⟩
      · exact ⟨hbo, hnt⟩
    | Release =>
      dsimp only; split; · exact langNoFinish_throwUb _
      refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun (arg0, _) _ => ?_
      cases arg0 <;> dsimp only
      all_goals try exact langNoFinish_throwUb _
      split; · exact langNoFinish_throwUb _
      exact fun _ => ⟨hbo, hnt⟩
  | Spawn =>
    dsimp only; split; · exact langNoFinish_throwUb _
    refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_liftM_resultPanic _) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun (_, data_ptr_ty) _ => ?_
    cases data_ptr_ty <;> dsimp only
    all_goals try exact langNoFinish_throwUb _
    cases ret_ty <;> dsimp only
    all_goals try exact langNoFinish_throwUb _
    exact langNoFinish_bind _ _ (langNoFinish_createFrameLang env _ _ _ _ _) fun _ _ =>
      fun _ => ⟨hbo, hnt⟩
  | Join =>
    dsimp only; split; · exact langNoFinish_throwUb _
    refine langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun (arg0, _) _ => ?_
    cases arg0 <;> dsimp only
    all_goals try exact langNoFinish_throwUb _
    split; · exact langNoFinish_throwUb _
    intro done
    cases done
    · exact ⟨hbo, fun h => by cases h⟩
    · exact ⟨hbo, hnt⟩
  | GetUnwindPayload =>
    dsimp only; split; · exact langNoFinish_throwUb _
    cases ret_ty <;> dsimp only
    all_goals try exact langNoFinish_throwUb _
    split; · exact langNoFinish_throwUb _
    cases SpecList.last self.unwind_payloads with
    | none => exact langNoFinish_throwUb _
    | some _ => exact langNoFinish_pure ⟨hbo, hnt⟩
  | _ =>
    exact langNoFinish_bind _ _ (langNoFinish_evalSharedIntrinsicLang env _ args ret_ty) fun _ _ =>
      langNoFinish_pure ⟨hbo, hnt⟩

private theorem langNoFinish_evalArgumentLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (arg : ArgumentExpr)
    (hbo : BottomOfStackOnlyAtZero self) :
    LangNoFinish (fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
      (self.evalArgumentLang env arg).run := by
  unfold Thread.evalArgumentLang
  cases arg with
  | ByValue v => exact langNoFinish_evalValueLang self env v hbo
  | InPlace p =>
    exact langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env p hbo) fun ((pl, ty), self1) h1 =>
      langNoFinish_bind _ _ (langNoFinish_placeLoadLang env pl ty) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_prepareForInplacePassingLang env pl ty) fun _ _ =>
      langNoFinish_pure h1

private theorem langNoFinish_evalCallLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (callee : Function) (caller_conv : CallingConvention)
    (args : SpecList (Value inst.Provenance × Ty)) (caller_ret : Place inst.Provenance × Ty)
    (next_block unwind_block : Option BbName)
    (hbo : BottomOfStackOnlyAtZero self) :
    LangNoFinish (fun th' => BottomOfStackOnlyAtZero th' ∧ th'.state = self.state)
      (self.evalCallLang env callee caller_conv args caller_ret next_block unwind_block).run := by
  unfold Thread.evalCallLang
  dsimp only
  refine langNoFinish_bind _ _ (langNoFinish_createFrameLang env callee _ caller_conv _ args) fun fr hfr => ?_
  unfold Thread.mutateCurStack
  simp only [pure_bind]
  refine langNoFinish_pure ⟨?_, rfl⟩
  exact bottomOfStackOnlyAtZero_push hbo fr (by rw [hfr]; intro h; cases h)

private theorem langFinishOk_evalTerminatorLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (term : Terminator)
    (hbo : BottomOfStackOnlyAtZero self) (hnt : self.state ≠ .Terminated) :
    LangFinishOk (self.evalTerminatorLang env term).run := by
  unfold Thread.evalTerminatorLang
  cases term with
  | Goto nb =>
    exact langNoFinish_to_langFinishOk <|
      langNoFinish_liftM_panic_pred _ fun th' h =>
        let ⟨h1, h2⟩ := jumpToBlock_preserves hbo nb h
        ⟨h1, h2 ▸ hnt⟩
  | Switch val cases fallback =>
    refine langNoFinish_to_langFinishOk <|
      langNoFinish_bind _ _ (langNoFinish_evalValueLang self env val hbo) fun ((v, _), self1) h1 => ?_
    cases v <;> dsimp only
    all_goals try exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
    exact langNoFinish_liftM_panic_pred _ fun th' h =>
      let ⟨hb, hs⟩ := jumpToBlock_preserves h1.1 _ h
      ⟨hb, (hs.trans h1.2) ▸ hnt⟩
  | Unreachable => exact trivial
  | Call callee caller_conv args ret_expr next_block unwind_block =>
    exact langNoFinish_to_langFinishOk <|
      langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env ret_expr hbo) fun ((rp, rty), self1) h1 =>
      langNoFinish_bind _ _ (langNoFinish_prepareForInplacePassingLang env rp rty) fun _ _ =>
      langNoFinish_bind _ _ (langNoFinish_evalValueLang self1 env callee h1.1) fun (_, self2) h2 =>
      langNoFinish_bind _ _ (langNoFinish_liftM_resultPanic _) fun callee_fn _ =>
      langNoFinish_bind _ _ (langNoFinish_specList_mapStateM (P := fun th => BottomOfStackOnlyAtZero th ∧ th.state = self.state)
        args self2 ⟨h2.1, h2.2.trans h1.2⟩ (fun arg th => th.evalArgumentLang env arg)
        fun arg th hth => langNoFinish_mono (fun p hp => ⟨hp.1, hp.2.trans hth.2⟩)
          (langNoFinish_evalArgumentLang th env arg hth.1)) fun (evalArgs, self3) h3 =>
      langNoFinish_mono (fun th' hth' => ⟨hth'.1, (hth'.2.trans h3.2) ▸ hnt⟩)
        (langNoFinish_evalCallLang self3 env callee_fn caller_conv evalArgs (rp, rty) next_block unwind_block h3.1)
  | StartUnwind payload ub =>
    refine langNoFinish_to_langFinishOk <|
      langNoFinish_bind _ _ (langNoFinish_evalValueLang self env payload hbo) fun ((pv, pty), self1) h1 => ?_
    cases pv with
    | Ptr payloadPtr =>
      cases pty with
      | Ptr pt =>
        cases pt with
        | Raw mk =>
          cases mk with
          | None =>
            exact langNoFinish_liftM_panic_pred _ fun th' h =>
              let ⟨hb, hs⟩ := jumpToBlock_preserves
                (th := { self1 with unwind_payloads := SpecList.push self1.unwind_payloads payloadPtr.thin_pointer })
                h1.1 ub h
              ⟨hb, (hs.trans h1.2) ▸ hnt⟩
          | _ => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
        | _ => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
      | _ => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
    | _ => exact langNoFinish_liftM_panic_pred _ fun _ h => by cases h
  | StopUnwind nb =>
    dsimp only
    cases (SpecList.pop self.unwind_payloads).1 with
    | none => exact trivial
    | some _ =>
      exact langNoFinish_to_langFinishOk <|
        langNoFinish_liftM_panic_pred _ fun th' h =>
          let ⟨hb, hs⟩ := jumpToBlock_preserves
            (th := { self with unwind_payloads := (SpecList.pop self.unwind_payloads).2 }) hbo nb h
          ⟨hb, hs ▸ hnt⟩
  | ResumeUnwind =>
    unfold Thread.mutateCurStack
    cases hpop : self.stack.pop with
    | mk popped rest =>
      cases popped with
      | none =>
        have hlift : (liftM (Option.unwrapM (α := StackFrame M) none "evalTerminator ResumeUnwind: empty stack") :
            LangStepM M (StackFrame M)) = liftM (specPanic "evalTerminator ResumeUnwind: empty stack") := rfl
        simp only [hpop]
        rw [hlift]
        exact langNoFinish_to_langFinishOk <|
          langNoFinish_bind _ _
            (langNoFinish_bind _ _
              (langNoFinish_bind _ _ (langNoFinish_liftM_panic_pred _ fun _ h => by cases h)
                fun _ h => False.elim h)
              fun _ h => False.elim h)
            fun _ h => False.elim h
      | some fr =>
        have ⟨hbo_rest, _⟩ := bottomOfStackOnlyAtZero_pop hbo hpop
        have hlift : (liftM ((some fr).unwrapM "evalTerminator ResumeUnwind: empty stack") :
            LangStepM M (StackFrame M)) = pure fr := rfl
        simp only [hpop]
        rw [hlift, pure_bind, pure_bind, pure_bind]
        refine langNoFinish_to_langFinishOk <|
          langNoFinish_bind _ _ (langNoFinish_teardownLocalsLang fr) fun _ _ => ?_
        cases fr.stack_pop_action with
        | BottomOfStack => exact langNoFinish_throwUb _
        | BackToCaller _ ub _ =>
          cases ub with
          | none => exact langNoFinish_throwUb _
          | some b =>
            exact langNoFinish_liftM_panic_pred _ fun th' h =>
              let ⟨hb, hs⟩ := jumpToBlock_preserves hbo_rest b h
              ⟨hb, hs ▸ hnt⟩
  | Intrinsic intrinsic args ret_expr next_block =>
    refine langNoFinish_to_langFinishOk <|
      langNoFinish_bind _ _ (langNoFinish_evalPlaceLang self env ret_expr hbo) fun ((rp, rty), self1) h1 =>
      langNoFinish_bind _ _ (langNoFinish_specList_mapStateM (P := fun th => BottomOfStackOnlyAtZero th ∧ th.state = self.state)
        args self1 h1 (fun arg th => th.evalValueLang env arg)
        fun arg th hth => langNoFinish_mono (fun p hp => ⟨hp.1, hp.2.trans hth.2⟩)
          (langNoFinish_evalValueLang th env arg hth.1)) fun (evalArgs, self2) h2 =>
      langNoFinish_bind _ _ (langNoFinish_evalIntrinsicLang self2 env intrinsic evalArgs rty h2.1 (h2.2 ▸ hnt)) fun (val, self3) h3 =>
      langNoFinish_bind _ _ (langNoFinish_placeStoreLang env rp val rty) fun _ _ => ?_
    cases next_block with
    | none => exact langNoFinish_throwUb _
    | some nb =>
      exact langNoFinish_liftM_panic_pred _ fun th' h =>
        let ⟨hb, hs⟩ := jumpToBlock_preserves h3.1 nb h
        ⟨hb, hs ▸ h3.2⟩
  | Return =>
    unfold Thread.mutateCurStack
    cases hpop : self.stack.pop with
    | mk popped rest =>
      cases popped with
      | none =>
        have hlift : (liftM (Option.unwrapM (α := StackFrame M) none "evalTerminator Return: empty stack") :
            LangStepM M (StackFrame M)) = liftM (specPanic "evalTerminator Return: empty stack") := rfl
        simp only [hpop]
        rw [hlift]
        exact langNoFinish_to_langFinishOk <|
          langNoFinish_bind _ _
            (langNoFinish_bind _ _
              (langNoFinish_bind _ _ (langNoFinish_liftM_panic_pred _ fun _ h => by cases h)
                fun _ h => False.elim h)
              fun _ h => False.elim h)
            fun _ h => False.elim h
      | some fr =>
        have ⟨hbo_rest, hbot_nil⟩ := bottomOfStackOnlyAtZero_pop hbo hpop
        have hlift : (liftM ((some fr).unwrapM "evalTerminator Return: empty stack") :
            LangStepM M (StackFrame M)) = pure fr := rfl
        simp only [hpop]
        rw [hlift, pure_bind, pure_bind, pure_bind]
        refine langFinishOk_bind_noFinish _ _ (langNoFinish_liftM_panic _) fun callee_ty _ =>
          langFinishOk_bind_noFinish _ _ (langNoFinish_liftM_panic _) fun _ _ =>
          langFinishOk_bind_noFinish _ _ (langNoFinish_liftM_panic _) fun align _ =>
          langFinishOk_bind_noFinish _ _ (langNoFinish_liftM_panic _) fun ret_ptr _ =>
          langFinishOk_bind_noFinish _ _ (langNoFinish_typedLoadLang env ret_ptr callee_ty align .None) fun ret_val _ =>
          langFinishOk_bind_noFinish _ _ (langNoFinish_teardownLocalsLang fr) fun _ _ => ?_
        cases hspa : fr.stack_pop_action with
        | BottomOfStack =>
          have hnil : rest = [] := hbot_nil hspa
          subst hnil
          change LangFinishOk ((triggerConcLang .finishBottomFrame >>= fun _ =>
            (liftM (assertM (SpecList.len ([] : SpecList (StackFrame M)) == 0)
              "terminateActiveThread: non-empty stack") : LangStepM M Unit) >>= fun _ =>
            Pure.pure ({ self with stack := [], state := .Terminated } : Thread M))).run
          have hassert : (liftM (assertM (SpecList.len ([] : SpecList (StackFrame M)) == 0)
              "terminateActiveThread: non-empty stack") : LangStepM M Unit) = pure () := rfl
          rw [hassert]
          refine ⟨{ self with stack := [], state := .Terminated }, ?_, rfl, bottomOfStackOnlyAtZero_nil _ _⟩
          rfl
        | BackToCaller next_block _ caller_ret_ptr =>
          refine langNoFinish_to_langFinishOk <|
            langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun _ _ =>
            langNoFinish_bind _ _ (langNoFinish_typedStoreLang env caller_ret_ptr ret_val callee_ty align .None) fun _ _ => ?_
          cases next_block with
          | none => exact langNoFinish_throwUb _
          | some nb =>
            exact langNoFinish_liftM_panic_pred _ fun th' h =>
              let ⟨hb, hs⟩ := jumpToBlock_preserves hbo_rest nb h
              ⟨hb, hs ▸ hnt⟩

theorem stepLang_langFinishOk {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (hbo : BottomOfStackOnlyAtZero self) (hnt : self.state ≠ .Terminated) :
    LangFinishOk (self.stepLang env).run := by
  unfold Thread.stepLang
  refine langFinishOk_bind_noFinish _ _ (langNoFinish_liftM_panic _) fun frame _ =>
    langFinishOk_bind_noFinish _ _ (langNoFinish_liftM_panic _) fun block _ => ?_
  split
  · exact langFinishOk_evalTerminatorLang self env block.terminator hbo hnt
  · refine langNoFinish_to_langFinishOk <|
      langNoFinish_bind _ _ (langNoFinish_liftM_panic _) fun stmt _ =>
      langNoFinish_bind _ _ (langNoFinish_evalStatementLang self env stmt hbo) fun self1 h1 => ?_
    refine langNoFinish_bind _ _
      (langNoFinish_liftM_panic_pred (P := fun p => BottomOfStackOnlyAtZero p.2 ∧ p.2.state = self.state)
        (self1.mutateCurFrame (m := PanicM) fun fr => pure ((), { fr with next_stmt := fr.next_stmt + 1 }))
        fun res h =>
          let ⟨hb, hs⟩ := mutateCurFrame_panic_preserves h1.1
            (fun fr => ((), { fr with next_stmt := fr.next_stmt + 1 })) (fun _ => rfl) h
          ⟨hb, hs.trans h1.2⟩)
      fun p hp => by rcases p with ⟨⟨⟩, self2⟩; exact langNoFinish_pure ⟨hp.1, hp.2 ▸ hnt⟩

theorem stepLang_pendingFinishOk {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (hbo : BottomOfStackOnlyAtZero self) (hnt : self.state ≠ .Terminated) :
    PendingFinishOk (expandNonAtomic (self.stepLang env).run) :=
  expandNonAtomic_pendingFinishOk _ (stepLang_langFinishOk self env hbo hnt)

end PendingFinishInvariant

/-! ## 2. Operational Machine `EHandler` (`machineEH`) & `EHandlerAdequate` -/

section MachineEHandler

/-- Concrete operational state of `machineEH M TermOk`. -/
abbrev MachineState (M : Type) [inst : Memory M] : Type :=
  (MiniRustConcState M (ITree.ITree (machineE M) PEmpty) ×
    ((ULift Nat × ULift Nat) × (String × String))) ×
  SharedMem M

/-- Full operational `EHandler` for `machineE M`, matching `machineH T TermPost`. -/
def machineEH (M : Type) [inst : Memory M]
    (TermOk : TerminationInfo → String → String → Prop) :
    ITree.Exec.EHandler (machineE M) (machineE M) PEmpty (MachineState M) :=
  (miniRustConcEH M ⊕ₑₕ
    (stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH inst.Provenance TermOk).toEHandler) ⊕ₑₕ
  (raceMemCastEH M).toEHandler

/-- Synthesis check: `EHandlerAdequate (machineH T TermPost) (machineEH (BasicMem T) TermOk)`. -/
@[instance_reducible]
def machineEH_adequate (T : Type) [Target T] {GF : BundledGFunctors}
    [InvGS GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝) :
    EHandlerAdequate (PROP := IProp GF) (machineH T TermPost) (machineEH (BasicMem T) TermOk) := by
  letI : SEHandlerAdequate (baseTermH (BasicProvenance Unit) TermPost)
      (baseTermEH (BasicProvenance Unit) TermOk) :=
    baseTermEH_adequate (BasicProvenance Unit) TermPost TermOk hTerm
  unfold machineEH
  infer_instance

/-- Predicate asserting a `SpecTree` emits no `.write` events. -/
def SpecTreeNoWrite {Prov α : Type} : Specr.SpecTree Prov α → Prop
  | .ret _ => True
  | .vis (.write _ _) _ => False
  | .vis _ k => ∀ r, SpecTreeNoWrite (k r)

private theorem specTreeNoWrite_bind {Prov α β : Type}
    {t : Specr.SpecTree Prov α} {f : α → Specr.SpecTree Prov β}
    (ht : SpecTreeNoWrite t) (hf : ∀ a, SpecTreeNoWrite (f a)) :
    SpecTreeNoWrite (Specr.ITree.bind t f) := by
  induction t with
  | ret a => exact hf a
  | vis q k ih =>
    cases q with
    | write _ _ => exact False.elim ht
    | panic _ | pick _ _ _ | predict _ _ =>
      intro r; exact ih r (ht r)

private theorem specTreeNoWrite_liftPanic {Prov α : Type} (p : Specr.ITree PanicSig α) :
    SpecTreeNoWrite (Specr.ITree.liftPanic (E := MiniRustSig Prov) p) := by
  cases p with
  | ret _ => trivial
  | vis q _ => cases q with | panic _ => intro r; exact Empty.elim r

private theorem handleRaceMemCastReq_noWrite {M : Type} [inst : Memory M]
    (hAllocNoWrite : ∀ mem kind size align, SpecTreeNoWrite (inst.allocate mem kind size align).run)
    (sh : SharedMem M) (q : (RaceMemCastSig M).Req) :
    SpecTreeNoWrite (sh.handleRaceMemCastReq q).run := by
  rcases q with (rq | cq)
  · cases rq with
    | beginNaStore _ _ _ | beginNaLoad _ _ _ | endAccess _ =>
      exact specTreeNoWrite_bind (specTreeNoWrite_liftPanic _) fun r => by cases r <;> trivial
    | beginNaStoreUnwrap _ _ _ =>
      exact specTreeNoWrite_bind (specTreeNoWrite_liftPanic _) fun r => by cases r <;> trivial
    | base mq =>
      cases mq with
      | allocate kind size align =>
        exact specTreeNoWrite_bind
          (specTreeNoWrite_bind (hAllocNoWrite sh.mem.memory kind size align) fun r => by cases r <;> trivial)
          fun r => by cases r <;> trivial
      | deallocate _ _ _ _ | store _ _ _ _ | load _ _ _ _ | atomicRmw _ _ _ _
      | dereferenceable _ _ | retagPtr _ _ _ _ _ _ | endCall _ | leakCheck =>
        exact specTreeNoWrite_bind (specTreeNoWrite_liftPanic _) fun r => by cases r <;> trivial
      | storeUnwrap _ _ _ _ | isDereferenceable _ _ =>
        exact specTreeNoWrite_bind (specTreeNoWrite_liftPanic _) fun r => by cases r <;> trivial
  · cases cq with
    | expose _ => trivial
    | int2ptr _ =>
      unfold SharedMem.handleRaceMemCastReq SharedMem.handleCastReq IntPtrCast.int2ptr
      exact specTreeNoWrite_bind (fun _ => trivial) fun r => by cases r <;> trivial

theorem basicMem_allocate_noWrite {T : Type} [Target T]
    (mem : BasicMem T) (kind : AllocationKind) (size : Size) (align : Align) :
    SpecTreeNoWrite (Memory.allocate mem kind size align).run := by
  change SpecTreeNoWrite (BasicMemory.allocate mem kind size align () ()).run
  unfold BasicMemory.allocate
  by_cases hsz : (!Target.validSize T size) = true
  · simp only [hsz, ↓reduceIte]; trivial
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    exact specTreeNoWrite_bind (fun _ => trivial) fun r => by cases r <;> trivial

/-! ### Direct `exec` Step Lemmas for `machineEH` -/

private theorem exec_machine_step {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    {steps left : Nat} {io : String × String} {sh : SharedMem M}
    {k : PUnit → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (hle : 1 ≤ left)
    (hk : ITree.Exec.exec (machineEH M TermOk) (k ⟨⟩)
      ((cs, ((ULift.up (steps + 1), ULift.up (left - 1)), io)), sh) p) :
    ITree.Exec.exec (machineEH M TermOk) (StepE.step >>= k)
      ((cs, ((ULift.up steps, ULift.up left), io)), sh) p := by
  simp only [StepE.step, ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact ⟨hle, hk⟩

private theorem exec_machine_term {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    {st : ULift Nat × ULift Nat} {out err : String} {sh : SharedMem M}
    {info : TerminationInfo}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (hnot : ¬ TermOk info out err) :
    ITree.Exec.exec (machineEH M TermOk) (TermE.term info)
      ((cs, (st, (out, err))), sh) p := by
  unfold TermE.term
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact hnot

private theorem exec_machine_base_panic {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : MachineState M} {msg : String}
    {k : Empty → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop} :
    ITree.Exec.exec (machineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.panic msg) : ITree.ITree (machineE M) Empty) >>= k)
      st p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  trivial

private theorem exec_machine_base_write {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    {st : ULift Nat × ULift Nat} {out err : String} {sh : SharedMem M}
    {wr : Specr.DynWrite} {txt : String}
    {k : Unit → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (hk : ITree.Exec.exec (machineEH M TermOk) (k ())
      ((cs, (st, appendOutput wr txt (out, err))), sh) p) :
    ITree.Exec.exec (machineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.write wr txt) : ITree.ITree (machineE M) Unit) >>= k)
      ((cs, (st, (out, err))), sh) p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact hk

private theorem exec_machine_base_pick {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : MachineState M}
    {dom : Specr.ChoiceType inst.Provenance} {distr : Option dom.Distr} {pred : dom.Carrier → Bool}
    {k : { x : dom.Carrier // pred x = true } → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (x : { x : dom.Carrier // pred x = true })
    (hk : ITree.Exec.exec (machineEH M TermOk) (k x) st p) :
    ITree.Exec.exec (machineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.pick dom distr pred) : ITree.ITree (machineE M) _) >>= k)
      st p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact ⟨x, hk⟩

private theorem exec_machine_base_predict {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : MachineState M}
    {dom : Specr.ChoiceType inst.Provenance} {pred : dom.Carrier → Bool}
    {k : { x : dom.Carrier // pred x = true } → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (hk : ∀ x, ITree.Exec.exec (machineEH M TermOk) (k x) st p) :
    ITree.Exec.exec (machineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.predict dom pred) : ITree.ITree (machineE M) _) >>= k)
      st p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact hk

private theorem exec_machine_conc {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    {rest : (ULift Nat × ULift Nat) × (String × String)} {sh : SharedMem M}
    {req : MiniRustConcReq M}
    {k : (miniRustConcE M).O req → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (h : (miniRustConcEH M).handle req cs k
      (fun t' cs' => ITree.Exec.exec (machineEH M TermOk) t' ((cs', rest), sh) p)) :
    ITree.Exec.exec (machineEH M TermOk)
      (((miniRustConcE M).trigger req : ITree.ITree (machineE M) _) >>= k)
      ((cs, rest), sh) p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact h

private theorem exec_machine_raceMemCast {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {other : MiniRustConcState M (ITree.ITree (machineE M) PEmpty) ×
      ((ULift Nat × ULift Nat) × (String × String))}
    {sh : SharedMem M}
    {q : (raceMemCastE M).I}
    {k : (raceMemCastE M).O q → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (h : (raceMemCastEH M).handle q sh
      (fun r sh' => ITree.Exec.exec (machineEH M TermOk) (k r) (other, sh') p)) :
    ITree.Exec.exec (machineEH M TermOk)
      (((raceMemCastE M).trigger q : ITree.ITree (machineE M) _) >>= k)
      (other, sh) p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact h

end MachineEHandler

/-! ## 3. `[Memory M]`-Generic Pure Simulation (`exec_of_not_safeStepsION_machine`) -/

section PureSimulation

private theorem itree_pempty_bind {E : ITree.Effect.{0}} {α : Type}
    (t : ITree.ITree E PEmpty) (f : PEmpty → ITree.ITree E α) :
    t >>= f = t >>= nofun := by
  congr 1; funext x; exact nomatch x

private theorem itree_pempty_bind_self {E : ITree.Effect.{0}}
    (t : ITree.ITree E PEmpty) (f : PEmpty → ITree.ITree E PEmpty) :
    t >>= f = t := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | ret x => exact nomatch x
    | tau t' => simp only [ITree.tau_bind, ITree.tau_approx_1, ih]
    | vis i k =>
      simp only [ITree.vis_bind, ITree.vis_approx_1]
      congr 1; funext o; exact ih (k o)

/-- Continuation executed after `embedRaceStep` finishes a single `Thread.stepLang` step. -/
def postStepCont {M : Type} [inst : Memory M] (env : GlobalEnv M)
    (tid : ThreadId) (th' : Thread M) : ITree.ITree (machineE M) PEmpty :=
  match th'.state with
  | .Enabled =>
    (miniRustConcE M).trigger (.yield tid) >>= fun () =>
    threadITree env tid th'
  | .Terminated =>
    TermE.term (.Ub "unreachable: thread terminated without finishBottomFrame")
  | st =>
    (miniRustConcE M).trigger (.block tid st) >>= fun
      | some () => threadITree env tid { th' with state := .Enabled }
      | none => StepE.step >>= fun () => TermE.term .Deadlock

/-- Canonical `ITree (machineE M) PEmpty` for thread slot `i` at a scheduling boundary. -/
def slotITree {M : Type} [inst : Memory M] (env : GlobalEnv M) (i : Nat)
    (th : Thread M) (pendOpt : Option (PendingStep M)) : ITree.ITree (machineE M) PEmpty :=
  match pendOpt with
  | none =>
    threadITree env (i : Int) { th with state := .Enabled }
  | some k =>
    StepE.step >>= fun () =>
      embedRaceStep env (i : Int) k >>= postStepCont env (i : Int)

private theorem threadITree_unfold_step {M : Type} [inst : Memory M] (env : GlobalEnv M)
    (tid : ThreadId) (th : Thread M) :
    threadITree env tid th =
      (StepE.step >>= fun () =>
        embedRaceStep env tid (expandNonAtomic (th.stepLang env).run) >>= postStepCont env tid) := by
  conv => lhs; rw [threadITree]
  rfl

/-- Body of `Machine.step` after nondeterministically selecting an enabled thread `active`. -/
def stepActive {M : Type} [inst : Memory M] (self : Machine M) (active : ThreadId) :
    NdResultM inst.Provenance (Machine M) := do
  let self1 : Machine M := { self with active_thread := active }
  let env := self1.toGlobalEnv
  let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
  let pool0 := self1.toSchedulerPool
  let pendOpt ← liftM (SpecList.indexAtM self1.pending active)
  let tr : PendingStep M ← match pendOpt with
    | some k => pure k
    | none => do
      let thread0 ← liftM (SpecList.indexAtM self1.threads active)
      pure (expandNonAtomic (thread0.stepLang env).run)
  let (outcome, shared1, pool1) ← ExceptT.mk (stepUntilYield tr shared0 pool0)
  let (threads', pending') := match outcome with
    | .inl thread1 =>
      (pool1.threads.set pool1.active_thread.toNat thread1,
       pool1.pending.set pool1.active_thread.toNat none)
    | .inr k' =>
      (pool1.threads,
       pool1.pending.set pool1.active_thread.toNat (some k'))
  return {
    prog := env.prog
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
    stderr := env.stderr
  }

/-- Simulation relation at a scheduling boundary (right before `t_curr` fires `StepE.step` for
active thread `cs.curr`). -/
structure MachineRel {M : Type} [inst : Memory M]
    (m : Machine M)
    (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty))
    (shared : SharedMem M)
    (t_curr : ITree.ITree (machineE M) PEmpty) : Prop where
  shared_eq : shared = { mem := m.mem, intptrcast := m.intptrcast }
  locks_eq : cs.locks = m.locks
  pool_len : cs.pool.length = m.threads.length
  pending_len : m.pending.length = m.threads.length
  curr_lt : cs.curr < m.threads.length
  curr_tree : t_curr = slotITree m.toGlobalEnv cs.curr
    (m.threads[cs.curr]'curr_lt) (m.pending[cs.curr]'(by omega))
  slots_ok : ∀ (i : Nat) (hi : i < m.threads.length),
    let th := m.threads[i]'hi
    let pend := m.pending[i]'(by omega)
    let slot := cs.pool[i]'(by omega)
    slot.1 = th.state ∧
    BottomOfStackOnlyAtZero th ∧
    (match pend with
     | none => True
     | some k => th.state = .Enabled ∧ PendingFinishOk k) ∧
    (if i = cs.curr then
       slot.2 = none
     else if th.state = .Terminated then
       slot.2 = none ∧ pend = none
     else
       slot.2 = some (slotITree m.toGlobalEnv i th pend))

/-- Inner simulation relation during `stepUntilYield` for active thread `cs.curr`. -/
structure PoolRel {M : Type} [inst : Memory M]
    (env : GlobalEnv M)
    (pool : SchedulerPool M)
    (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)) : Prop where
  active_eq : pool.active_thread = (cs.curr : Int)
  locks_eq : cs.locks = pool.locks
  pool_len : cs.pool.length = pool.threads.length
  pending_len : pool.pending.length = pool.threads.length
  curr_lt : cs.curr < pool.threads.length
  curr_enabled : (pool.threads[cs.curr]'curr_lt).state = .Enabled
  curr_bos : BottomOfStackOnlyAtZero (pool.threads[cs.curr]'curr_lt)
  slots_ok : ∀ (i : Nat) (hi : i < pool.threads.length), i ≠ cs.curr →
    let th := pool.threads[i]'hi
    let pend := pool.pending[i]'(by omega)
    let slot := cs.pool[i]'(by omega)
    slot.1 = th.state ∧
    BottomOfStackOnlyAtZero th ∧
    (match pend with
     | none => True
     | some k => th.state = .Enabled ∧ PendingFinishOk k) ∧
    (if th.state = .Terminated then
       slot.2 = none ∧ pend = none
     else
       slot.2 = some (slotITree env i th pend))

private theorem threadState_beq_iff' (a b : ThreadState) : (a == b) = true ↔ a = b := by
  cases a with
  | Enabled =>
    cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | BlockedOnJoin x =>
    cases b with
    | BlockedOnJoin y =>
      change (x == y) = true ↔ ThreadState.BlockedOnJoin x = ThreadState.BlockedOnJoin y
      rw [beq_iff_eq]; exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | BlockedOnLock x =>
    cases b with
    | BlockedOnLock y =>
      change (x == y) = true ↔ ThreadState.BlockedOnLock x = ThreadState.BlockedOnLock y
      rw [beq_iff_eq]; exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | Terminated =>
    cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

private theorem machine_step_deadlock_or_active {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {n : Nat} {m : Machine M} {out err : String}
    (hnot : ¬ SafeStepsION (n + 1) (fun s => (Machine.step s).run) TermOk out err (Machine.step m).run) :
    ((∀ (i : Nat) (hi : i < m.threads.length), (m.threads[i]'hi).state ≠ .Enabled) ∧
      ¬ TermOk .Deadlock out err) ∨
    (∃ (active : Nat) (hact : active < m.threads.length),
      (m.threads[active]'hact).state = .Enabled ∧
      ¬ SafeStepsIOTree
          (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
          TermOk out err (stepActive m (active : Int)).run) := by
  by_cases hany : m.threads.any (fun th => th.state == .Enabled)
  · right
    have hstep_eq : (Machine.step m).run =
        Specr.ITree.vis (E := MiniRustSig inst.Provenance)
          (.pick .int (some { start := 0, «end» := SpecList.len m.threads, divisor := 1 })
          (fun id => match SpecList.get? m.threads id with | some th => th.state == .Enabled | none => false))
          (fun active => (stepActive m active.val).run) := by
      unfold Machine.step
      simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [SafeStepsION, hstep_eq] at hnot
    obtain ⟨⟨act, hact_pred⟩, hnot_act⟩ := Classical.not_forall.mp hnot
    dsimp only at hact_pred hnot_act
    cases hget : SpecList.get? m.threads act with
    | none => rw [hget] at hact_pred; cases hact_pred
    | some th =>
      rw [hget] at hact_pred
      have hge0 : 0 ≤ act := by
        unfold SpecList.get? at hget
        by_cases hlt0 : act < 0
        · simp [hlt0] at hget
        · exact Int.not_lt.mp hlt0
      have hnotlt : ¬ act < 0 := Int.not_lt.mpr hge0
      have hget' : m.threads[act.toNat]? = some th := by simpa [SpecList.get?, hnotlt] using hget
      have hlt : act.toNat < m.threads.length := by
        by_cases h : act.toNat < m.threads.length
        · exact h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget'; cases hget'
      have hth_eq : m.threads[act.toNat]'hlt = th := by
        rw [List.getElem?_eq_getElem hlt] at hget'; exact Option.some.inj hget'
      have hen : (m.threads[act.toNat]'hlt).state = .Enabled :=
        hth_eq ▸ (threadState_beq_iff' _ _).mp hact_pred
      have hcast : (act.toNat : Int) = act := Int.toNat_of_nonneg hge0
      refine ⟨act.toNat, hlt, hen, ?_⟩
      rwa [hcast]
  · left
    have hnone : ∀ (i : Nat) (hi : i < m.threads.length), (m.threads[i]'hi).state ≠ .Enabled := by
      intro i hi heq
      apply hany
      rw [List.any_eq_true]
      exact ⟨m.threads[i]'hi, List.getElem_mem hi, (threadState_beq_iff' _ _).mpr heq⟩
    have hstep_eq : (Machine.step m).run = .ret (.error .Deadlock) := by
      unfold Machine.step
      simp only [hany, Bool.not_false, ↓reduceIte]
      rfl
    rw [SafeStepsION, hstep_eq] at hnot
    exact ⟨hnone, hnot⟩

private theorem specTreeMemDualExec_of_not_safeStepsIOTree
    {Prov α σ S : Type} {TermOk : TerminationInfo → String → String → Prop}
    {next : S → String → String → Prop}
    {out err : String} {sh₀ : σ}
    (t : Specr.SpecTree Prov (Except TerminationInfo (α × σ)))
    (hnowr : SpecTreeNoWrite t)
    (k : α → σ → Specr.SpecTree Prov (Except TerminationInfo S))
    (hnot : ¬ SafeStepsIOTree next TermOk out err
      (Specr.ITree.bind t (fun res => Except.casesOn res (fun info => .ret (.error info)) (fun p => k p.1 p.2)))) :
    specTreeMemDualExec sh₀ t fun res sh' =>
      match res with
      | .ok a => ¬ SafeStepsIOTree next TermOk out err (k a sh')
      | .error info => ¬ TermOk info out err := by
  induction t with
  | ret res =>
    cases res with
    | ok pair =>
      rcases pair with ⟨a, sh'⟩
      simpa [specTreeMemDualExec, Specr.ITree.bind] using hnot
    | error info =>
      simpa [specTreeMemDualExec, SafeStepsIOTree, Specr.ITree.bind] using hnot
  | vis q k' ih =>
    cases q with
    | panic _ => trivial
    | write _ _ => exact False.elim hnowr
    | pick dom distr pred =>
      dsimp only [Specr.ITree.bind, SafeStepsIOTree] at hnot
      obtain ⟨x, hx⟩ := Classical.not_forall.mp hnot
      exact ⟨x, ih x (hnowr x) hx⟩
    | predict dom pred =>
      dsimp only [Specr.ITree.bind, SafeStepsIOTree] at hnot
      intro x
      exact ih x (hnowr x) (fun h => hnot ⟨x, h⟩)

private theorem pool_any_blockedOnLock_eq {M : Type} [inst : Memory M]
    {env : GlobalEnv M} {pool : SchedulerPool M}
    {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    (hrel : PoolRel env pool cs) (lockId : LockId) :
    pool.threads.any (fun th => th.state == .BlockedOnLock lockId) =
      cs.pool.any (fun slot => slot.1 == .BlockedOnLock lockId) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨th, hmem, hst⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hi_cs : i < cs.pool.length := by rw [hrel.pool_len]; exact hi
    refine ⟨cs.pool[i]'hi_cs, List.getElem_mem hi_cs, ?_⟩
    by_cases heq : i = cs.curr
    · subst heq
      rw [hrel.curr_enabled] at hst; cases hst
    · rw [(hrel.slots_ok i hi heq).1]; exact hst
  · rintro ⟨slot, hmem, hst⟩
    obtain ⟨i, hi_cs, rfl⟩ := List.getElem_of_mem hmem
    have hi : i < pool.threads.length := by rw [← hrel.pool_len]; exact hi_cs
    refine ⟨pool.threads[i]'hi, List.getElem_mem hi, ?_⟩
    by_cases heq : i = cs.curr
    · subst heq
      rw [cs.curr_is_enabled] at hst; cases hst
    · rw [← (hrel.slots_ok i hi heq).1]; exact hst

private theorem wakeJoinersAux_length' {M : Type} [Memory M] (finished : ThreadId) :
    ∀ (ts : List (Thread M)), (wakeJoinersAux finished ts).length = ts.length
  | [] => rfl
  | t :: ts => by
    unfold wakeJoinersAux
    split <;> simp [wakeJoinersAux_length' finished ts]

private theorem wakeJoinersAux_getElem {M : Type} [Memory M] (finished : ThreadId) :
    ∀ (ts : List (Thread M)) (i : Nat) (hi : i < ts.length),
      (wakeJoinersAux finished ts)[i]'(by rw [wakeJoinersAux_length']; exact hi) =
        if (ts[i]'hi).state == .BlockedOnJoin finished then
          { ts[i]'hi with state := .Enabled }
        else ts[i]'hi
  | [], _, hi => by cases hi
  | t :: _, 0, _ => by
    unfold wakeJoinersAux
    by_cases h : (t.state == .BlockedOnJoin finished) = true <;> simp [h]
  | _ :: ts, i + 1, hi => by
    unfold wakeJoinersAux
    split <;> exact wakeJoinersAux_getElem finished ts i (Nat.lt_of_succ_lt_succ hi)

/-- Full-pool correspondence between a machine state `m` (with every slot parked) and a
`MiniRustConcState` pool list `pool_cs` + `locks_cs`. -/
private structure PoolRelAll {M : Type} [inst : Memory M]
    (m : Machine M) (pool_cs : List (ThreadState × Option (ITree.ITree (machineE M) PEmpty)))
    (locks_cs : List LockState) : Prop where
  locks_eq : locks_cs = m.locks
  pool_len : pool_cs.length = m.threads.length
  pending_len : m.pending.length = m.threads.length
  slots_ok : ∀ (i : Nat) (hi : i < m.threads.length),
    let th := m.threads[i]'hi
    let pend := m.pending[i]'(by rw [pending_len]; exact hi)
    let slot := pool_cs[i]'(by rw [pool_len]; exact hi)
    slot.1 = th.state ∧
    BottomOfStackOnlyAtZero th ∧
    (match pend with
     | none => True
     | some k => th.state = .Enabled ∧ PendingFinishOk k) ∧
    (if th.state = .Terminated then slot.2 = none ∧ pend = none
     else slot.2 = some (slotITree m.toGlobalEnv i th pend))

private theorem poolRelAll_switch {M : Type} [inst : Memory M]
    {m : Machine M} {pool_cs : List (ThreadState × Option (ITree.ITree (machineE M) PEmpty))}
    {locks_cs : List LockState}
    (hrel : PoolRelAll m pool_cs locks_cs)
    {act : Nat} (hact : act < m.threads.length)
    (hact_en : (m.threads[act]'hact).state = .Enabled) :
    ∃ (hact_pool : act < pool_cs.length) (t_next : ITree.ITree (machineE M) PEmpty),
      pool_cs[act]'hact_pool = (.Enabled, some t_next) ∧
      MachineRel m
        { curr := act
          pool := pool_cs.set act (.Enabled, none)
          locks := locks_cs
          curr_in_pool := by simpa [List.length_set] using hact_pool
          curr_is_none := by simp [List.getElem_set_self]
          curr_is_enabled := by simp [List.getElem_set_self] }
        ⟨m.mem, m.intptrcast⟩ t_next := by
  have hact_pool : act < pool_cs.length := by rw [hrel.pool_len]; exact hact
  let t_next := slotITree m.toGlobalEnv act (m.threads[act]'hact)
    (m.pending[act]'(by rw [hrel.pending_len]; exact hact))
  have hs := hrel.slots_ok act hact
  have hnt : (m.threads[act]'hact).state ≠ .Terminated := by rw [hact_en]; decide
  have hslot2 := hs.2.2.2
  simp only [hnt, ↓reduceIte] at hslot2
  have hget : pool_cs[act]'hact_pool = (.Enabled, some t_next) :=
    Prod.ext (hs.1.trans hact_en) hslot2
  refine ⟨hact_pool, t_next, hget, ?_⟩
  refine {
    shared_eq := rfl
    locks_eq := hrel.locks_eq
    pool_len := by simp [hrel.pool_len]
    pending_len := hrel.pending_len
    curr_lt := hact
    curr_tree := rfl
    slots_ok := fun i hi => ?_
  }
  by_cases hia : i = act
  · subst hia
    exact ⟨by simp [hact_en], hs.2.1, hs.2.2.1, by simp⟩
  · have hsi := hrel.slots_ok i hi
    simp only [hia, ↓reduceIte, List.getElem_set_ne (Ne.symm hia)]
    exact hsi

private theorem poolRel_of_machineRel {M : Type} [inst : Memory M]
    {m : Machine M} {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    {sh : SharedMem M} {t_curr : ITree.ITree (machineE M) PEmpty}
    (hrel : MachineRel m cs sh t_curr) :
    PoolRel m.toGlobalEnv ({ m with active_thread := (cs.curr : Int) } : Machine M).toSchedulerPool cs := by
  have hcur := hrel.slots_ok cs.curr hrel.curr_lt
  have hcur_en : (m.threads[cs.curr]'hrel.curr_lt).state = .Enabled := by
    rw [← hcur.1]; exact cs.curr_is_enabled
  refine {
    active_eq := rfl
    locks_eq := hrel.locks_eq
    pool_len := hrel.pool_len
    pending_len := hrel.pending_len
    curr_lt := hrel.curr_lt
    curr_enabled := hcur_en
    curr_bos := hcur.2.1
    slots_ok := fun i hi hne => ?_
  }
  have hs := hrel.slots_ok i hi
  simp only [hne, ↓reduceIte] at hs
  exact hs

/-- Build the next machine state from `(outcome, sh, pool)` matching `Machine.step`. -/
private def mkNextMachine {M : Type} [inst : Memory M] (env : GlobalEnv M)
    (outcome : Thread M ⊕ PendingStep M) (sh : SharedMem M) (pool : SchedulerPool M) : Machine M :=
  let (threads', pending') := match outcome with
    | .inl thread1 =>
      (pool.threads.set pool.active_thread.toNat thread1,
       pool.pending.set pool.active_thread.toNat none)
    | .inr k' =>
      (pool.threads,
       pool.pending.set pool.active_thread.toNat (some k'))
  { prog := env.prog
    mem := sh.mem
    intptrcast := sh.intptrcast
    threads := threads'
    pending := pending'
    active_thread := pool.active_thread
    locks := pool.locks
    global_ptrs := env.global_ptrs
    fn_ptrs := env.fn_ptrs
    vtable_ptrs := env.vtable_ptrs
    stdout := env.stdout
    stderr := env.stderr }

private theorem embedRaceStep_vis_bind {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId)
    (q : (RaceLangSig M).Req) (k : (RaceLangSig M).Resp q → PendingStep M)
    (g : Thread M → ITree.ITree (machineE M) PEmpty) :
    embedRaceStep env tid (.vis q k) >>= g =
      triggerRaceLangStep tid (threadITree env) q >>= fun r =>
        embedRaceStep env tid (k r) >>= g := by
  simp only [embedRaceStep, embedRaceStepWith, embedResultITree]
  exact LawfulMonad.bind_assoc _ _ _

private theorem exec_bind_assoc {M α β : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : MachineState M} {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    {x : ITree.ITree (machineE M) α} {f : α → ITree.ITree (machineE M) β}
    {g : β → ITree.ITree (machineE M) PEmpty}
    (h : ITree.Exec.exec (machineEH M TermOk) (x >>= fun a => f a >>= g) st p) :
    ITree.Exec.exec (machineEH M TermOk) ((x >>= f) >>= g) st p := by
  rwa [LawfulMonad.bind_assoc]

private theorem exec_pure_bind {M α : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : MachineState M} {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    {a : α} {k : α → ITree.ITree (machineE M) PEmpty}
    (h : ITree.Exec.exec (machineEH M TermOk) (k a) st p) :
    ITree.Exec.exec (machineEH M TermOk) (Pure.pure a >>= k) st p := by
  rwa [pure_bind]

private theorem exec_term_bind {M α : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)}
    {st : ULift Nat × ULift Nat} {out err : String} {sh : SharedMem M}
    {info : TerminationInfo} {k : α → ITree.ITree (machineE M) PEmpty}
    {p : ITree.ITree (machineE M) PEmpty → MachineState M → Prop}
    (hnot : ¬ TermOk info out err) :
    ITree.Exec.exec (machineEH M TermOk) (TermE.term info >>= k) ((cs, st, (out, err)), sh) p := by
  rw [TermE.term_bind]; exact exec_machine_term hnot

private theorem stepUntilYield_conc {M : Type} [inst : Memory M]
    (cq : ConcReq M) (k : (ConcSig M).Resp cq → PendingStep M)
    (sh : SharedMem M) (pool : SchedulerPool M) :
    stepUntilYield (.vis (E := RaceLangSig M) (.inl (.inr (.base cq))) k) sh pool =
      Specr.ITree.bind (pool.handleConcReq cq).run fun
        | .ok (resp, pool') => stepUntilYield (k resp) sh pool'
        | .error info => .ret (.error info) := by
  rw [stepUntilYield.eq_def]; dsimp only [Bind.bind]; rfl

private theorem stepUntilYield_raceMemCast {M : Type} [inst : Memory M]
    (rq : (RaceMemCastSig M).Req) (k : (RaceMemCastSig M).Resp rq → PendingStep M)
    (sh : SharedMem M) (pool : SchedulerPool M) :
    stepUntilYield (.vis (E := RaceLangSig M) (.inr rq) k) sh pool =
      Specr.ITree.bind (sh.handleRaceMemCastReq rq).run fun
        | .ok (resp, sh') => stepUntilYield (k resp) sh' pool
        | .error info => .ret (.error info) := by
  rw [stepUntilYield.eq_def]; dsimp only [Bind.bind]; rfl

private theorem exec_stepUntilYield_conc {M : Type} [inst : Memory M]
    (TermOk : TerminationInfo → String → String → Prop)
    (env : GlobalEnv M) (n : Nat)
    (ih_next : ∀ (n' steps : Nat) (m' : Machine M) (out' err' : String)
      (cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)) (sh' : SharedMem M)
      (t_next : ITree.ITree (machineE M) PEmpty),
      n' < n →
      MachineRel m' cs' sh' t_next →
      ¬ SafeStepsIOTree
          (fun m'' out'' err'' => SafeStepsION n' (fun s => (Machine.step s).run) TermOk out'' err'' (Machine.step m'').run)
          TermOk out' err' (stepActive m' (cs'.curr : Int)).run →
      ITree.Exec.exec (machineEH M TermOk) t_next
        ((cs', ((ULift.up steps, ULift.up (n' + 1)), (out', err'))), sh')
        (fun _ _ => False))
    (cq : ConcReq M) (k : (ConcSig M).Resp cq → PendingStep M)
    (ih : ∀ (a : (ConcSig M).Resp cq), PendingFinishOk (k a) →
      ∀ (steps : Nat) (out err : String) (sh : SharedMem M) (pool : SchedulerPool M)
        (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)),
        PoolRel env pool cs →
        ¬ SafeStepsIOTree
            (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
            TermOk out err
            ((ExceptT.mk (stepUntilYield (k a) sh pool) >>= fun (outcome, sh1, pool1) =>
              Pure.pure (mkNextMachine env outcome sh1 pool1)).run) →
        ITree.Exec.exec (machineEH M TermOk)
          (embedRaceStep env (cs.curr : Int) (k a) >>= postStepCont env (cs.curr : Int))
          ((cs, ((ULift.up steps, ULift.up n), (out, err))), sh)
          (fun _ _ => False))
    (hfin : PendingFinishOk (.vis (E := RaceLangSig M) (.inl (.inr (.base cq))) k))
    (steps : Nat) (out err : String) (sh : SharedMem M) (pool : SchedulerPool M)
    (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty))
    (hrel : PoolRel env pool cs)
    (hnot : ¬ SafeStepsIOTree
        (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
        TermOk out err
        ((ExceptT.mk (stepUntilYield (.vis (E := RaceLangSig M) (.inl (.inr (.base cq))) k) sh pool) >>=
          fun (outcome, sh1, pool1) => Pure.pure (mkNextMachine env outcome sh1 pool1)).run)) :
    ITree.Exec.exec (machineEH M TermOk)
      (triggerRaceConcE (cs.curr : Int) (threadITree env) (.base cq) >>= fun r =>
        embedRaceStep env (cs.curr : Int) (k r) >>= postStepCont env (cs.curr : Int))
      ((cs, ((ULift.up steps, ULift.up n), (out, err))), sh)
      (fun _ _ => False) := by
  rw [stepUntilYield_conc] at hnot
  cases cq with
  | spawn initFrame =>
    dsimp only [triggerRaceConcE]
    apply exec_bind_assoc
    apply exec_machine_conc
    refine ⟨rfl, ?_⟩
    apply exec_pure_bind
    let newTid : ThreadId := (cs.pool.length : Int)
    let child : Thread M := { stack := [initFrame], state := .Enabled, unwind_payloads := [] }
    let pool' : SchedulerPool M :=
      { pool with threads := SpecList.push pool.threads child, pending := SpecList.push pool.pending none }
    let cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty) := {
      curr := cs.curr
      pool := cs.pool ++ [(.Enabled, some ((threadITree env newTid child >>= nofun) >>=
        fun r => embedRaceStep env (cs.curr : Int) (k r) >>= postStepCont env (cs.curr : Int)))]
      locks := cs.locks
      curr_in_pool := by have := cs.curr_in_pool; simp; omega
      curr_is_none := by rw [List.getElem_append_left cs.curr_in_pool]; exact cs.curr_is_none
      curr_is_enabled := by rw [List.getElem_append_left cs.curr_in_pool]; exact cs.curr_is_enabled
    }
    have hrel' : PoolRel env pool' cs' := by
      refine {
        active_eq := hrel.active_eq
        locks_eq := hrel.locks_eq
        pool_len := by simp [cs', pool', SpecList.push, hrel.pool_len]
        pending_len := by simp [pool', SpecList.push, hrel.pending_len]
        curr_lt := by dsimp only [cs', pool', SpecList.push]; simp; have := hrel.curr_lt; omega
        curr_enabled := by
          dsimp only [cs', pool', SpecList.push]
          rw [List.getElem_append_left hrel.curr_lt]; exact hrel.curr_enabled
        curr_bos := by
          dsimp only [cs', pool', SpecList.push]
          rw [List.getElem_append_left hrel.curr_lt]; exact hrel.curr_bos
        slots_ok := fun i hi hne => ?_
      }
      by_cases hlt : i < pool.threads.length
      · have hs := hrel.slots_ok i hlt hne
        have hlt_p : i < pool.pending.length := by rw [hrel.pending_len]; exact hlt
        have hlt_c : i < cs.pool.length := by rw [hrel.pool_len]; exact hlt
        simp only [pool', cs', SpecList.push, List.getElem_append_left hlt,
          List.getElem_append_left hlt_p, List.getElem_append_left hlt_c]
        exact hs
      · have heq : i = pool.threads.length := by
          simp only [pool', SpecList.push, List.length_append, List.length_singleton] at hi; omega
        subst heq
        have hlen_p : pool.threads.length = pool.pending.length := hrel.pending_len.symm
        have hlen_c : pool.threads.length = cs.pool.length := hrel.pool_len.symm
        have hget_th : pool'.threads[pool.threads.length]'(by simp [pool', SpecList.push]) = child := by
          simp [pool', SpecList.push]
        have hget_p : pool'.pending[pool.threads.length]'(by simp [pool', SpecList.push, hrel.pending_len]) = none := by
          simp only [pool', SpecList.push]; simp [hlen_p]
        have hget_c : cs'.pool[pool.threads.length]'(by simp [cs', hrel.pool_len]) =
            (.Enabled, some ((threadITree env newTid child >>= nofun) >>=
              fun r => embedRaceStep env (cs.curr : Int) (k r) >>= postStepCont env (cs.curr : Int))) := by
          simp only [cs']; simp [hlen_c]
        simp only [hget_th, hget_p, hget_c]
        refine ⟨rfl, bottomOfStackOnlyAtZero_singleton initFrame .Enabled [], trivial, ?_⟩
        have hnt_ch : child.state ≠ .Terminated := fun h => by cases h
        simp only [hnt_ch, ↓reduceIte, slotITree]
        congr 1
        rw [LawfulMonad.bind_assoc, itree_pempty_bind_self]
        rw [show newTid = (pool.threads.length : Int) by simp [newTid, hrel.pool_len]]
    have htid_eq : newTid = SpecList.len pool.threads := by
      simp [newTid, SpecList.len, hrel.pool_len]
    have hnot' : ¬ SafeStepsIOTree
        (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
        TermOk out err
        ((ExceptT.mk (stepUntilYield (k newTid) sh pool') >>= fun (outcome, sh1, pool1) =>
          Pure.pure (mkNextMachine env outcome sh1 pool1)).run) := by
      rw [htid_eq]
      exact hnot
    exact ih newTid (hfin newTid) steps out err sh pool' cs' hrel' hnot'

  | join target =>
    dsimp only [triggerRaceConcE]
    apply exec_bind_assoc
    apply exec_machine_conc
    refine ⟨rfl, ?_⟩
    have hspec_eq : SpecList.get? cs.pool target =
        (SpecList.get? pool.threads target).map (fun th => (th.state,
          if target.toNat = cs.curr then none
          else if th.state = .Terminated then none
          else some (slotITree env target.toNat th (pool.pending[target.toNat]? |>.getD none)))) := by
      unfold SpecList.get?
      by_cases hlt0 : target < 0
      · simp [hlt0]
      · simp only [hlt0, ↓reduceIte]
        by_cases hlt : target.toNat < pool.threads.length
        · have hlt_c : target.toNat < cs.pool.length := by rw [hrel.pool_len]; exact hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt_c]
          simp only [Option.map_some, Option.some.injEq]
          by_cases hcur : target.toNat = cs.curr
          · simp only [hcur, ↓reduceIte]
            apply Prod.ext
            · rw [cs.curr_is_enabled, hrel.curr_enabled]
            · exact cs.curr_is_none
          · simp only [hcur, ↓reduceIte]
            have hs := hrel.slots_ok target.toNat hlt hcur
            have hlt_p : target.toNat < pool.pending.length := by rw [hrel.pending_len]; exact hlt
            rw [List.getElem?_eq_getElem hlt_p, Option.getD_some]
            apply Prod.ext
            · exact hs.1
            · split
              · rename_i ht; simp only [ht, ↓reduceIte] at hs; exact hs.2.2.2.1
              · rename_i hnt; simp only [hnt, ↓reduceIte] at hs; exact hs.2.2.2
        · have hge_c : cs.pool.length ≤ target.toNat := by rw [hrel.pool_len]; omega
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none hge_c]
          rfl
    cases hget : SpecList.get? pool.threads target with
    | none =>
      rw [hspec_eq, hget]; dsimp only [Option.map_none]
      apply exec_term_bind
      have hconc : (pool.handleConcReq (.join target)).run =
          .ret (.error (.Ub "`Join` intrinsic: join non existing thread")) := by
        unfold SchedulerPool.handleConcReq; simp [hget, MiniRust.throwUb, throw, throwThe, MonadExceptOf.throw]; rfl
      rw [hconc] at hnot
      simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
    | some th =>
      rw [hspec_eq, hget]; dsimp only [Option.map_some]
      cases hst : th.state with
      | Terminated =>
        apply exec_pure_bind
        have hconc : (pool.handleConcReq (.join target)).run = .ret (.ok (true, pool)) := by
          unfold SchedulerPool.handleConcReq; simp [hget, hst]; rfl
        rw [hconc] at hnot
        exact ih true (hfin true) steps out err sh pool cs hrel hnot
      | Enabled | BlockedOnJoin _ | BlockedOnLock _ =>
        all_goals
          apply exec_pure_bind
          have hconc : (pool.handleConcReq (.join target)).run = .ret (.ok (false, pool)) := by
            unfold SchedulerPool.handleConcReq; simp [hget, hst]; rfl
          rw [hconc] at hnot
          exact ih false (hfin false) steps out err sh pool cs hrel hnot

  | lockCreate =>
    dsimp only [triggerRaceConcE]
    apply exec_machine_conc
    refine ⟨rfl, ?_⟩
    let lid : LockId := (cs.locks.length : Int)
    let pool' : SchedulerPool M := { pool with locks := SpecList.push pool.locks .Unlocked }
    let cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty) :=
      { cs with locks := cs.locks ++ [.Unlocked] }
    have hrel' : PoolRel env pool' cs' := {
      active_eq := hrel.active_eq
      locks_eq := by simp [cs', pool', SpecList.push, hrel.locks_eq]
      pool_len := hrel.pool_len
      pending_len := hrel.pending_len
      curr_lt := hrel.curr_lt
      curr_enabled := hrel.curr_enabled
      curr_bos := hrel.curr_bos
      slots_ok := hrel.slots_ok
    }
    have hlid_eq : lid = SpecList.len pool.locks := by
      simp [lid, SpecList.len, hrel.locks_eq]
    have hnot' : ¬ SafeStepsIOTree
        (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
        TermOk out err
        ((ExceptT.mk (stepUntilYield (k lid) sh pool') >>= fun (outcome, sh1, pool1) =>
          Pure.pure (mkNextMachine env outcome sh1 pool1)).run) := by
      rw [hlid_eq]; exact hnot
    exact ih lid (hfin lid) steps out err sh pool' cs' hrel' hnot'

  | lockAcquire lockId =>
    dsimp only [triggerRaceConcE]
    apply exec_bind_assoc
    apply exec_machine_conc
    refine ⟨rfl, ?_⟩
    rw [hrel.locks_eq]
    cases hget : SpecList.get? pool.locks lockId with
    | none =>
      apply exec_term_bind
      have hconc : (pool.handleConcReq (.lockAcquire lockId)).run =
          .ret (.error (.Ub "acquiring non-existing lock")) := by
        unfold SchedulerPool.handleConcReq; simp [hget, MiniRust.throwUb, throw, throwThe, MonadExceptOf.throw]; rfl
      rw [hconc] at hnot
      simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
    | some lk =>
      cases lk with
      | Unlocked =>
        apply exec_pure_bind
        have hge0 : 0 ≤ lockId := by
          unfold SpecList.get? at hget
          by_cases hlt0 : lockId < 0
          · simp [hlt0] at hget
          · exact Int.not_lt.mp hlt0
        have hnotlt : ¬ lockId < 0 := Int.not_lt.mpr hge0
        have hget' : pool.locks[lockId.toNat]? = some .Unlocked := by
          simpa [SpecList.get?, hnotlt] using hget
        have hmut : SpecList.mutateAtM (m := PanicM) pool.locks lockId
            (fun _ => pure ((), LockState.LockedBy pool.active_thread)) =
            .ret ((), pool.locks.set lockId.toNat (.LockedBy pool.active_thread)) := by
          unfold SpecList.mutateAtM SpecList.indexAtM assertM
          have hge' : lockId ≥ 0 := hge0
          simp only [hge', _root_.decide_true, hget']
          rfl
        let pool' : SchedulerPool M :=
          { pool with locks := pool.locks.set lockId.toNat (.LockedBy (cs.curr : Int)) }
        let cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty) :=
          { cs with locks := pool.locks.set lockId.toNat (.LockedBy (cs.curr : Int)) }
        have hrel' : PoolRel env pool' cs' := {
          active_eq := hrel.active_eq
          locks_eq := rfl
          pool_len := hrel.pool_len
          pending_len := hrel.pending_len
          curr_lt := hrel.curr_lt
          curr_enabled := hrel.curr_enabled
          curr_bos := hrel.curr_bos
          slots_ok := hrel.slots_ok
        }
        have hconc : (pool.handleConcReq (.lockAcquire lockId)).run = .ret (.ok (true, pool')) := by
          unfold SchedulerPool.handleConcReq
          dsimp only
          rw [hget]
          dsimp only
          have hlift : (liftM (SpecList.mutateAtM (m := PanicM) pool.locks lockId
              (fun _ => pure ((), LockState.LockedBy pool.active_thread))) :
              NdResultM inst.Provenance (Unit × SpecList LockState)) =
              pure ((), pool.locks.set lockId.toNat (.LockedBy pool.active_thread)) := by
            change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok _)) = _
            rw [hmut]; rfl
          rw [hlift, pure_bind]
          simp only [hrel.active_eq, pool']; rfl
        rw [hconc] at hnot
        exact ih true (hfin true) steps out err sh pool' cs' hrel' hnot
      | LockedBy _ =>
        apply exec_pure_bind
        have hconc : (pool.handleConcReq (.lockAcquire lockId)).run = .ret (.ok (false, pool)) := by
          unfold SchedulerPool.handleConcReq; simp [hget]; rfl
        rw [hconc] at hnot
        exact ih false (hfin false) steps out err sh pool cs hrel hnot

  | lockRelease lockId =>
    dsimp only [triggerRaceConcE]
    apply exec_bind_assoc
    apply exec_machine_conc
    refine ⟨rfl, ?_⟩
    rw [hrel.locks_eq]
    cases hget : SpecList.get? pool.locks lockId with
    | none =>
      apply exec_term_bind
      have hconc : (pool.handleConcReq (.lockRelease lockId)).run =
          .ret (.error (.Ub "releasing non-existing lock")) := by
        unfold SchedulerPool.handleConcReq; simp [hget, MiniRust.throwUb, throw, throwThe, MonadExceptOf.throw]; rfl
      rw [hconc] at hnot
      simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
    | some lk =>
      cases lk with
      | Unlocked =>
        apply exec_term_bind
        have hconc : (pool.handleConcReq (.lockRelease lockId)).run =
            .ret (.error (.Ub "releasing non-acquired lock")) := by
          unfold SchedulerPool.handleConcReq; simp [hget, MiniRust.throwUb, throw, throwThe, MonadExceptOf.throw]; rfl
        rw [hconc] at hnot
        simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
          ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
      | LockedBy owner =>
        by_cases hne : (owner != (cs.curr : Int)) = true
        · simp only [hne, ↓reduceIte]
          apply exec_term_bind
          have hne' : (owner != pool.active_thread) = true := hrel.active_eq ▸ hne
          have hconc : (pool.handleConcReq (.lockRelease lockId)).run =
              .ret (.error (.Ub "releasing non-acquired lock")) := by
            unfold SchedulerPool.handleConcReq
            simp [hget, hne', MiniRust.throwUb, throw, throwThe, MonadExceptOf.throw]; rfl
          rw [hconc] at hnot
          simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
            ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hne_p : (owner != pool.active_thread) = false := by
            rw [hrel.active_eq]; exact Bool.eq_false_iff.mpr hne
          have hge0 : 0 ≤ lockId := by
            unfold SpecList.get? at hget
            by_cases hlt0 : lockId < 0
            · simp [hlt0] at hget
            · exact Int.not_lt.mp hlt0
          have hnotlt : ¬ lockId < 0 := Int.not_lt.mpr hge0
          have hget_lk' : pool.locks[lockId.toNat]? = some (.LockedBy owner) := by
            simpa [SpecList.get?, hnotlt] using hget
          rw [← pool_any_blockedOnLock_eq hrel lockId]
          by_cases hany : (pool.threads.any (fun th => th.state == .BlockedOnLock lockId)) = true
          · simp only [hany, ↓reduceIte]
            let bodyFn : Int → NdResultM inst.Provenance (Unit × SchedulerPool M) := fun acqId => do
              let ((), threads') ← liftM (SpecList.mutateAtM (m := PanicM) pool.threads acqId fun th =>
                pure ((), { th with state := .Enabled }))
              let ((), locks') ← liftM (SpecList.mutateAtM (m := PanicM) pool.locks lockId fun _ =>
                pure ((), LockState.LockedBy acqId))
              return ((), { pool with threads := threads', locks := locks' })
            have hconc_vis : (pool.handleConcReq (.lockRelease lockId)).run =
                Specr.ITree.vis (E := MiniRustSig inst.Provenance)
                  (.pick .int (some { start := 0, «end» := SpecList.len pool.threads, divisor := 1 })
                    (fun id => match SpecList.get? pool.threads id with | some th => th.state == .BlockedOnLock lockId | none => false))
                  (fun acq => (bodyFn acq.val).run) := by
              unfold SchedulerPool.handleConcReq
              simp only [hget, hne_p, Bool.false_eq_true, ↓reduceIte, hany]
              rfl
            rw [hconc_vis] at hnot
            dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Specr.ITree.bind, SafeStepsIOTree] at hnot
            obtain ⟨⟨acqId, hacq_pred⟩, hnot_acq⟩ := Classical.not_forall.mp hnot
            dsimp only at hacq_pred hnot_acq
            cases hget_th : SpecList.get? pool.threads acqId with
            | none => rw [hget_th] at hacq_pred; cases hacq_pred
            | some th_a =>
              rw [hget_th] at hacq_pred
              have hacq_ge0 : 0 ≤ acqId := by
                unfold SpecList.get? at hget_th
                by_cases hlt0 : acqId < 0
                · simp [hlt0] at hget_th
                · exact Int.not_lt.mp hlt0
              have hnotlt_a : ¬ acqId < 0 := Int.not_lt.mpr hacq_ge0
              have hget_th' : pool.threads[acqId.toNat]? = some th_a := by
                simpa [SpecList.get?, hnotlt_a] using hget_th
              have hacq_lt : acqId.toNat < pool.threads.length := by
                by_cases h : acqId.toNat < pool.threads.length
                · exact h
                · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget_th'; cases hget_th'
              have hth_eq : pool.threads[acqId.toNat]'hacq_lt = th_a := by
                rw [List.getElem?_eq_getElem hacq_lt] at hget_th'; exact Option.some.inj hget_th'
              have hblk_th : (pool.threads[acqId.toNat]'hacq_lt).state = .BlockedOnLock lockId :=
                hth_eq ▸ (threadState_beq_iff' _ _).mp hacq_pred
              have hacq_ne_cur : acqId.toNat ≠ cs.curr := by
                intro heq
                have h1 : (pool.threads[cs.curr]'hrel.curr_lt).state = .BlockedOnLock lockId := by
                  simpa [heq] using hblk_th
                rw [hrel.curr_enabled] at h1; cases h1
              have hacq_cs : acqId.toNat < cs.pool.length := by rw [hrel.pool_len]; exact hacq_lt
              have hblk_cs : (cs.pool[acqId.toNat]'hacq_cs).1 = .BlockedOnLock lockId := by
                rw [(hrel.slots_ok acqId.toNat hacq_lt hacq_ne_cur).1]; exact hblk_th
              have hcast_a : (acqId.toNat : Int) = acqId := Int.toNat_of_nonneg hacq_ge0
              refine ⟨acqId.toNat, hacq_cs, hblk_cs, ?_⟩
              apply exec_pure_bind
              let pool' : SchedulerPool M := {
                pool with
                threads := pool.threads.set acqId.toNat { th_a with state := .Enabled }
                locks := pool.locks.set lockId.toNat (.LockedBy acqId)
              }
              let cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty) := {
                curr := cs.curr
                pool := cs.pool.set acqId.toNat (.Enabled, (cs.pool[acqId.toNat]'hacq_cs).2)
                locks := pool.locks.set lockId.toNat (.LockedBy (acqId.toNat : Int))
                curr_in_pool := by simpa [List.length_set] using cs.curr_in_pool
                curr_is_none := by rw [List.getElem_set_ne hacq_ne_cur]; exact cs.curr_is_none
                curr_is_enabled := by rw [List.getElem_set_ne hacq_ne_cur]; exact cs.curr_is_enabled
              }
              have hrel' : PoolRel env pool' cs' := by
                refine {
                  active_eq := hrel.active_eq
                  locks_eq := by simp [cs', pool', hcast_a]
                  pool_len := by simp [cs', pool', hrel.pool_len]
                  pending_len := by simp [pool', hrel.pending_len]
                  curr_lt := by simp [cs', pool', hrel.curr_lt]
                  curr_enabled := by
                    simp [cs', pool', List.getElem_set_ne hacq_ne_cur, hrel.curr_enabled]
                  curr_bos := by
                    simp [cs', pool', List.getElem_set_ne hacq_ne_cur, hrel.curr_bos]
                  slots_ok := fun i hi hne => ?_
                }
                have hi_orig : i < pool.threads.length := by simpa [pool'] using hi
                by_cases hia : i = acqId.toNat
                · subst hia
                  have hs := hrel.slots_ok acqId.toNat hi_orig hne
                  have hpend_lt : acqId.toNat < pool.pending.length := by rw [hrel.pending_len]; exact hi_orig
                  have hpend_none : pool.pending[acqId.toNat]'hpend_lt = none := by
                    have h1 := hs.2.2.1
                    cases hpe : pool.pending[acqId.toNat]'hpend_lt with
                    | none => rfl
                    | some kp =>
                      rw [hpe] at h1
                      rw [hblk_th] at h1; cases h1.1
                  have hnt_old : (pool.threads[acqId.toNat]'hi_orig).state ≠ .Terminated := by
                    rw [hblk_th]; intro h; cases h
                  have hslot2 := hs.2.2.2
                  simp only [hnt_old, ↓reduceIte] at hslot2
                  refine ⟨by simp [cs', pool'],
                    by simp only [pool', List.getElem_set_self]
                       exact bottomOfStackOnlyAtZero_with_state (hth_eq ▸ hs.2.1) .Enabled,
                    by simp [pool', hpend_none], ?_⟩
                  have hnt_new : ({ th_a with state := .Enabled } : Thread M).state ≠ .Terminated :=
                    fun h => by cases h
                  simp only [pool', cs', List.getElem_set_self, hnt_new, ↓reduceIte, hslot2,
                    hpend_none, slotITree]
                  congr 1; congr 1
                  rw [← hth_eq]
                · have hne_a : acqId.toNat ≠ i := Ne.symm hia
                  simp only [pool', cs', List.getElem_set_ne hne_a]
                  exact hrel.slots_ok i hi_orig hne
              have hmut_th : SpecList.mutateAtM (m := PanicM) pool.threads acqId
                  (fun th => pure ((), { th with state := .Enabled })) =
                  .ret ((), pool.threads.set acqId.toNat { th_a with state := .Enabled }) := by
                unfold SpecList.mutateAtM SpecList.indexAtM assertM
                have hge' : acqId ≥ 0 := hacq_ge0
                simp only [hge', _root_.decide_true, hget_th']
                rfl
              have hmut_lk : SpecList.mutateAtM (m := PanicM) pool.locks lockId
                  (fun _ => pure ((), LockState.LockedBy acqId)) =
                  .ret ((), pool.locks.set lockId.toNat (.LockedBy acqId)) := by
                unfold SpecList.mutateAtM SpecList.indexAtM assertM
                have hge' : lockId ≥ 0 := hge0
                simp only [hge', _root_.decide_true, hget_lk']
                rfl
              have hbody : (bodyFn acqId).run = .ret (.ok ((), pool')) := by
                dsimp only [bodyFn]
                have h1 : (liftM (SpecList.mutateAtM (m := PanicM) pool.threads acqId fun th =>
                    pure ((), { th with state := .Enabled })) :
                    NdResultM inst.Provenance (Unit × SpecList (Thread M))) =
                    pure ((), pool.threads.set acqId.toNat { th_a with state := .Enabled }) := by
                  change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok _)) = _
                  rw [hmut_th]; rfl
                have h2 : (liftM (SpecList.mutateAtM (m := PanicM) pool.locks lockId fun _ =>
                    pure ((), LockState.LockedBy acqId)) :
                    NdResultM inst.Provenance (Unit × SpecList LockState)) =
                    pure ((), pool.locks.set lockId.toNat (.LockedBy acqId)) := by
                  change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok _)) = _
                  rw [hmut_lk]; rfl
                rw [h1, pure_bind]; dsimp only; rw [h2, pure_bind]; rfl
              dsimp only [ExceptT.run] at hbody
              rw [hbody] at hnot_acq
              exact ih () (hfin ()) steps out err sh pool' cs' hrel' hnot_acq
          · simp only [hany, Bool.false_eq_true, ↓reduceIte]
            apply exec_pure_bind
            have hmut_lk : SpecList.mutateAtM (m := PanicM) pool.locks lockId
                (fun _ => pure ((), LockState.Unlocked)) =
                .ret ((), pool.locks.set lockId.toNat .Unlocked) := by
              unfold SpecList.mutateAtM SpecList.indexAtM assertM
              have hge' : lockId ≥ 0 := hge0
              simp only [hge', _root_.decide_true, hget_lk']
              rfl
            let pool' : SchedulerPool M := { pool with locks := pool.locks.set lockId.toNat .Unlocked }
            let cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty) :=
              { cs with locks := pool.locks.set lockId.toNat .Unlocked }
            have hrel' : PoolRel env pool' cs' := {
              active_eq := hrel.active_eq
              locks_eq := rfl
              pool_len := hrel.pool_len
              pending_len := hrel.pending_len
              curr_lt := hrel.curr_lt
              curr_enabled := hrel.curr_enabled
              curr_bos := hrel.curr_bos
              slots_ok := hrel.slots_ok
            }
            have hconc : (pool.handleConcReq (.lockRelease lockId)).run = .ret (.ok ((), pool')) := by
              unfold SchedulerPool.handleConcReq
              simp only [hget, hne_p, Bool.false_eq_true, ↓reduceIte, hany]
              have h2 : (liftM (SpecList.mutateAtM (m := PanicM) pool.locks lockId fun _ =>
                  pure ((), LockState.Unlocked)) :
                  NdResultM inst.Provenance (Unit × SpecList LockState)) =
                  pure ((), pool.locks.set lockId.toNat .Unlocked) := by
                change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok _)) = _
                rw [hmut_lk]; rfl
              rw [h2, pure_bind]; rfl
            rw [hconc] at hnot
            exact ih () (hfin ()) steps out err sh pool' cs' hrel' hnot

  | finishBottomFrame =>
    rcases hfin with ⟨th_term, hk_term, hterm_st, hterm_bos⟩
    dsimp only [triggerRaceConcE]
    apply exec_bind_assoc
    apply exec_machine_conc
    refine ⟨rfl, ?_⟩
    by_cases hz : ((cs.curr : Int) == 0) = true
    · simp only [hz, ↓reduceIte]
      apply exec_term_bind
      have hz_p : (pool.active_thread == 0) = true := hrel.active_eq ▸ hz
      have hconc : (pool.handleConcReq .finishBottomFrame).run =
          .ret (.error (.Ub "the start function must not return")) := by
        unfold SchedulerPool.handleConcReq
        simp [hz_p, MiniRust.throwUb, throw, throwThe, MonadExceptOf.throw]; rfl
      rw [hconc] at hnot
      simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hz_cur : ((cs.curr : Int) == 0) = false := Bool.eq_false_iff.mpr hz
      let pool_w : SchedulerPool M := { pool with threads := wakeJoinersAux (cs.curr : Int) pool.threads }
      let m' := mkNextMachine env (.inl th_term) sh pool_w
      have hm'_not : ¬ SafeStepsION n (fun s => (Machine.step s).run) TermOk out err
          (Machine.step m').run := by
        have hconc : (pool.handleConcReq .finishBottomFrame).run = .ret (.ok ((), pool_w)) := by
          unfold SchedulerPool.handleConcReq
          simp only [hrel.active_eq, hz_cur, Bool.false_eq_true, ↓reduceIte, pool_w]; rfl
        rw [hconc] at hnot
        simp only [Specr.ITree.bind, hk_term, stepUntilYield] at hnot
        simpa [SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
          ExceptT.run, Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind, m'] using hnot
      cases n with
      | zero => exact absurd trivial hm'_not
      | succ n' =>
        have hact_nat : pool_w.active_thread.toNat = cs.curr := by
          dsimp only [pool_w]; rw [hrel.active_eq]; exact Int.toNat_natCast cs.curr
        have hm'_env : m'.toGlobalEnv = env := rfl
        have hm'_threads : m'.threads = (wakeJoinersAux (cs.curr : Int) pool.threads).set cs.curr th_term := by
          simp [m', mkNextMachine, pool_w, hact_nat]
        have hm'_pending : m'.pending = pool.pending.set cs.curr none := by
          simp [m', mkNextMachine, pool_w, hact_nat]
        let pool1 := cs.pool.set cs.curr (.Terminated, none)
        let pool_wake := wakeJoinersPool (cs.curr : Int) pool1
        have hrel_all : PoolRelAll m' pool_wake cs.locks := by
          refine {
            locks_eq := hrel.locks_eq
            pool_len := by simp [pool_wake, pool1, hm'_threads, wakeJoinersAux_length', hrel.pool_len]
            pending_len := by simp [hm'_pending, hm'_threads, wakeJoinersAux_length', hrel.pending_len]
            slots_ok := fun i hi => ?_
          }
          have hi_orig : i < pool.threads.length := by
            rw [hm'_threads] at hi; simpa [wakeJoinersAux_length'] using hi
          have hi_p1 : i < pool1.length := by simp [pool1, hrel.pool_len, hi_orig]
          rw [wakeJoinersPool_getElem (cs.curr : Int) pool1 i hi_p1]
          by_cases hic : i = cs.curr
          · subst hic
            refine ⟨by simp [pool1, hm'_threads, hterm_st]; rfl,
              by simp [hm'_threads, hterm_bos], by simp [hm'_pending], ?_⟩
            simp only [pool1, hm'_threads, hm'_pending, List.getElem_set_self, hterm_st, ↓reduceIte]
            exact ⟨trivial, trivial⟩
          · have hne_ci : cs.curr ≠ i := Ne.symm hic
            have hs := hrel.slots_ok i hi_orig hic
            simp only [pool1, hm'_threads, hm'_pending, hm'_env, List.getElem_set_ne hne_ci]
            rw [wakeJoinersAux_getElem (cs.curr : Int) pool.threads i hi_orig]
            by_cases hbj : ((pool.threads[i]'hi_orig).state == .BlockedOnJoin (cs.curr : Int)) = true
            · have hbj_eq : (pool.threads[i]'hi_orig).state = .BlockedOnJoin (cs.curr : Int) :=
                (threadState_beq_iff' _ _).mp hbj
              have hnt_old : (pool.threads[i]'hi_orig).state ≠ .Terminated := by rw [hbj_eq]; intro h; cases h
              have hnt_new : ({ pool.threads[i]'hi_orig with state := .Enabled } : Thread M).state ≠ .Terminated :=
                fun h => by cases h
              have hpend_none : pool.pending[i]'(by rw [hrel.pending_len]; exact hi_orig) = none := by
                have hp := hs.2.2.1
                cases hpe : pool.pending[i]'(by rw [hrel.pending_len]; exact hi_orig) with
                | none => rfl
                | some kp => rw [hpe] at hp; rw [hbj_eq] at hp; cases hp.1
              have hslot2 := hs.2.2.2
              simp only [hnt_old, ↓reduceIte, hpend_none] at hslot2
              simp only [hs.1, hbj, ↓reduceIte, hpend_none]
              exact ⟨trivial, bottomOfStackOnlyAtZero_with_state hs.2.1 .Enabled, trivial,
                by simp only [hnt_new, ↓reduceIte, hslot2, slotITree]⟩
            · simp only [hs.1, hbj, Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        rcases machine_step_deadlock_or_active hm'_not with ⟨hdead, hnot_dl⟩ | ⟨act, hact, hact_en, hact_not⟩
        · right
          refine ⟨fun i hi => ?_, ?_⟩
          · have hi_m : i < m'.threads.length := by rw [← hrel_all.pool_len]; exact hi
            rw [(hrel_all.slots_ok i hi_m).1]; exact hdead i hi_m
          · apply exec_bind_assoc
            apply exec_machine_step (Nat.succ_le_succ (Nat.zero_le n'))
            exact exec_term_bind hnot_dl
        · left
          obtain ⟨hact_pw, t_next, hget_act, hrel'⟩ := poolRelAll_switch hrel_all hact hact_en
          exact ⟨act, t_next, hact_pw, hget_act,
            ih_next n' steps m' out err _ sh t_next (Nat.lt_succ_self n') hrel' hact_not⟩

/-- Inner structural simulation over `tr : PendingStep M` matching `stepUntilYield` against
`embedRaceStep env (cs.curr : Int) tr >>= postStepCont env (cs.curr : Int)`. -/
private theorem exec_stepUntilYield {M : Type} [inst : Memory M]
    (hAllocNoWrite : ∀ mem kind size align, SpecTreeNoWrite (inst.allocate mem kind size align).run)
    (TermOk : TerminationInfo → String → String → Prop)
    (env : GlobalEnv M) (n : Nat)
    (ih_next : ∀ (n' steps : Nat) (m' : Machine M) (out' err' : String)
      (cs' : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)) (sh' : SharedMem M)
      (t_next : ITree.ITree (machineE M) PEmpty),
      n' < n →
      MachineRel m' cs' sh' t_next →
      ¬ SafeStepsIOTree
          (fun m'' out'' err'' => SafeStepsION n' (fun s => (Machine.step s).run) TermOk out'' err'' (Machine.step m'').run)
          TermOk out' err' (stepActive m' (cs'.curr : Int)).run →
      ITree.Exec.exec (machineEH M TermOk) t_next
        ((cs', ((ULift.up steps, ULift.up (n' + 1)), (out', err'))), sh')
        (fun _ _ => False)) :
    ∀ (tr : PendingStep M), PendingFinishOk tr →
    ∀ (steps : Nat) (out err : String) (sh : SharedMem M) (pool : SchedulerPool M)
      (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty)),
      PoolRel env pool cs →
      ¬ SafeStepsIOTree
          (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
          TermOk out err
          ((ExceptT.mk (stepUntilYield tr sh pool) >>= fun (outcome, sh1, pool1) =>
            Pure.pure (mkNextMachine env outcome sh1 pool1)).run) →
      ITree.Exec.exec (machineEH M TermOk)
        (embedRaceStep env (cs.curr : Int) tr >>= postStepCont env (cs.curr : Int))
        ((cs, ((ULift.up steps, ULift.up n), (out, err))), sh)
        (fun _ _ => False) := by
  intro tr
  induction tr with
  | ret res =>
    intro hfin steps out err sh pool cs hrel hnot
    cases res with
    | error info =>
      simp only [embedRaceStep, embedRaceStepWith, embedResultITree, TermE.term_bind]
      apply exec_machine_term
      simpa [stepUntilYield, SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.mk, ExceptT.run, Pure.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
    | ok th1 =>
      rcases hfin with ⟨hbos1, hnt1⟩
      simp only [embedRaceStep, embedRaceStepWith, embedResultITree, pure_bind]
      have hm'_not : ¬ SafeStepsION n (fun s => (Machine.step s).run) TermOk out err
          (Machine.step (mkNextMachine env (.inl th1) sh pool)).run := by
        simpa [stepUntilYield, SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont,
          ExceptT.mk, ExceptT.run, Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
      cases n with
      | zero => exact absurd trivial hm'_not
      | succ n' =>
        let m' := mkNextMachine env (.inl th1) sh pool
        have hact_nat : pool.active_thread.toNat = cs.curr := by
          rw [hrel.active_eq]; exact Int.toNat_natCast cs.curr
        have hm'_env : m'.toGlobalEnv = env := rfl
        have hm'_threads : m'.threads = pool.threads.set cs.curr th1 := by
          simp [m', mkNextMachine, hact_nat]
        have hm'_pending : m'.pending = pool.pending.set cs.curr none := by
          simp [m', mkNextMachine, hact_nat]
        let pool_cs' := cs.pool.set cs.curr
          (th1.state, some (threadITree env (cs.curr : Int) { th1 with state := .Enabled }))
        have hrel_all : PoolRelAll m' pool_cs' cs.locks := by
          refine {
            locks_eq := hrel.locks_eq
            pool_len := by simp [pool_cs', hm'_threads, hrel.pool_len]
            pending_len := by simp [hm'_pending, hm'_threads, hrel.pending_len]
            slots_ok := fun i hi => ?_
          }
          have hi_orig : i < pool.threads.length := by rw [hm'_threads] at hi; simpa using hi
          by_cases hic : i = cs.curr
          · subst hic
            refine ⟨by simp [pool_cs', hm'_threads], by simp [hm'_threads, hbos1], by simp [hm'_pending], ?_⟩
            simp only [pool_cs', hm'_threads, hm'_pending, hm'_env, List.getElem_set_self, hnt1, ↓reduceIte, slotITree]
          · have hne : cs.curr ≠ i := Ne.symm hic
            have hs := hrel.slots_ok i hi_orig hic
            simp only [pool_cs', hm'_threads, hm'_pending, hm'_env, List.getElem_set_ne hne]
            exact hs
        cases hst1 : th1.state with
        | Terminated => exact absurd hst1 hnt1
        | Enabled =>
          unfold postStepCont
          rw [hst1]
          have hth_eq : ({ th1 with state := .Enabled } : Thread M) = th1 := by
            cases th1; simp at hst1; subst hst1; rfl
          have hpool_eq : pool_cs' = cs.pool.set cs.curr (.Enabled, some (threadITree env (cs.curr : Int) th1)) := by
            simp only [pool_cs', hst1, hth_eq]
          rw [hpool_eq] at hrel_all
          rcases machine_step_deadlock_or_active hm'_not with ⟨hdead, _⟩ | ⟨act, hact, hact_en, hact_not⟩
          · exfalso
            have hlt_cur : cs.curr < m'.threads.length := by rw [hm'_threads]; simp [hrel.curr_lt]
            exact hdead cs.curr hlt_cur (by simp only [mkNextMachine, hact_nat, List.getElem_set_self, hst1])
          · apply exec_machine_conc
            refine ⟨rfl, ?_⟩
            obtain ⟨hact_pool, t_next, hget_act, hrel'⟩ := poolRelAll_switch hrel_all hact hact_en
            exact ⟨act, t_next, hact_pool, hget_act,
              ih_next n' steps m' out err _ sh t_next (Nat.lt_succ_self n') hrel' hact_not⟩
        | BlockedOnJoin target | BlockedOnLock lid =>
          all_goals
            unfold postStepCont
            rw [hst1]
            have hpool_eq : pool_cs' = cs.pool.set cs.curr
                (th1.state, some (threadITree env (cs.curr : Int) { th1 with state := .Enabled })) := rfl
            simp only [hst1] at hpool_eq
            rw [hpool_eq] at hrel_all
            rcases machine_step_deadlock_or_active hm'_not with ⟨hdead, hnot_dl⟩ | ⟨act, hact, hact_en, hact_not⟩
            · apply exec_machine_conc
              refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
              · intro i hi
                have hi_m : i < m'.threads.length := by
                  have hlen := hrel_all.pool_len; simp only [List.length_set] at hlen hi; omega
                have hst_i := (hrel_all.slots_ok i hi_m).1
                rw [hst_i]; exact hdead i hi_m
              · apply exec_machine_step (Nat.succ_le_succ (Nat.zero_le n'))
                exact exec_machine_term hnot_dl
            · apply exec_machine_conc
              refine ⟨rfl, Or.inl ?_⟩
              dsimp only
              obtain ⟨hact_pool, t_next, hget_act, hrel'⟩ := poolRelAll_switch hrel_all hact hact_en
              exact ⟨act, t_next, hact_pool, hget_act,
                ih_next n' steps m' out err _ sh t_next (Nat.lt_succ_self n') hrel' hact_not⟩

  | vis q k ih =>
    intro hfin steps out err sh pool cs hrel hnot
    rw [embedRaceStep_vis_bind]
    rcases q with (⟨bq | rcq⟩ | rq)
    · -- Base `MiniRustReq`
      dsimp only [triggerRaceLangStep, triggerMiniRustBase]
      cases bq with
      | panic msg => exact exec_machine_base_panic
      | write wr txt =>
        apply exec_machine_base_write
        exact ih () (hfin ()) steps (appendOutput wr txt (out, err)).1 (appendOutput wr txt (out, err)).2
          sh pool cs hrel hnot
      | pick dom distr pred =>
        have hnot' : ¬ ∀ x, SafeStepsIOTree
            (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
            TermOk out err
            ((ExceptT.mk (stepUntilYield (k x) sh pool) >>= fun (outcome, sh1, pool1) =>
              Pure.pure (mkNextMachine env outcome sh1 pool1)).run) := hnot
        obtain ⟨x, hx⟩ := Classical.not_forall.mp hnot'
        exact exec_machine_base_pick x (ih x (hfin x) steps out err sh pool cs hrel hx)
      | predict dom pred =>
        have hnot' : ¬ ∃ x, SafeStepsIOTree
            (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
            TermOk out err
            ((ExceptT.mk (stepUntilYield (k x) sh pool) >>= fun (outcome, sh1, pool1) =>
              Pure.pure (mkNextMachine env outcome sh1 pool1)).run) := hnot
        apply exec_machine_base_predict
        intro x
        exact ih x (hfin x) steps out err sh pool cs hrel (fun h => hnot' ⟨x, h⟩)

    · -- `RaceConcReq`
      cases rcq with
      | yield =>
        -- Mid-step non-atomic yield
        have hm'_not : ¬ SafeStepsION n (fun s => (Machine.step s).run) TermOk out err
            (Machine.step (mkNextMachine env (.inr (k ())) sh pool)).run := by
          simpa [stepUntilYield, SafeStepsIOTree, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            ExceptT.mk, ExceptT.run, Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.bind] using hnot
        cases n with
        | zero => exact absurd trivial hm'_not
        | succ n' =>
          let m' := mkNextMachine env (.inr (k ())) sh pool
          have hact_nat : pool.active_thread.toNat = cs.curr := by
            rw [hrel.active_eq]; exact Int.toNat_natCast cs.curr
          have hm'_env : m'.toGlobalEnv = env := rfl
          have hm'_threads : m'.threads = pool.threads := rfl
          have hm'_pending : m'.pending = pool.pending.set cs.curr (some (k ())) := by
            simp [m', mkNextMachine, hact_nat]
          let parked_cur : ITree.ITree (machineE M) PEmpty :=
            StepE.step >>= fun () => embedRaceStep env (cs.curr : Int) (k ()) >>= postStepCont env (cs.curr : Int)
          let pool_cs' := cs.pool.set cs.curr (.Enabled, some parked_cur)
          have hrel_all : PoolRelAll m' pool_cs' cs.locks := by
            refine {
              locks_eq := hrel.locks_eq
              pool_len := by simp [pool_cs', hm'_threads, hrel.pool_len]
              pending_len := by simp [hm'_pending, hm'_threads, hrel.pending_len]
              slots_ok := fun i hi => ?_
            }
            by_cases hic : i = cs.curr
            · subst hic
              have hnt_cur : (pool.threads[cs.curr]'hrel.curr_lt).state ≠ .Terminated := by
                rw [hrel.curr_enabled]; decide
              refine ⟨by simp [pool_cs', hm'_threads, hrel.curr_enabled], hrel.curr_bos,
                by simp [hm'_pending]; exact ⟨hrel.curr_enabled, hfin ()⟩, ?_⟩
              simp only [pool_cs', hm'_threads, hm'_pending, hm'_env, List.getElem_set_self, hnt_cur, ↓reduceIte, slotITree, parked_cur]
            · have hne : cs.curr ≠ i := Ne.symm hic
              have hs := hrel.slots_ok i hi hic
              simp only [pool_cs', hm'_pending, hm'_env, List.getElem_set_ne hne]
              exact hs
          rcases machine_step_deadlock_or_active hm'_not with ⟨hdead, _⟩ | ⟨act, hact, hact_en, hact_not⟩
          · exfalso
            exact hdead cs.curr hrel.curr_lt hrel.curr_enabled
          · dsimp only [triggerRaceLangStep, triggerRaceConcE, yieldStep]
            apply exec_bind_assoc
            apply exec_machine_conc
            refine ⟨rfl, ?_⟩
            obtain ⟨hact_pool, t_next, hget_act, hrel'⟩ := poolRelAll_switch hrel_all hact hact_en
            exact ⟨act, t_next, hact_pool, hget_act,
              ih_next n' steps m' out err _ sh t_next (Nat.lt_succ_self n') hrel' hact_not⟩

      | base cq =>
        exact exec_stepUntilYield_conc TermOk env n ih_next cq k ih hfin steps out err sh pool cs hrel hnot

    · -- `RaceMemCastReq`
      dsimp only [triggerRaceLangStep, triggerRaceMemCast]
      apply exec_bind_assoc
      apply exec_machine_raceMemCast
      have hnowr := handleRaceMemCastReq_noWrite hAllocNoWrite sh rq
      let kcont : (RaceMemCastSig M).Resp rq → SharedMem M →
          Specr.SpecTree inst.Provenance (Except TerminationInfo (Machine M)) :=
        fun resp sh' => (ExceptT.mk (stepUntilYield (k resp) sh' pool) >>= fun (outcome, sh1, pool1) =>
          Pure.pure (mkNextMachine env outcome sh1 pool1)).run
      have hsu : (ExceptT.mk (stepUntilYield (.vis (.inr rq) k) sh pool) >>= fun (outcome, sh1, pool1) =>
            Pure.pure (mkNextMachine env outcome sh1 pool1)).run =
          Specr.ITree.bind (sh.handleRaceMemCastReq rq).run
            (fun res => Except.casesOn res (fun info => .ret (.error info)) (fun p => kcont p.1 p.2)) := by
        simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, kcont]
        rw [stepUntilYield_raceMemCast, Specr.ITree.bind_assoc]
        congr 1; funext res
        cases res with
        | ok pair => rfl
        | error info => rfl
      rw [hsu] at hnot
      have hdual := specTreeMemDualExec_of_not_safeStepsIOTree
        (α := (RaceMemCastSig M).Resp rq) (sh₀ := sh)
        (TermOk := TermOk) (out := out) (err := err)
        (next := fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
        (sh.handleRaceMemCastReq rq).run hnowr kcont hnot
      cases rq with
      | inl rmq =>
        dsimp only [raceMemCastEH]
        refine specTreeMemDualExec_mono sh (sh.handleRaceMemReq rmq).run hdual fun res sh' hres => ?_
        cases res with
        | ok resp =>
          simp only [unwrapRaceMemCast]
          apply exec_pure_bind
          exact ih resp (hfin resp) steps out err sh' pool cs hrel hres
        | error info =>
          simp only [unwrapRaceMemCast, TermE.term_bind]
          exact exec_machine_term hres
      | inr cq =>
        dsimp only [raceMemCastEH]
        refine specTreeMemDualExec_mono sh (sh.handleCastReq cq).run hdual fun res sh' hres => ?_
        cases res with
        | ok resp =>
          simp only [unwrapRaceMemCast]
          apply exec_pure_bind
          exact ih resp (hfin resp) steps out err sh' pool cs hrel hres
        | error info =>
          simp only [unwrapRaceMemCast, TermE.term_bind]
          exact exec_machine_term hres

/-- Outer bounded-step simulation by strong induction on `n`: `¬ SafeStepsIOTree ... (stepActive m cs.curr).run`
yields an adversarial `exec` trace under `machineEH M TermOk` consuming at most `n + 1` step credits. -/
theorem exec_of_not_stepActive {M : Type} [inst : Memory M]
    (hAllocNoWrite : ∀ mem kind size align, SpecTreeNoWrite (inst.allocate mem kind size align).run)
    (TermOk : TerminationInfo → String → String → Prop) :
    ∀ (n steps : Nat) (m : Machine M) (out err : String)
      (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty))
      (sh : SharedMem M) (t_curr : ITree.ITree (machineE M) PEmpty),
      MachineRel m cs sh t_curr →
      ¬ SafeStepsIOTree
          (fun m' out' err' => SafeStepsION n (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m').run)
          TermOk out err (stepActive m (cs.curr : Int)).run →
      ITree.Exec.exec (machineEH M TermOk) t_curr
        ((cs, ((ULift.up steps, ULift.up (n + 1)), (out, err))), sh)
        (fun _ _ => False) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro steps m out err cs sh t_curr hrel hnot
    have hcur_lt := hrel.curr_lt
    have hpend_lt : cs.curr < m.pending.length := by
      have := hrel.pending_len; omega
    have hcur_ok := hrel.slots_ok cs.curr hcur_lt
    have hcur_en : (m.threads[cs.curr]'hcur_lt).state = .Enabled := by
      rw [← hcur_ok.1]; exact cs.curr_is_enabled
    have hcur_bos : BottomOfStackOnlyAtZero (m.threads[cs.curr]'hcur_lt) := hcur_ok.2.1
    have hcur_pend : match m.pending[cs.curr]'hpend_lt with
        | none => True
        | some k => (m.threads[cs.curr]'hcur_lt).state = .Enabled ∧ PendingFinishOk k := hcur_ok.2.2.1
    have hpoolRel := poolRel_of_machineRel hrel
    have hsh := hrel.shared_eq
    have hcur_tree : t_curr = slotITree m.toGlobalEnv cs.curr (m.threads[cs.curr]'hcur_lt) (m.pending[cs.curr]'hpend_lt) :=
      hrel.curr_tree
    have hge0 : (cs.curr : Int) ≥ 0 := Int.natCast_nonneg cs.curr
    have htonat : (cs.curr : Int).toNat = cs.curr := Int.toNat_natCast cs.curr
    have hpend_idx : SpecList.indexAtM m.pending (cs.curr : Int) =
        .ret (m.pending[cs.curr]'hpend_lt) := by
      unfold SpecList.indexAtM assertM
      simp only [hge0, _root_.decide_true, htonat, List.getElem?_eq_getElem hpend_lt]
      rfl
    have hth_idx : SpecList.indexAtM m.threads (cs.curr : Int) =
        .ret (m.threads[cs.curr]'hcur_lt) := by
      unfold SpecList.indexAtM assertM
      simp only [hge0, _root_.decide_true, htonat, List.getElem?_eq_getElem hcur_lt]
      rfl
    clear hcur_ok hrel
    rw [hcur_tree, hsh]
    cases hpend : m.pending[cs.curr]'hpend_lt with
    | none =>
      dsimp only [slotITree]
      have hth_eq : ({ m.threads[cs.curr]'hcur_lt with state := .Enabled } : Thread M) =
          m.threads[cs.curr]'hcur_lt := by
        cases h : m.threads[cs.curr]'hcur_lt
        rw [h] at hcur_en; dsimp only at hcur_en; subst hcur_en; rfl
      rw [hth_eq, threadITree_unfold_step]
      apply exec_machine_step (Nat.succ_le_succ (Nat.zero_le n))
      have hfin : PendingFinishOk (expandNonAtomic ((m.threads[cs.curr]'hcur_lt).stepLang m.toGlobalEnv).run) :=
        stepLang_pendingFinishOk _ _ hcur_bos (by rw [hcur_en]; decide)
      have hstep_eq : (stepActive m (cs.curr : Int)).run =
          (ExceptT.mk (stepUntilYield (expandNonAtomic ((m.threads[cs.curr]'hcur_lt).stepLang m.toGlobalEnv).run)
            ⟨m.mem, m.intptrcast⟩ ({ m with active_thread := (cs.curr : Int) } : Machine M).toSchedulerPool) >>=
            fun (outcome, sh1, pool1) => Pure.pure (mkNextMachine m.toGlobalEnv outcome sh1 pool1)).run := by
        unfold stepActive
        have h1 : (liftM (SpecList.indexAtM m.pending (cs.curr : Int)) :
            NdResultM inst.Provenance (Option (PendingStep M))) = pure none := by
          change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok (SpecList.indexAtM m.pending _))) = _
          rw [hpend_idx, hpend]; rfl
        have h2 : (liftM (SpecList.indexAtM m.threads (cs.curr : Int)) :
            NdResultM inst.Provenance (Thread M)) = pure (m.threads[cs.curr]'hcur_lt) := by
          change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok (SpecList.indexAtM m.threads _))) = _
          rw [hth_idx]; rfl
        dsimp only
        rw [h1, pure_bind, h2, pure_bind, pure_bind]
        rfl
      rw [hstep_eq] at hnot
      exact exec_stepUntilYield hAllocNoWrite TermOk m.toGlobalEnv n
        (fun n' steps m' out' err' cs' sh' t_next hlt => ih n' hlt steps m' out' err' cs' sh' t_next)
        _ hfin (steps + 1) out err ⟨m.mem, m.intptrcast⟩ _ cs hpoolRel hnot
    | some k_pend =>
      dsimp only [slotITree]
      apply exec_machine_step (Nat.succ_le_succ (Nat.zero_le n))
      have hfin : PendingFinishOk k_pend := by
        rw [hpend] at hcur_pend; exact hcur_pend.2
      have hstep_eq : (stepActive m (cs.curr : Int)).run =
          (ExceptT.mk (stepUntilYield k_pend
            ⟨m.mem, m.intptrcast⟩ ({ m with active_thread := (cs.curr : Int) } : Machine M).toSchedulerPool) >>=
            fun (outcome, sh1, pool1) => Pure.pure (mkNextMachine m.toGlobalEnv outcome sh1 pool1)).run := by
        unfold stepActive
        have h1 : (liftM (SpecList.indexAtM m.pending (cs.curr : Int)) :
            NdResultM inst.Provenance (Option (PendingStep M))) = pure (some k_pend) := by
          change ExceptT.mk (Specr.ITree.liftPanic (Functor.map Except.ok (SpecList.indexAtM m.pending _))) = _
          rw [hpend_idx, hpend]; rfl
        dsimp only
        rw [h1, pure_bind]
        dsimp only
        rw [pure_bind]
        rfl
      rw [hstep_eq] at hnot
      exact exec_stepUntilYield hAllocNoWrite TermOk m.toGlobalEnv n
        (fun n' steps m' out' err' cs' sh' t_next hlt => ih n' hlt steps m' out' err' cs' sh' t_next)
        k_pend hfin (steps + 1) out err ⟨m.mem, m.intptrcast⟩ _ cs hpoolRel hnot

/-- `[Memory M]`-generic bounded-step contrapositive simulation starting from an initialized
single-thread machine `m₀`. -/
theorem exec_of_not_safeStepsION_machine {M : Type} [inst : Memory M]
    (hAllocNoWrite : ∀ mem kind size align, SpecTreeNoWrite (inst.allocate mem kind size align).run)
    (TermOk : TerminationInfo → String → String → Prop)
    (n steps : Nat) (m₀ : Machine M) (t₀ : Thread M) (out err : String)
    (hth : m₀.threads = [t₀]) (hpend : m₀.pending = [none])
    (hst : t₀.state = .Enabled) (hlocks : m₀.locks = [])
    (hbos : BottomOfStackOnlyAtZero t₀)
    (hnot : ¬ SafeStepsION n (fun s => (Machine.step s).run) TermOk out err (Machine.step m₀).run) :
    ITree.Exec.exec (machineEH M TermOk)
      (threadITree m₀.toGlobalEnv 0 t₀)
      ((MiniRustConcState.init, ((ULift.up steps, ULift.up n), (out, err))), ⟨m₀.mem, m₀.intptrcast⟩)
      (fun _ _ => False) := by
  cases n with
  | zero => exact absurd trivial hnot
  | succ n' =>
    rcases machine_step_deadlock_or_active hnot with ⟨hdead, _⟩ | ⟨act, hact, _, hact_not⟩
    · exfalso
      have h0 : 0 < m₀.threads.length := by simp [hth]
      have hen : (m₀.threads[0]'h0).state = .Enabled := by simp [hth, hst]
      exact hdead 0 h0 hen
    · have hact0 : act = 0 := by simp [hth] at hact; omega
      subst hact0
      have hrel₀ : MachineRel m₀ MiniRustConcState.init ⟨m₀.mem, m₀.intptrcast⟩
          (threadITree m₀.toGlobalEnv 0 t₀) := by
        refine {
          shared_eq := rfl
          locks_eq := hlocks.symm
          pool_len := by simp [MiniRustConcState.init, hth]
          pending_len := by simp [hth, hpend]
          curr_lt := by simp [MiniRustConcState.init, hth]
          curr_tree := by
            simp only [MiniRustConcState.init, hth, hpend, List.getElem_cons_zero, slotITree]
            have heq_t0 : ({ t₀ with state := .Enabled } : Thread M) = t₀ := by
              cases t₀; simp at hst; subst hst; rfl
            rw [heq_t0]
            rfl
          slots_ok := fun i hi => ?_
        }
        have hi0 : i = 0 := by simp [hth] at hi; omega
        subst hi0
        simp [MiniRustConcState.init, hth, hpend, hst, hbos]
      exact exec_of_not_stepActive hAllocNoWrite TermOk n' steps m₀ out err
        MiniRustConcState.init ⟨m₀.mem, m₀.intptrcast⟩ (threadITree m₀.toGlobalEnv 0 t₀)
        hrel₀ hact_not

end PureSimulation

/-! ## 4. Initialization Bridge (`initMemE` / `initMachineEH` / `wholeProgramITree`) -/

section InitBridge

/-- One-shot memory-initialization effect handing the `SharedMem M` produced by `Machine.new`
into the operational handler before entering `threadITree`. -/
@[implicit_reducible]
def initMemE (M : Type) [Memory M] : ITree.Effect.{0} where
  I := SharedMem M
  O _ := Unit

unif_hint (M : Type) (inst : Memory M) (sh : SharedMem M) where
  |- (@initMemE M inst).O sh ≟ Unit

/-- Operational `SEHandler` for `initMemE M ⊕ₑ raceMemCastE M` over `Option (SharedMem M)`:
transitions `none → some sh` on `initMemE`, then delegates all `raceMemCastE` events to `raceMemCastEH M`. -/
def optRaceMemCastEH (M : Type) [Memory M] :
    ITree.Exec.SEHandler (initMemE M ⊕ₑ raceMemCastE M) (Option (SharedMem M)) where
  handle
    | .inl sh, s, p => s = none ∧ p () (some sh)
    | .inr rq, s, p => ∃ sh, s = some sh ∧ (raceMemCastEH M).handle rq sh (fun r sh' => p r (some sh'))
  handle_mono {q s _ _} hp hpq := by
    cases q with
    | inl sh => exact ⟨hp.1, hpq () (some sh) hp.2⟩
    | inr rq =>
      rcases hp with ⟨sh, rfl, h⟩
      exact ⟨sh, rfl, (raceMemCastEH M).handle_mono h (fun r sh' h' => hpq r (some sh') h')⟩

/-- Logical `IHandler` for `initMemE (BasicMem T)`, absorbing `basicMemInterp T sh` into the handler invariant. -/
def initMemH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    IrisITree.IHandler (IProp GF) (initMemE (BasicMem T)) where
  ihandle sh Φ _ := iprop(basicMemInterp T sh ∗ Φ ())
  ihandle_mono _ _ _ _ _ := by
    iintro HΦ _ ⟨Hmem, Hφ⟩
    isplitl [Hmem]; · iexact Hmem
    iapply HΦ $$ Hφ

/-- `SEHandlerAdequate` linking `initMemH T ⊕ₕ raceMemH T` to `optRaceMemCastEH (BasicMem T)`. -/
instance optRaceMemCastEH_adequate (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] :
    SEHandlerAdequate
      (initMemH T (hlc := hlc) (GF := GF) ⊕ₕ raceMemH T (hlc := hlc) (GF := GF))
      (optRaceMemCastEH (BasicMem T)) where
  inv s := match s with
    | none => iprop(emp)
    | some sh => basicMemInterp T sh
  adequate := by
    intro q s C Φ₁ Φ₂ Hhandle
    cases q with
    | inl sh =>
      rcases Hhandle with ⟨rfl, HC⟩
      dsimp only [sumH, initMemH]
      iintro ⟨Hmem, Hφ⟩ _
      imodintro
      iexists (), some sh
      isplit; · ipureintro; exact HC
      isplitl [Hmem]; · iexact Hmem
      iexact Hφ
    | inr rq =>
      rcases Hhandle with ⟨sh, rfl, Hmem⟩
      dsimp only [sumH]
      iintro Hh Hinv
      imod (raceMemCastEH_adequate T).adequate Φ₁ Φ₂ Hmem $$ Hh Hinv
        with ⟨%a, %sh', %HC, Hinv', Hφ⟩
      imodintro
      iexists a, some sh'
      isplit; · ipureintro; exact HC
      isplitl [Hinv']; · iexact Hinv'
      iexact Hφ

/-- Extended effect stack including one-shot `initMemE M` alongside `machineE M`. -/
abbrev initMachineE (M : Type) [inst : Memory M] : ITree.Effect.{0} :=
  machineOtherE M ⊕ₑ (initMemE M ⊕ₑ raceMemCastE M)

/-- Extended logical handler matching `initMachineE (BasicMem T)`. -/
abbrev initMachineH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    IrisITree.IHandler (IProp GF) (initMachineE (BasicMem T)) :=
  machineOtherH T TermPost ⊕ₕ (initMemH T ⊕ₕ raceMemH T)

/-- Combined operational state for `initMachineEH M`. -/
abbrev InitMachineState (M : Type) [inst : Memory M] : Type :=
  (MiniRustConcState M (ITree.ITree (initMachineE M) PEmpty) ×
    ((ULift Nat × ULift Nat) × (String × String))) ×
   Option (SharedMem M)

/-- Operational `EHandler` for whole-program execution (`Machine.new` followed by `threadITree`). -/
def initMachineEH (M : Type) [inst : Memory M]
    (TermOk : TerminationInfo → String → String → Prop) :
    ITree.Exec.EHandler (initMachineE M) (initMachineE M) PEmpty (InitMachineState M) :=
  (miniRustConcEH M ⊕ₑₕ
    (stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH inst.Provenance TermOk).toEHandler) ⊕ₑₕ
  (optRaceMemCastEH M).toEHandler

/-- Synthesized `EHandlerAdequate` for `initMachineEH (BasicMem T)`. -/
@[instance_reducible]
def initMachineEH_adequate (T : Type) [Target T] {GF : BundledGFunctors}
    [InvGS GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝) :
    EHandlerAdequate (initMachineH T TermPost) (initMachineEH (BasicMem T) TermOk) := by
  letI : SEHandlerAdequate (baseTermH (BasicProvenance Unit) TermPost)
      (baseTermEH (BasicProvenance Unit) TermOk) :=
    baseTermEH_adequate (BasicProvenance Unit) TermPost TermOk hTerm
  unfold initMachineEH
  infer_instance

/-- Embed a single `machineE M` event into `initMachineE M`. -/
def liftMachineEvent {M : Type} [inst : Memory M]
    (i : (machineE M).I) : ITree.ITree (initMachineE M) ((machineE M).O i) :=
  match i with
  | .inl e => ITree.ITree.vis (.inl e) pure
  | .inr rq => ITree.ITree.vis (.inr (.inr rq)) pure

/-- Lift a `machineE M` interaction tree into `initMachineE M`. -/
def liftMachineITree {M : Type} [inst : Memory M] {R : Type}
    (t : ITree.ITree (machineE M) R) : ITree.ITree (initMachineE M) R :=
  ITree.ITree.interp liftMachineEvent t

/-- Logical `WPi` lifting from `machineH T TermPost` to `initMachineH T TermPost`. -/
theorem wpi_liftMachineITree {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (Ms Me : CoPset) {R : Type}
    (t : ITree.ITree (machineE (BasicMem T)) R) (Φ : R → IProp GF) :
    WPi t @> machineH T TermPost; Ms, Me {{ Φ }} -∗
    WPi (liftMachineITree t) @> initMachineH T TermPost; Ms, Me {{ Φ }} := by
  iintro Hwp
  unfold liftMachineITree
  iapply IrisITree.wpi_translation $$ Hwp
  iintro !> %i %k %Ψ Hh
  cases i with
  | inl e =>
    dsimp only [liftMachineEvent, machineH, initMachineH, sumH]
    simp only [ITree.vis_bind, pure_bind]
    iapply IrisITree.wpi_vis
    imodintro
    dsimp only [initMachineH, sumH]
    iexact Hh
  | inr rq =>
    dsimp only [liftMachineEvent, machineH, initMachineH, sumH]
    simp only [ITree.vis_bind, pure_bind]
    iapply IrisITree.wpi_vis
    imodintro
    dsimp only [initMachineH, sumH]
    iexact Hh

/-- Functorial map on the suspended thread trees stored in a `MiniRustConcState`. -/
def mapConcStatePool {M : Type} [Memory M] {T₁ T₂ : Type} (f : T₁ → T₂)
    (cs : MiniRustConcState M T₁) : MiniRustConcState M T₂ where
  curr := cs.curr
  pool := cs.pool.map (fun slot => (slot.1, slot.2.map f))
  locks := cs.locks
  curr_in_pool := by simpa using cs.curr_in_pool
  curr_is_none := by simp [cs.curr_is_none]
  curr_is_enabled := by simp [cs.curr_is_enabled]

private theorem wakeJoinersPool_map {T₁ T₂ : Type} (f : T₁ → T₂) (finished : ThreadId) :
    ∀ (pool : List (ThreadState × Option T₁)),
      wakeJoinersPool finished (pool.map (fun slot => (slot.1, slot.2.map f))) =
        (wakeJoinersPool finished pool).map (fun slot => (slot.1, slot.2.map f))
  | [] => rfl
  | (st, opt) :: rest => by
    unfold wakeJoinersPool
    simp only [List.map_cons]
    exact congrArg (List.cons _) (wakeJoinersPool_map f finished rest)

private theorem mapConcStatePool_ext {M : Type} [Memory M] {T : Type}
    {s₁ s₂ : MiniRustConcState M T}
    (hc : s₁.curr = s₂.curr) (hp : s₁.pool = s₂.pool) (hl : s₁.locks = s₂.locks) :
    s₁ = s₂ := by
  cases s₁; cases s₂; cases hc; cases hp; cases hl; rfl

private theorem miniRustConcEH_map {M : Type} [Memory M]
    {GE₁ GE₂ : ITree.Effect.{0}} {GR₁ GR₂ : Type}
    (f : ITree.ITree GE₁ GR₁ → ITree.ITree GE₂ GR₂)
    (req : MiniRustConcReq M)
    (cs : MiniRustConcState M (ITree.ITree GE₁ GR₁))
    (k : (miniRustConcE M).O req → ITree.ITree GE₁ GR₁)
    (p : ITree.ITree GE₁ GR₁ → MiniRustConcState M (ITree.ITree GE₁ GR₁) → Prop)
    (h : (miniRustConcEH M).handle req cs k p) :
    (miniRustConcEH M).handle req (mapConcStatePool f cs) (fun a => f (k a))
      (fun t' cs' => ∃ t cs0, t' = f t ∧ cs' = mapConcStatePool f cs0 ∧ p t cs0) := by
  cases req with
  | yield tid =>
    rcases h with ⟨hcurr, i, t', hi, hget, hp⟩
    refine ⟨hcurr, i, f t', ?_, ?_, ?_⟩
    · simpa [mapConcStatePool, List.length_set] using hi
    · dsimp only [mapConcStatePool]
      have hset : (cs.pool.map (fun s => (s.1, s.2.map f))).set cs.curr (.Enabled, some (f (k ()))) =
          (cs.pool.set cs.curr (.Enabled, some (k ()))).map (fun s => (s.1, s.2.map f)) := by
        rw [List.map_set]; rfl
      simp only [hset, List.getElem_map, hget]; rfl
    · refine ⟨t', _, rfl, ?_, hp⟩
      refine mapConcStatePool_ext rfl ?_ rfl
      dsimp only [mapConcStatePool]
      rw [List.map_set, List.map_set]; rfl
  | block tid st =>
    rcases h with ⟨hcurr, ⟨i, t', hi, hget, hp⟩ | ⟨hdead, hp⟩⟩
    · refine ⟨hcurr, Or.inl ⟨i, f t', ?_, ?_, ?_⟩⟩
      · simpa [mapConcStatePool, List.length_set] using hi
      · dsimp only [mapConcStatePool]
        have hset : (cs.pool.map (fun s => (s.1, s.2.map f))).set cs.curr (st, some (f (k (some ())))) =
            (cs.pool.set cs.curr (st, some (k (some ())))).map (fun s => (s.1, s.2.map f)) := by
          rw [List.map_set]; rfl
        simp only [hset, List.getElem_map, hget]; rfl
      · refine ⟨t', _, rfl, ?_, hp⟩
        refine mapConcStatePool_ext rfl ?_ rfl
        dsimp only [mapConcStatePool]
        rw [List.map_set, List.map_set]; rfl
    · refine ⟨hcurr, Or.inr ⟨?_, ⟨k none, cs, rfl, rfl, hp⟩⟩⟩
      intro i hi
      dsimp only [mapConcStatePool] at hi ⊢
      have hset : (cs.pool.map (fun s => (s.1, s.2.map f))).set cs.curr (st, some (f (k (some ())))) =
          (cs.pool.set cs.curr (st, some (k (some ())))).map (fun s => (s.1, s.2.map f)) := by
        rw [List.map_set]; rfl
      simp only [hset, List.getElem_map]
      exact hdead i (by simpa [List.length_set] using hi)
  | spawn tid =>
    rcases h with ⟨hcurr, hp⟩
    refine ⟨hcurr, k (.parent (cs.pool.length : Int)), _, ?_, ?_, hp⟩
    · simp [mapConcStatePool]
    · refine mapConcStatePool_ext rfl ?_ rfl
      simp [mapConcStatePool]
  | join tid target =>
    rcases h with ⟨hcurr, hbody⟩
    refine ⟨hcurr, ?_⟩
    have hget_map : SpecList.get? (mapConcStatePool f cs).pool target =
        (SpecList.get? cs.pool target).map (fun s => (s.1, s.2.map f)) := by
      unfold SpecList.get? mapConcStatePool
      split <;> simp [List.getElem?_map]
    rw [hget_map]
    cases hget : SpecList.get? cs.pool target with
    | none =>
      rw [hget] at hbody
      exact ⟨_, cs, rfl, rfl, hbody⟩
    | some slot =>
      rw [hget] at hbody
      rcases slot with ⟨st, opt⟩
      cases st <;> exact ⟨_, cs, rfl, rfl, hbody⟩
  | lockCreate tid =>
    rcases h with ⟨hcurr, hp⟩
    exact ⟨hcurr, k (cs.locks.length : Int), { cs with locks := cs.locks ++ [.Unlocked] },
      rfl, mapConcStatePool_ext rfl rfl rfl, hp⟩
  | lockAcquire tid lockId =>
    rcases h with ⟨hcurr, hbody⟩
    refine ⟨hcurr, ?_⟩
    have hlk : (mapConcStatePool f cs).locks = cs.locks := rfl
    rw [hlk]
    cases hget : SpecList.get? cs.locks lockId with
    | none => rw [hget] at hbody; exact ⟨_, cs, rfl, rfl, hbody⟩
    | some lk =>
      rw [hget] at hbody
      cases lk with
      | Unlocked =>
        exact ⟨k (.ok true), { cs with locks := cs.locks.set lockId.toNat (.LockedBy tid) },
          rfl, mapConcStatePool_ext rfl rfl rfl, hbody⟩
      | LockedBy _ =>
        exact ⟨k (.ok false), cs, rfl, rfl, hbody⟩
  | lockRelease tid lockId =>
    rcases h with ⟨hcurr, hbody⟩
    refine ⟨hcurr, ?_⟩
    have hlk : (mapConcStatePool f cs).locks = cs.locks := rfl
    rw [hlk]
    cases hget : SpecList.get? cs.locks lockId with
    | none => rw [hget] at hbody; exact ⟨_, cs, rfl, rfl, hbody⟩
    | some lk =>
      rw [hget] at hbody
      cases lk with
      | Unlocked => exact ⟨_, cs, rfl, rfl, hbody⟩
      | LockedBy owner =>
        by_cases hne : (owner != tid) = true
        · simp only [hne, ↓reduceIte] at hbody ⊢
          exact ⟨_, cs, rfl, rfl, hbody⟩
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
          have hany_eq : ((mapConcStatePool f cs).pool.any (fun s => s.1 == .BlockedOnLock lockId)) =
              cs.pool.any (fun s => s.1 == .BlockedOnLock lockId) := by
            simp only [mapConcStatePool, List.any_map]; rfl
          simp only [hany_eq]
          by_cases hany : (cs.pool.any (fun s => s.1 == .BlockedOnLock lockId)) = true
          · simp only [hany, ↓reduceIte] at hbody ⊢
            rcases hbody with ⟨acq, hacq, hblk, hp⟩
            refine ⟨acq, by simpa [mapConcStatePool] using hacq,
              by simpa [mapConcStatePool] using hblk, k (.ok ()), _, rfl, ?_, hp⟩
            refine mapConcStatePool_ext rfl ?_ rfl
            dsimp only [mapConcStatePool]
            rw [List.map_set]
            congr 2
            exact congrArg Prod.snd (List.getElem_map _)
          · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
            exact ⟨k (.ok ()), { cs with locks := cs.locks.set lockId.toNat .Unlocked },
              rfl, mapConcStatePool_ext rfl rfl rfl, hbody⟩
  | finishBottomFrame tid =>
    rcases h with ⟨hcurr, hbody⟩
    refine ⟨hcurr, ?_⟩
    by_cases hz : (tid == 0) = true
    · simp only [hz, ↓reduceIte] at hbody ⊢
      exact ⟨_, cs, rfl, rfl, hbody⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      have hpw : wakeJoinersPool tid ((mapConcStatePool f cs).pool.set cs.curr (.Terminated, none)) =
          (wakeJoinersPool tid (cs.pool.set cs.curr (.Terminated, none))).map (fun s => (s.1, s.2.map f)) := by
        dsimp only [mapConcStatePool]
        rw [← wakeJoinersPool_map f tid]
        congr 1; rw [List.map_set]; rfl
      rcases hbody with ⟨i, t', hi, hget, hp⟩ | ⟨hdead, hp⟩
      · left
        refine ⟨i, f t', ?_, ?_, ?_⟩
        · dsimp only [mapConcStatePool] at hpw ⊢
          rw [hpw, List.length_map]; exact hi
        · dsimp only [mapConcStatePool] at hpw ⊢
          simp only [hpw, List.getElem_map, hget]; rfl
        · refine ⟨t', _, rfl, ?_, hp⟩
          refine mapConcStatePool_ext rfl ?_ rfl
          dsimp only [mapConcStatePool] at hpw ⊢
          rw [hpw, List.map_set]; rfl
      · right
        refine ⟨?_, ⟨k (.ok none), cs, rfl, rfl, hp⟩⟩
        intro i hi
        dsimp only [mapConcStatePool] at hpw hi ⊢
        simp only [hpw, List.getElem_map]
        exact hdead i (by rw [hpw, List.length_map] at hi; exact hi)

/-- Operational `exec` lifting from `machineEH M TermOk` to `initMachineEH M TermOk` via coinduction. -/
theorem exec_liftMachineITree {M : Type} [inst : Memory M]
    (TermOk : TerminationInfo → String → String → Prop)
    (t : ITree.ITree (machineE M) PEmpty)
    (cs : MiniRustConcState M (ITree.ITree (machineE M) PEmpty))
    (rest : (ULift Nat × ULift Nat) × (String × String))
    (sh : SharedMem M)
    (hexec : ITree.Exec.exec (machineEH M TermOk) t ((cs, rest), sh) (fun _ _ => False)) :
    ITree.Exec.exec (initMachineEH M TermOk) (liftMachineITree t)
      ((mapConcStatePool liftMachineITree cs, rest), some sh) (fun _ _ => False) := by
  let Q : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop :=
    fun t' st' => ∃ t0 cs0 rest0 sh0,
      t' = liftMachineITree t0 ∧
      st' = ((mapConcStatePool liftMachineITree cs0, rest0), some sh0) ∧
      ITree.Exec.exec (machineEH M TermOk) t0 ((cs0, rest0), sh0) (fun _ _ => False)
  refine ITree.Exec.exec.coind (initMachineEH M TermOk) Q (fun _ _ => False) ?_
    (liftMachineITree t) ((mapConcStatePool liftMachineITree cs, rest), some sh)
    ⟨t, cs, rest, sh, rfl, rfl, hexec⟩
  rintro _ _ ⟨t0, cs0, rest0, sh0, rfl, rfl, h0⟩
  rw [← ITree.Exec.exec.fold] at h0
  cases h0 with
  | stop _ _ _ hF => exact False.elim hF
  | tau t1 _ _ h1 =>
    dsimp only [liftMachineITree]
    rw [ITree.interp_tau]
    exact ITree.Exec.exec.F.tau _ _ _ ⟨t1, cs0, rest0, sh0, rfl, rfl, h1⟩
  | step i k _ _ hhandle =>
    dsimp only [liftMachineITree]
    rw [ITree.interp_vis]
    cases i with
    | inl e =>
      dsimp only [liftMachineEvent]
      rw [ITree.vis_bind]
      simp only [pure_bind]
      apply ITree.Exec.exec.F.step
      cases e with
      | inl creq =>
        change (miniRustConcEH M).handle creq (mapConcStatePool liftMachineITree cs0)
          (fun a => liftMachineITree (k a)) (fun t1 cs1 => Q t1 ((cs1, rest0), some sh0))
        have hm := miniRustConcEH_map liftMachineITree creq cs0 k
          (fun t1 cs1 => ITree.Exec.exec (machineEH M TermOk) t1 ((cs1, rest0), sh0) (fun _ _ => False))
          hhandle
        exact (miniRustConcEH M).handle_mono hm (fun t1 cs1 ⟨t2, cs2, ht, hcs, h2⟩ =>
          ⟨t2, cs2, rest0, sh0, ht, by rw [hcs], h2⟩)
      | inr se =>
        change (stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH inst.Provenance TermOk).handle se rest0
          (fun r rest1 => Q (liftMachineITree (k r)) ((mapConcStatePool liftMachineITree cs0, rest1), some sh0))
        exact (stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH inst.Provenance TermOk).handle_mono hhandle
          (fun r rest1 h1 => ⟨k r, cs0, rest1, sh0, rfl, rfl, h1⟩)
    | inr rq =>
      dsimp only [liftMachineEvent]
      rw [ITree.vis_bind]
      simp only [pure_bind]
      apply ITree.Exec.exec.F.step
      change ∃ sh, some sh0 = some sh ∧ (raceMemCastEH M).handle rq sh
        (fun r sh1 => Q (liftMachineITree (k r)) ((mapConcStatePool liftMachineITree cs0, rest0), some sh1))
      refine ⟨sh0, rfl, ?_⟩
      exact (raceMemCastEH M).handle_mono hhandle (fun r sh1 h1 => ⟨k r, cs0, rest0, sh1, rfl, rfl, h1⟩)

/-- Whole-program `initMachineE M` interaction tree: runs `Machine.new`, initializes `initMemE M`
with `⟨m₀.mem, m₀.intptrcast⟩`, then executes thread 0 via `liftMachineITree (threadITree ...)`. -/
def wholeProgramITree (M : Type) [inst : Memory M]
    (prog : Program) (params : inst.Params) (stdout stderr : DynWrite) :
    ITree.ITree (initMachineE M) PEmpty :=
  embedResultITree (GE := initMachineE M) triggerMiniRustBase
      (Machine.new M prog params stdout stderr).run >>= fun m₀ =>
    match m₀.threads with
    | [t₀] =>
      (initMemE M).trigger ⟨m₀.mem, m₀.intptrcast⟩ >>= fun () =>
        liftMachineITree (threadITree m₀.toGlobalEnv 0 t₀)
    | _ => TermE.term (.Ub "Machine.new did not produce a single initial thread")

/-- Every `.ok m₀` leaf of `Machine.new` has a single enabled thread with a singleton stack
(hence `BottomOfStackOnlyAtZero`), `[none]` pending list, and empty lock list. -/
theorem Machine.new_init_shape {M : Type} [inst : Memory M]
    (prog : Program) (mem_params : inst.Params) (stdout stderr : DynWrite) :
    SpecTreePostSat
      (fun m₀ => ∃ t₀, m₀.threads = [t₀] ∧ m₀.pending = [none] ∧
        t₀.state = .Enabled ∧ m₀.locks = [] ∧ BottomOfStackOnlyAtZero t₀)
      (Machine.new M prog mem_params stdout stderr).run := by
  unfold Machine.new
  cases prog.checkWf inst.T with
  | error _ => trivial
  | ok _ =>
    dsimp only
    refine SpecTreePostSat.bind_any fun _ => SpecTreePostSat.bind_any fun _ =>
      SpecTreePostSat.bind_any fun _ => SpecTreePostSat.bind_any fun _ =>
      SpecTreePostSat.bind_any fun _ => ?_
    refine SpecTreePostSat.bind_of
      (Q := fun (_, m') => ∃ t₀, m'.threads = [t₀] ∧ m'.pending = [none] ∧
        t₀.state = .Enabled ∧ m'.locks = [] ∧ BottomOfStackOnlyAtZero t₀)
      ?_ fun ⟨_, m'⟩ hm' => hm'
    unfold Machine.newThread Machine.createFrame
    simp only [bind_assoc]
    refine SpecTreePostSat.bind_any fun ⟨fr, _⟩ => ?_
    simp only [pure_bind]
    exact ⟨{ stack := [fr], state := .Enabled, unwind_payloads := [] },
      rfl, rfl, rfl, rfl, bottomOfStackOnlyAtZero_singleton fr .Enabled []⟩

private theorem exec_initMachine_term {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (initMachineE M) PEmpty)}
    {st_step : ULift Nat × ULift Nat} {out err : String} {sh : Option (SharedMem M)}
    {info : TerminationInfo} {p : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop}
    (hnot : ¬ TermOk info out err) :
    ITree.Exec.exec (initMachineEH M TermOk)
      (TermE.term info : ITree.ITree (initMachineE M) PEmpty)
      ((cs, st_step, (out, err)), sh) p := by
  unfold TermE.term
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact hnot

private theorem exec_initMachine_panic {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : InitMachineState M} {msg : String}
    {k : Empty → ITree.ITree (initMachineE M) PEmpty}
    {p : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop} :
    ITree.Exec.exec (initMachineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.panic msg) : ITree.ITree (initMachineE M) _) >>= k)
      st p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  trivial

private theorem exec_initMachine_write {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {cs : MiniRustConcState M (ITree.ITree (initMachineE M) PEmpty)}
    {st_step : ULift Nat × ULift Nat} {io : String × String} {sh : Option (SharedMem M)}
    {writeSt : DynWrite} {txt : String}
    {k : Unit → ITree.ITree (initMachineE M) PEmpty}
    {p : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop}
    (hk : ITree.Exec.exec (initMachineEH M TermOk) (k ())
      ((cs, st_step, appendOutput writeSt txt io), sh) p) :
    ITree.Exec.exec (initMachineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.write writeSt txt) : ITree.ITree (initMachineE M) _) >>= k)
      ((cs, st_step, io), sh) p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact hk

private theorem exec_initMachine_pick {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : InitMachineState M}
    {dom : Specr.ChoiceType inst.Provenance} {distr : Option dom.Distr} {pred : dom.Carrier → Bool}
    {k : { x : dom.Carrier // pred x = true } → ITree.ITree (initMachineE M) PEmpty}
    {p : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop}
    (x : { x : dom.Carrier // pred x = true })
    (hk : ITree.Exec.exec (initMachineEH M TermOk) (k x) st p) :
    ITree.Exec.exec (initMachineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.pick dom distr pred) : ITree.ITree (initMachineE M) _) >>= k)
      st p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact ⟨x, hk⟩

private theorem exec_initMachine_predict {M : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {st : InitMachineState M}
    {dom : Specr.ChoiceType inst.Provenance} {pred : dom.Carrier → Bool}
    {k : { x : dom.Carrier // pred x = true } → ITree.ITree (initMachineE M) PEmpty}
    {p : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop}
    (hk : ∀ x, ITree.Exec.exec (initMachineEH M TermOk) (k x) st p) :
    ITree.Exec.exec (initMachineEH M TermOk)
      (((miniRustBaseE inst.Provenance).trigger (.predict dom pred) : ITree.ITree (initMachineE M) _) >>= k)
      st p := by
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  exact hk

private theorem exec_initMachine_bind_assoc {M α β : Type} [inst : Memory M]
    {TermOk : TerminationInfo → String → String → Prop}
    {m : ITree.ITree (initMachineE M) α} {f : α → ITree.ITree (initMachineE M) β}
    {g : β → ITree.ITree (initMachineE M) PEmpty}
    {st : InitMachineState M} {p : ITree.ITree (initMachineE M) PEmpty → InitMachineState M → Prop}
    (h : ITree.Exec.exec (initMachineEH M TermOk) (m >>= fun x => f x >>= g) st p) :
    ITree.Exec.exec (initMachineEH M TermOk) ((m >>= f) >>= g) st p := by
  rw [LawfulMonad.bind_assoc]; exact h

private theorem exec_initMachine_specTree {M S : Type} [inst : Memory M]
    (TermOk : TerminationInfo → String → String → Prop)
    (cs : MiniRustConcState M (ITree.ITree (initMachineE M) PEmpty))
    (st_step : ULift Nat × ULift Nat)
    (P : S → Prop)
    (next : S → String → String → Prop)
    (k_ok : S → ITree.ITree (initMachineE M) PEmpty)
    (hnext : ∀ s' (io : String × String), P s' → ¬ next s' io.1 io.2 →
      ITree.Exec.exec (initMachineEH M TermOk) (k_ok s') ((cs, st_step, io), none) (fun _ _ => False)) :
    ∀ (t : Specr.SpecTree inst.Provenance (Except TerminationInfo S)) (io : String × String),
      SpecTreePostSat P t →
      ¬ SafeStepsIOTree next TermOk io.1 io.2 t →
      ITree.Exec.exec (initMachineEH M TermOk)
        (embedResultITree (GE := initMachineE M) triggerMiniRustBase t >>= k_ok)
        ((cs, st_step, io), none) (fun _ _ => False) := by
  intro t
  induction t with
  | ret res =>
    intro io hP hnot
    cases res with
    | ok s' =>
      simp only [embedResultITree, pure_bind]
      exact hnext s' io hP hnot
    | error info =>
      simp only [embedResultITree, TermE.term_bind]
      exact exec_initMachine_term hnot
  | vis q k ih =>
    intro io hP hnot
    dsimp only [embedResultITree, triggerMiniRustBase]
    apply exec_initMachine_bind_assoc
    cases q with
    | panic msg => exact exec_initMachine_panic (M := M)
    | write st txt =>
      exact exec_initMachine_write (M := M) (ih () (appendOutput st txt io) (hP ()) hnot)
    | pick dom distr pred =>
      obtain ⟨x, hx⟩ := Classical.not_forall.mp hnot
      exact exec_initMachine_pick (M := M) x (ih x io (hP x) hx)
    | predict dom pred =>
      exact exec_initMachine_predict (M := M) fun x => ih x io (hP x) (fun h => hnot ⟨x, h⟩)

/-- End-to-end pure simulation from `¬ SafeStepsION (n + 1)` on `Machine.new` to an adversarial
`ITree.Exec.exec` trace on `wholeProgramITree` under `initMachineEH M TermOk` using `n` step credits. -/
theorem exec_of_not_safeStepsION_wholeProgram {M : Type} [inst : Memory M]
    (hAllocNoWrite : ∀ mem kind size align, SpecTreeNoWrite (inst.allocate mem kind size align).run)
    (TermOk : TerminationInfo → String → String → Prop)
    (n : Nat) (prog : Program) (params : inst.Params) (stdout stderr : DynWrite)
    (out₀ err₀ : String)
    (hnot : ¬ SafeStepsION (n + 1) (fun s => (Machine.step s).run) TermOk out₀ err₀
      (Machine.new M prog params stdout stderr).run) :
    ITree.Exec.exec (initMachineEH M TermOk)
      (wholeProgramITree M prog params stdout stderr)
      ((MiniRustConcState.init, ((ULift.up 0, ULift.up n), (out₀, err₀))), none)
      (fun _ _ => False) := by
  unfold wholeProgramITree
  refine exec_initMachine_specTree TermOk MiniRustConcState.init (ULift.up 0, ULift.up n)
    (fun m₀ => ∃ t₀, m₀.threads = [t₀] ∧ m₀.pending = [none] ∧
      t₀.state = .Enabled ∧ m₀.locks = [] ∧ BottomOfStackOnlyAtZero t₀)
    (fun m₀ out err => SafeStepsION n (fun s => (Machine.step s).run) TermOk out err (Machine.step m₀).run)
    _ ?_ (Machine.new M prog params stdout stderr).run (out₀, err₀)
    (Machine.new_init_shape prog params stdout stderr) hnot
  intro m₀ ⟨out, err⟩ ⟨t₀, hth, hpend, hst, hlocks, hbos⟩ hnot_n
  rw [hth]
  simp only [ITree.Effect.trigger, ITree.vis_bind, pure_bind]
  apply ITree.Exec.exec.step
  refine ⟨rfl, ?_⟩
  exact exec_liftMachineITree TermOk (threadITree m₀.toGlobalEnv 0 t₀)
    MiniRustConcState.init ((ULift.up 0, ULift.up n), (out, err))
    ⟨m₀.mem, m₀.intptrcast⟩
    (exec_of_not_safeStepsION_machine hAllocNoWrite TermOk n 0 m₀ t₀ out err
      hth hpend hst hlocks hbos hnot_n)

/-- Embed a `miniRustBaseTermE` event directly into `initMachineE M`. -/
def liftBaseTermEvent {M : Type} [inst : Memory M]
    (i : (miniRustBaseTermE inst.Provenance).I) :
    ITree.ITree (initMachineE M) ((miniRustBaseTermE inst.Provenance).O i) :=
  ITree.ITree.vis (.inl (.inr (.inr i))) pure

/-- Logical `WPi` lifting from `baseTermH` to `initMachineH` via `wpi_translation`. -/
private theorem wpi_liftBaseTerm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (Ms Me : CoPset) {R : Type}
    (t : ITree.ITree (miniRustBaseTermE (BasicProvenance Unit)) R) (Φ : R → IProp GF) :
    WPi t @> baseTermH (BasicProvenance Unit) TermPost; Ms, Me {{ Φ }} -∗
    WPi (ITree.ITree.interp (liftBaseTermEvent (M := BasicMem T)) t) @>
      initMachineH T TermPost; Ms, Me {{ Φ }} := by
  iintro Hwp
  iapply IrisITree.wpi_translation $$ Hwp
  iintro !> %i %k %Ψ Hh
  dsimp only [liftBaseTermEvent]
  simp only [ITree.vis_bind, pure_bind]
  iapply IrisITree.wpi_vis
  imodintro
  dsimp only [initMachineH, machineOtherH, sumH]
  iexact Hh

private theorem interp_liftBaseTerm_trigger_bind {M α : Type} [inst : Memory M]
    (q : (miniRustBaseE inst.Provenance).I)
    (k : (miniRustBaseE inst.Provenance).O q → ITree.ITree (miniRustBaseTermE inst.Provenance) α) :
    ITree.ITree.interp (liftBaseTermEvent (M := M))
      (((miniRustBaseE inst.Provenance).trigger q :
          ITree.ITree (miniRustBaseTermE inst.Provenance) ((miniRustBaseE inst.Provenance).O q)) >>= k) =
    ((miniRustBaseE inst.Provenance).trigger q :
        ITree.ITree (initMachineE M) ((miniRustBaseE inst.Provenance).O q)) >>=
      fun r => ITree.ITree.interp (liftBaseTermEvent (M := M)) (k r) := by
  rw [itree_interp_trigger_bind]
  congr 1
  simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure, liftBaseTermEvent,
    ITree.vis_bind, pure_bind]
  rfl

/-- Equational bridge showing `ITree.interp liftBaseTermEvent` lifts `embedResultITree`. -/
private theorem interp_embedResultITree_liftBaseTerm {M α : Type} [inst : Memory M]
    (t : Specr.SpecTree inst.Provenance (Except TerminationInfo α)) :
    ITree.ITree.interp (liftBaseTermEvent (M := M))
      (embedResultITree (GE := miniRustBaseTermE inst.Provenance) triggerMiniRustBase t) =
    embedResultITree (GE := initMachineE M) triggerMiniRustBase t := by
  induction t with
  | ret res =>
    cases res with
    | ok a => simp only [embedResultITree, ITree.interp_pure]
    | error info =>
      simp only [embedResultITree, TermE.term, ITree.Effect.trigger, ITree.vis_bind, pure_bind,
        ITree.interp_vis, liftBaseTermEvent]
      congr 1; funext x; exact nomatch x
  | vis q k ih =>
    dsimp only [embedResultITree, triggerMiniRustBase]
    refine (interp_liftBaseTerm_trigger_bind q _).trans ?_
    congr 1; funext r; exact ih r

end InitBridge

/-! ## 5. Unified Ghost Functor Bundle (`MiniRustParGF`, `extendMiniRustParGF`) -/

section UnifiedParGF

/-- Unified `BundledGFunctors` covering invariants, later credits, `BasicMemPreG`, `TokenG`,
`OutputPreG`, `ThreadStatusPreG`, and `ParLockPreG` on slots `0..17` (slot `8` reserved as `Unit`). -/
noncomputable def MiniRustParGF : BundledGFunctors := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView ByteKey (Agree (_root_.Iris.DiscreteO ByteVal)) ByteMap)⟩
  | 5 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO InfoVal)) AllocMap)⟩
  | 6 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO FreeVal)) AllocMap)⟩
  | 7 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO Unit)) AllocMap)⟩
  | 8 => ⟨constOF Unit⟩
  | 9 => ⟨TokenF⟩
  | 10 => ⟨constOF (HeapView DynWrite (Agree (_root_.Iris.DiscreteO String)) OutputMapF)⟩
  | 11 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO ThreadStatus)) SeqLockMapF)⟩
  | 12 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO LockState)) SeqLockMapF)⟩
  | 13 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO LockState)) SeqLockMapF)⟩
  | 14 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO (Option ThreadId))) SeqLockMapF)⟩
  | 15 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO (Option ThreadId))) SeqLockMapF)⟩
  | 16 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO Nat)) SeqLockMapF)⟩
  | 17 => ⟨constOF (HeapView AccessId (Agree (_root_.Iris.DiscreteO AccessTicket)) TicketMap)⟩
  | _ => ⟨constOF Unit⟩

instance : WsatGpreS MiniRustParGF where
  inv := { τ := 0, transp := by unfold MiniRustParGF; rfl }
  enabled := { τ := 1, transp := by unfold MiniRustParGF; rfl }
  disabled := { τ := 2, transp := by unfold MiniRustParGF; rfl }

instance : LcGpreS MiniRustParGF where
  lc_elem := { τ := 3, transp := by unfold MiniRustParGF; rfl }

instance : InvGpreS MiniRustParGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance : BasicMemPreG MiniRustParGF where
  bytesG := { elem := { τ := 4, transp := by unfold MiniRustParGF; rfl } }
  infoG := { elem := { τ := 5, transp := by unfold MiniRustParGF; rfl } }
  freeG := { elem := { τ := 6, transp := by unfold MiniRustParGF; rfl } }
  expG := { elem := { τ := 7, transp := by unfold MiniRustParGF; rfl } }
  ticketsG := { elem := { τ := 17, transp := by unfold MiniRustParGF; rfl } }

instance : TokenG MiniRustParGF where
  elemG := { τ := 9, transp := by unfold MiniRustParGF; rfl }

instance : OutputPreG MiniRustParGF where
  elem := { τ := 10, transp := by unfold MiniRustParGF; rfl }

instance : ThreadStatusPreG MiniRustParGF where
  status_pre := { elem := { τ := 11, transp := by unfold MiniRustParGF; rfl } }
  count_pre := { elem := { τ := 16, transp := by unfold MiniRustParGF; rfl } }

instance : ParLockPreG MiniRustParGF where
  phys_lock_pre := { elem := { τ := 12, transp := by unfold MiniRustParGF; rfl } }
  logical_lock_pre := { elem := { τ := 13, transp := by unfold MiniRustParGF; rfl } }
  woken_tok_pre := { elem := { τ := 14, transp := by unfold MiniRustParGF; rfl } }
  owner_tok_pre := { elem := { τ := 15, transp := by unfold MiniRustParGF; rfl } }
  lock_count_pre := { elem := { τ := 16, transp := by unfold MiniRustParGF; rfl } }

/-- Extensible `BundledGFunctors` matching `MiniRustParGF` on slots `0..17` and delegating
slots `18 + k` to user-supplied `extra k`. -/
noncomputable def extendMiniRustParGF (extra : Nat → GFunctor) : BundledGFunctors := fun n =>
  if n < 18 then MiniRustParGF n else extra (n - 18)

/-- Build an `ElemG (extendMiniRustParGF extra) F` instance for user functor slot `18 + k`. -/
@[instance_reducible]
def extendMiniRustParGF_extra (extra : Nat → GFunctor) (k : Nat)
    {F : OFunctorPre} [RFunctorContractive F] [RFunctorAffine F]
    (h : extra k = ⟨F⟩) :
    ElemG (extendMiniRustParGF extra) F where
  τ := 18 + k
  transp := by
    have hnot : ¬ (18 + k < 18) := by omega
    simp [extendMiniRustParGF, hnot, h]

instance {extra : Nat → GFunctor} : WsatGpreS (extendMiniRustParGF extra) where
  inv := { τ := 0, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }
  enabled := { τ := 1, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }
  disabled := { τ := 2, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : LcGpreS (extendMiniRustParGF extra) where
  lc_elem := { τ := 3, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : InvGpreS (extendMiniRustParGF extra) where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance {extra : Nat → GFunctor} : BasicMemPreG (extendMiniRustParGF extra) where
  bytesG := { elem := { τ := 4, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  infoG := { elem := { τ := 5, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  freeG := { elem := { τ := 6, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  expG := { elem := { τ := 7, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  ticketsG := { elem := { τ := 17, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }

instance {extra : Nat → GFunctor} : TokenG (extendMiniRustParGF extra) where
  elemG := { τ := 9, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : OutputPreG (extendMiniRustParGF extra) where
  elem := { τ := 10, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : ThreadStatusPreG (extendMiniRustParGF extra) where
  status_pre := { elem := { τ := 11, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  count_pre := { elem := { τ := 16, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }

instance {extra : Nat → GFunctor} : ParLockPreG (extendMiniRustParGF extra) where
  phys_lock_pre := { elem := { τ := 12, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  logical_lock_pre := { elem := { τ := 13, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  woken_tok_pre := { elem := { τ := 14, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  owner_tok_pre := { elem := { τ := 15, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  lock_count_pre := { elem := { τ := 16, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }

end UnifiedParGF

/-! ## 6. König Bridges & Closed Top-Level Adequacy (`minirust_iris_machine_adequacy_io_lc`) -/

section TopLevelAdequacy

private theorem finitelyBranchingTree_of_specTree {Prov R : Type}
    {t : Specr.SpecTree Prov R} (h : FinitelyBranchingSpecTree t) :
    FinitelyBranchingTree t := by
  induction h with
  | ret _ => trivial
  | panic _ _ => trivial
  | write _ _ _ _ ih => exact ih
  | pick _ _ _ _ _ ih => exact ih
  | predict _ _ _ hfin _ ih => exact ⟨hfin, ih⟩

private theorem treePostSat_of_specTreePostSat {Prov ERes α : Type} {P : α → Prop}
    {t : Specr.SpecTree Prov (Except ERes α)} (h : SpecTreePostSat P t) :
    TreePostSat P t := by
  induction t with
  | ret res => cases res <;> exact h
  | vis _ _ ih => intro r; exact ih r (h r)

/-- Open-functor, closed whole-program multi-threaded `IrisITree` adequacy theorem with full I/O
tracking and `numLC` user later credits, proving coinductive `Specr.SafeStepsIO` via a single
`IrisITree.wpi_adequate_pure .hasLC (n + numLC)` invocation plus König's lemma. -/
theorem minirust_iris_machine_adequacy_io_lc {T : Type} [Target T]
    {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    (prog : Program)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF],
      TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hInitWP : ∀ [InvGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF],
      iprop(£ numLC ∗ output_is .Stdout "" ∗ output_is .Stderr "" ∗
            thread_count 1 ∗ thread_status 0 (.own (Qp.half 1)) .Running ∗
            par_lock_count 0) ⊢
        |={⊤}=> ∃ (Gmem : BasicMemGS T GF),
          WPi (embedResultITree (GE := miniRustBaseTermE (BasicProvenance Unit))
                triggerMiniRustBase
                (Machine.new (BasicMem T) prog () .Stdout .Stderr).run) @>
            baseTermH (BasicProvenance Unit) TermPost; ⊤
            {{ m₀, ∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧
               m₀.locks = [] ∧ BottomOfStackOnlyAtZero t₀⌝ ∗
              @basicMemInterp T _ GF Gmem ⟨m₀.mem, m₀.intptrcast⟩ ∗
              @threadWP T _ .hasLC GF _ Gmem _ _ _ m₀.toGlobalEnv TermPost 0 t₀ }}) :
    Specr.SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  have hbounded : ∀ n, SafeStepsION n (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
    intro n
    cases n with
    | zero => trivial
    | succ n =>
      apply Classical.byContradiction
      intro hnot
      have hexec := exec_of_not_safeStepsION_wholeProgram
        (M := BasicMem T) (basicMem_allocate_noWrite (T := T))
        TermOk n prog () .Stdout .Stderr "" "" hnot
      exact IrisITree.wpi_adequate_pure (GF := GF) .hasLC (n + numLC) ⊤
        (initMachineEH (BasicMem T) TermOk)
        (wholeProgramITree (BasicMem T) prog () .Stdout .Stderr)
        ((MiniRustConcState.init, ((ULift.up 0, ULift.up n), ("", ""))), none)
        (fun _ _ => False)
        False
        hexec
        (fun Hinv => by
          iintro Hlc
          icases lc_split.mp $$ Hlc with ⟨Hlc_n, Hlc_user⟩
          ihave HallocOut := output_alloc (GF := GF) "" ""
          imod (BIUpdateFUpdate.fupd_of_bupd (E := ⊤) (P := _)) $$ HallocOut
            with ⟨%HoutGS, Hout_auth, Hout, Herr⟩
          ihave HallocConc := concInv_init (M := BasicMem T) (hlc := .hasLC) (GF := GF)
            (GE := initMachineE (BasicMem T)) (GR := PEmpty)
          imod (BIUpdateFUpdate.fupd_of_bupd (E := ⊤) (P := _)) $$ HallocConc
            with ⟨%HtsGS, %HlkGS, Hconc_inv, Htc, Hts0, Hlk_cnt⟩
          imod (@hInitWP Hinv HoutGS HtsGS HlkGS) $$ [Hlc_user Hout Herr Htc Hts0 Hlk_cnt]
            with ⟨%Gmem, Hwpi_new⟩
          · isplitl [Hlc_user]; · iexact Hlc_user
            isplitl [Hout]; · iexact Hout
            isplitl [Herr]; · iexact Herr
            isplitl [Htc]; · iexact Htc
            isplitl [Hts0]; · iexact Hts0
            iexact Hlk_cnt
          let TP : TerminationInfo → IProp GF := @TermPost Hinv HoutGS HtsGS HlkGS
          letI A_all : EHandlerAdequate
              (initMachineH T TP) (initMachineEH (BasicMem T) TermOk) :=
            initMachineEH_adequate T TP TermOk (@hTerm Hinv HoutGS HtsGS HlkGS)
          ihave Hwpi_whole : WPi (wholeProgramITree (BasicMem T) prog () .Stdout .Stderr) @>
              initMachineH T TP; ⊤ {{ _v, False }} $$ [Hwpi_new]
          · unfold wholeProgramITree
            iapply IrisITree.wpi_bind
            have hlift_eq := interp_embedResultITree_liftBaseTerm (M := BasicMem T)
              (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            rw [← hlift_eq]
            ihave Hwpi_lifted := wpi_liftBaseTerm (T := T) TP ⊤ ⊤ _ _ $$ Hwpi_new
            iapply IrisITree.wpi_wand $$ Hwpi_lifted
            iintro %m₀ ⟨%t₀, ⟨%hth, %hpend, %hst, %hlocks, %hbos⟩, Hmem, Hthwp⟩
            rw [hth]
            iapply (IrisITree.wpi_trigger_bind (H' := initMemH T))
            iapply fupd_mask_intro (by simp)
            iintro Hclose
            dsimp only [initMemH]
            isplitl [Hmem]; · iexact Hmem
            iapply (IrisITree.fupd_wpi_fupd ⊤ ⊤)
            imod Hclose with _
            imodintro
            iapply IrisITree.wpi_wand $$ [Hthwp]
            · iapply (wpi_liftMachineITree TP ⊤ ⊤ (threadITree m₀.toGlobalEnv 0 t₀) (fun _ => iprop(False)))
              unfold threadWP
              iexact Hthwp
            · iintro %v ⟨⟩
          imodintro
          iexists initMachineH T TP, A_all, (fun _ => iprop(False))
          isplitl [Hwpi_whole]; · iexact Hwpi_whole
          isplitl [Hconc_inv Hlc_n Hout_auth]
          · simp only [EHandlerAdequate.inv.eq_def, A_all, initMachineEH_adequate,
              inferInstance, sumEEH_adequate, EH_of_SEH_adequate, sumSEH_adequate,
              miniRustConcEH_adequate, stepEH_later_adequate, baseTermEH_adequate,
              optRaceMemCastEH_adequate, SEHandlerAdequate.inv.eq_def]
            dsimp only [id]
            iexists ∅, ∅
            isplit; · ipureintro; rfl
            isplitl [Hconc_inv Hlc_n Hout_auth]
            · iexists ∅, ∅
              isplit; · ipureintro; rfl
              isplitl [Hconc_inv]; · iexact Hconc_inv
              isplit; · ipureintro; rfl
              isplitl [Hlc_n] <;> iassumption
            · isplit; · ipureintro; rfl
              itrivial
          · iintro %_ %_ %_ %_ %hF _ _
            exfalso; exact hF)
  exact safeStepsIO_of_safeStepsION_inv
    (fun s => (Machine.step s).run) TermOk Machine.PendingNoPredict
    (finitelyBranchingTree_of_specTree (Machine.new_basicMem_finitelyBranching prog () .Stdout .Stderr))
    (treePostSat_of_specTreePostSat (Machine.new_pendingNoPredict prog () .Stdout .Stderr))
    (fun m hm => finitelyBranchingTree_of_specTree (Machine.step_basicMem_finitelyBranching m hm))
    (fun m hm => treePostSat_of_specTreePostSat (Machine.step_basicMem_pendingNoPredict m hm))
    hbounded

/-- Non-IO corollary of `minirust_iris_machine_adequacy_io_lc` concluding `Specr.SafeSteps`. -/
theorem minirust_iris_machine_adequacy_lc {T : Type} [Target T]
    {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    (prog : Program)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF],
      TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info⌝)
    (hInitWP : ∀ [InvGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF],
      iprop(£ numLC ∗ output_is .Stdout "" ∗ output_is .Stderr "" ∗
            thread_count 1 ∗ thread_status 0 (.own (Qp.half 1)) .Running ∗
            par_lock_count 0) ⊢
        |={⊤}=> ∃ (Gmem : BasicMemGS T GF),
          WPi (embedResultITree (GE := miniRustBaseTermE (BasicProvenance Unit))
                triggerMiniRustBase
                (Machine.new (BasicMem T) prog () .Stdout .Stderr).run) @>
            baseTermH (BasicProvenance Unit) TermPost; ⊤
            {{ m₀, ∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧
               m₀.locks = [] ∧ BottomOfStackOnlyAtZero t₀⌝ ∗
              @basicMemInterp T _ GF Gmem ⟨m₀.mem, m₀.intptrcast⟩ ∗
              @threadWP T _ .hasLC GF _ Gmem _ _ _ m₀.toGlobalEnv TermPost 0 t₀ }}) :
    Specr.SafeSteps (fun s => (Machine.step s).run) TermOk
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  safeSteps_of_safeStepsIO <|
    minirust_iris_machine_adequacy_io_lc prog numLC TermPost (fun info _ _ => TermOk info) hTerm hInitWP

end TopLevelAdequacy

end MiniRust.Iris
