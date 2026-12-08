import MiniRustSpec.Lang.Machine
import Proofs.MiniRust.Meta.EnumWf
import MiniRustSpec.Mem.Basic

/-! # Finite-Branching Adequacy Support & Operational Reduction Lemmas

Wave 1 support module for the `iris-lean` program logic (`MiniRust.Iris`):
1. `FinitelyBranchingSpecTree`, `Machine.PendingNoPredict`, and closure lemmas for `Machine.new`
   and split-step `Machine.step` (used by `ITreeWP` König adequacy).
2. Clean `LangStepM` operational reduction equations for places, values, statements,
   terminators, and intrinsics.
-/

namespace MiniRust.Iris

open Specr
open MiniRust

section FiniteBranching

/-- Every angelic choice node `.predict` in a `SpecTree` has only finitely many
predicate-satisfying continuations (`∃ cs : List dom.Carrier, ...`), enabling step-indexed
adequacy (`∀ n, SafeStepsN n`) to imply coinductive `SafeSteps`. -/
inductive FinitelyBranchingSpecTree {Prov R : Type} : SpecTree Prov R → Prop where
  | ret (r : R) : FinitelyBranchingSpecTree (.ret r)
  | panic (msg : String) (k : Empty → SpecTree Prov R) :
      FinitelyBranchingSpecTree (.vis (.panic msg) k)
  | write (st : DynWrite) (txt : String) (k : Unit → SpecTree Prov R) :
      FinitelyBranchingSpecTree (k ()) →
      FinitelyBranchingSpecTree (.vis (.write st txt) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov R) :
      (∀ x, FinitelyBranchingSpecTree (k x)) →
      FinitelyBranchingSpecTree (.vis (.pick dom distr pred) k)
  | predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov R) :
      (∃ cs : List dom.Carrier, ∀ x, pred x = true → x ∈ cs) →
      (∀ x, FinitelyBranchingSpecTree (k x)) →
      FinitelyBranchingSpecTree (.vis (.predict dom pred) k)

theorem FinitelyBranchingSpecTree.bind {Prov A B : Type}
    {t : SpecTree Prov A} {f : A → SpecTree Prov B}
    (ht : FinitelyBranchingSpecTree t) (hf : ∀ a, FinitelyBranchingSpecTree (f a)) :
    FinitelyBranchingSpecTree (t >>= f) := by
  change FinitelyBranchingSpecTree (ITree.bind t f)
  induction ht with
  | ret a => exact hf a
  | panic msg k =>
    dsimp [ITree.bind]
    exact .panic msg _
  | write st txt k _ ih =>
    dsimp [ITree.bind]
    exact .write st txt _ ih
  | pick dom distr pred k _ ih =>
    dsimp [ITree.bind]
    exact .pick dom distr pred _ ih
  | predict dom pred k hfin _ ih =>
    dsimp [ITree.bind]
    exact .predict dom pred _ hfin ih

theorem FinitelyBranchingSpecTree.map {Prov A B : Type} (g : A → B)
    {t : SpecTree Prov A} (ht : FinitelyBranchingSpecTree t) :
    FinitelyBranchingSpecTree (g <$> t) :=
  ht.bind (fun a => .ret (g a))

theorem FinitelyBranchingSpecTree.exceptPure {Prov ε A : Type} (a : A) :
    FinitelyBranchingSpecTree (ExceptT.pure a : ExceptT ε (SpecTree Prov) A).run :=
  .ret (Except.ok a)

theorem FinitelyBranchingSpecTree.exceptBind {Prov ε A B : Type}
    {m : ExceptT ε (SpecTree Prov) A} {f : A → ExceptT ε (SpecTree Prov) B}
    (hm : FinitelyBranchingSpecTree m.run)
    (hf : ∀ a, FinitelyBranchingSpecTree (f a).run) :
    FinitelyBranchingSpecTree (m >>= f).run := by
  change FinitelyBranchingSpecTree (m.run >>= ExceptT.bindCont f)
  refine hm.bind fun res => ?_
  cases res with
  | ok a => exact hf a
  | error e => exact .ret (Except.error e)

theorem FinitelyBranchingSpecTree.optionBind {Prov A B : Type}
    {m : OptionT (SpecTree Prov) A} {f : A → OptionT (SpecTree Prov) B}
    (hm : FinitelyBranchingSpecTree m.run)
    (hf : ∀ a, FinitelyBranchingSpecTree (f a).run) :
    FinitelyBranchingSpecTree (m >>= f).run := by
  change FinitelyBranchingSpecTree (OptionT.bind m f).run
  dsimp [OptionT.bind, OptionT.mk]
  refine hm.bind fun opt => ?_
  cases opt with
  | some a => exact hf a
  | none => exact .ret none

theorem FinitelyBranchingSpecTree.liftPanic {Prov A : Type} (p : ITree PanicSig A) :
    FinitelyBranchingSpecTree (ITree.liftPanic (E := MiniRustSig Prov) p) := by
  cases p with
  | ret a => exact .ret a
  | vis q _ =>
    cases q with
    | panic msg => exact .panic msg _

theorem FinitelyBranchingSpecTree.liftPanic_nd {Prov A : Type} (p : PanicM A) :
    FinitelyBranchingSpecTree (liftM p : NdResultM Prov A).run := by
  cases p with
  | ret a => exact .ret (Except.ok a)
  | vis q _ =>
    cases q with
    | panic msg => exact .panic msg _

theorem FinitelyBranchingSpecTree.liftResultPanic {Prov A : Type} (r : ResultPanicM A) :
    FinitelyBranchingSpecTree (liftM r : NdResultM Prov A).run :=
  .liftPanic r.run

theorem FinitelyBranchingSpecTree.throwUb {Prov A : Type} (msg : String) :
    FinitelyBranchingSpecTree (MiniRust.throwUb msg : NdResultM Prov A).run :=
  .ret (Except.error (TerminationInfo.Ub msg))

theorem FinitelyBranchingSpecTree.throw {Prov A : Type} (e : TerminationInfo) :
    FinitelyBranchingSpecTree (MonadExceptOf.throw e : NdResultM Prov A).run :=
  .ret (Except.error e)

theorem FinitelyBranchingSpecTree.pickInt {Prov : Type}
    (distr : IntDistribution) (pred : Int → Bool) :
    FinitelyBranchingSpecTree (pickInt (Prov := Prov) distr pred) :=
  .pick .int (some distr) pred _ (fun x => .ret x.val)

theorem FinitelyBranchingSpecTree.writeStr {Prov : Type}
    (stream : DynWrite) (text : String) :
    FinitelyBranchingSpecTree (DynWrite.writeStr (Prov := Prov) stream text) :=
  .write stream text _ (.ret ())

private theorem list_forIn'_loop_finitelyBranching {Prov α β : Type}
    (l0 : List α) (body : (a : α) → a ∈ l0 → β → NdResultM Prov (ForInStep β))
    (hbody : ∀ a (ha : a ∈ l0) s, FinitelyBranchingSpecTree (body a ha s).run)
    (l : List α) (b : β) (hl : ∃ bs, bs ++ l = l0) :
    FinitelyBranchingSpecTree (List.forIn'.loop l0 body l b hl).run := by
  induction l generalizing b with
  | nil => exact .exceptPure b
  | cons a rest ih =>
    dsimp [List.forIn'.loop]
    refine .exceptBind (hbody a _ b) fun step => ?_
    cases step with
    | done b' => exact .exceptPure b'
    | yield b' => exact ih b' _

theorem FinitelyBranchingSpecTree.forIn_list {Prov α β : Type}
    (l : List α) (init : β) (body : α → β → NdResultM Prov (ForInStep β))
    (hbody : ∀ a s, FinitelyBranchingSpecTree (body a s).run) :
    FinitelyBranchingSpecTree (ForIn.forIn l init body).run := by
  dsimp [ForIn.forIn, List.forIn']
  exact list_forIn'_loop_finitelyBranching l (fun a _ s => body a s)
    (fun a _ s => hbody a s) l init ⟨[], rfl⟩

theorem FinitelyBranchingSpecTree.specList_mapStateM {Prov S A B : Type}
    (xs : SpecList A) (s : S) (f : A → S → NdResultM Prov (B × S))
    (hf : ∀ a s0, FinitelyBranchingSpecTree (f a s0).run) :
    FinitelyBranchingSpecTree (SpecList.mapStateM xs s f).run := by
  induction xs generalizing s with
  | nil => exact .exceptPure ([], s)
  | cons a rest ih =>
    unfold SpecList.mapStateM
    refine .exceptBind (hf a s) fun (b, s1) => ?_
    refine .exceptBind (ih s1) fun (bs, s2) => ?_
    exact .exceptPure (b :: bs, s2)

theorem FinitelyBranchingSpecTree.specList_mutateAtM {Prov T O : Type}
    (l : SpecList T) (i : Int) (f : T → NdResultM Prov (O × T))
    (hf : ∀ v, FinitelyBranchingSpecTree (f v).run) :
    FinitelyBranchingSpecTree (SpecList.mutateAtM l i f).run := by
  unfold SpecList.mutateAtM
  refine .exceptBind (.liftPanic_nd (SpecList.indexAtM l i)) fun val => ?_
  refine .exceptBind (hf val) fun (out, newVal) => ?_
  exact .exceptPure (out, l.set i.toNat newVal)

theorem FinitelyBranchingSpecTree.liftSpecTree {Prov A : Type}
    {t : SpecTree Prov A} (ht : FinitelyBranchingSpecTree t) :
    FinitelyBranchingSpecTree (liftM t : NdResultM Prov A).run := by
  change FinitelyBranchingSpecTree (ITree.bind t fun a => .ret (Except.ok a))
  exact ht.bind (fun a => .ret (Except.ok a))

theorem int2ptr_finitelyBranching {Prov : Type} [Ord Prov]
    (hcmp : ∀ a b : Prov, compare a b == .eq → a = b)
    (self : IntPtrCast Prov) (addr : Int) :
    FinitelyBranchingSpecTree (self.int2ptr addr).run := by
  unfold IntPtrCast.int2ptr
  refine .exceptBind (.liftSpecTree ?_) fun p =>
    .exceptPure ({ addr := addr, provenance := p } : ThinPointer Prov)
  refine .predict .optProv _ _ ⟨none :: self.exposed.elements.map some, fun x hx => ?_⟩
    fun x => .ret x.val
  cases x with
  | none => simp
  | some p =>
    simp only [SpecSet.contains, List.any_eq_true] at hx
    obtain ⟨e, he, hce⟩ := hx
    have heq : e = p := hcmp e p hce
    subst heq
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem he)

private theorem concurrentMemory_allocate_finitelyBranching {M : Type} [inst : Memory M]
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (self : ConcurrentMemory M) (kind : AllocationKind) (size : Size) (align : Align) :
    FinitelyBranchingSpecTree (self.allocate kind size align).run := by
  unfold ConcurrentMemory.allocate
  exact .exceptBind (halloc self.memory kind size align) fun (ptr, mem') =>
    .exceptPure (ptr, { self with memory := mem' })

private theorem storageLive_finitelyBranching {M : Type} [inst : Memory M]
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (frame : StackFrame M) (mem : ConcurrentMemory M) (loc : LocalName) :
    FinitelyBranchingSpecTree (frame.storageLive mem loc).run := by
  unfold StackFrame.storageLive
  refine .exceptBind (.liftResultPanic _) fun (frame1, mem1) => ?_
  refine .exceptBind (.liftPanic_nd _) fun local_ty => ?_
  refine .exceptBind (.liftPanic_nd _) fun lay => ?_
  refine .exceptBind (.liftPanic_nd _) fun size => ?_
  refine .exceptBind (.liftPanic_nd _) fun align => ?_
  refine .exceptBind (concurrentMemory_allocate_finitelyBranching halloc mem1 .Stack size align)
    fun (ptr, mem') => .exceptPure _

private theorem createFrame_finitelyBranching {M : Type} [inst : Memory M]
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (env : GlobalEnv M) (mem0 : ConcurrentMemory M) (func : Function)
    (spa : StackPopAction inst.Provenance) (conv : CallingConvention)
    (ret_ty : Ty) (args : SpecList (Value inst.Provenance × Ty)) :
    FinitelyBranchingSpecTree (env.createFrame mem0 func spa conv ret_ty args).run := by
  unfold GlobalEnv.createFrame
  refine .exceptBind (storageLive_finitelyBranching halloc _ mem0 func.ret) fun (frame1, mem1) => ?_
  refine .exceptBind (.forIn_list _ _ _ fun arg_local s => ?_) fun (frame2, mem2) => ?_
  · dsimp only
    refine .exceptBind (storageLive_finitelyBranching halloc s.fst s.snd arg_local) fun (fr', m') => ?_
    exact .exceptPure (ForInStep.yield (fr', m'))
  · by_cases hconv : (conv != func.calling_convention) = true
    · simp only [hconv, ↓reduceIte]; exact .throwUb _
    · simp only [hconv, Bool.false_eq_true, ↓reduceIte]
      refine .exceptBind (.liftPanic_nd _) fun _ => ?_
      refine .exceptBind (.liftPanic_nd _) fun retCompat => ?_
      by_cases hrc : (!retCompat) = true
      · simp only [hrc, ↓reduceIte]; exact .throwUb _
      · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
        by_cases hlen : (SpecList.len func.args != SpecList.len args) = true
        · simp only [hlen, ↓reduceIte]; exact .throwUb _
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          refine .exceptBind (.forIn_list _ _ _ fun entry m => ?_) fun mem3 =>
            .exceptPure (frame2, mem3)
          rcases entry with ⟨callee_local, caller_val, caller_ty⟩
          dsimp only
          refine .exceptBind (.liftPanic_nd _) fun _ => ?_
          refine .exceptBind (.liftPanic_nd _) fun argCompat => ?_
          by_cases hac : (!argCompat) = true
          · simp only [hac, ↓reduceIte]; exact .throwUb _
          · simp only [hac, Bool.false_eq_true, ↓reduceIte]
            refine .exceptBind (.liftPanic_nd _) fun _ => ?_
            refine .exceptBind (.liftPanic_nd _) fun _ => ?_
            refine .exceptBind (.liftPanic_nd _) fun _ => ?_
            refine .exceptBind (.liftResultPanic _) fun m' => ?_
            exact .exceptPure (ForInStep.yield m')

private theorem machine_newThread_finitelyBranching {M : Type} [inst : Memory M]
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (self : Machine M) (func : Function) (args : SpecList (Value inst.Provenance × Ty)) :
    FinitelyBranchingSpecTree (self.newThread func args).run := by
  unfold Machine.newThread Machine.createFrame
  refine .exceptBind (.exceptBind (createFrame_finitelyBranching halloc _ self.mem func .BottomOfStack .C unitTy args)
    fun _ => .exceptPure _) fun _ => .exceptPure _

theorem Machine.new_finitelyBranching {M : Type} [inst : Memory M]
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (prog : Program) (mem_params : inst.Params) (stdout stderr : DynWrite) :
    FinitelyBranchingSpecTree (Machine.new M prog mem_params stdout stderr).run := by
  unfold Machine.new
  cases prog.checkWf inst.T with
  | error msg => dsimp only; exact .ret (Except.error (TerminationInfo.IllFormed msg))
  | ok _ =>
    dsimp only
    refine .exceptBind (.forIn_list _ _ _ fun x s => ?_) fun res1 => ?_
    · rcases x with ⟨global_name, global⟩
      dsimp only
      refine .exceptBind (.liftPanic_nd _) fun size => ?_
      refine .exceptBind (concurrentMemory_allocate_finitelyBranching halloc s.fst .Global size global.align)
        fun resA => .exceptPure (ForInStep.yield (resA.snd, s.snd.insertOnly global_name resA.fst))
    · rcases res1 with ⟨mem1, global_ptrs⟩
      dsimp only
      refine .exceptBind (.forIn_list _ _ _ fun x m => ?_) fun mem2 => ?_
      · rcases x with ⟨global_name, global⟩
        dsimp only
        refine .exceptBind (.forIn_list _ _ _ fun y bytes => ?_) fun bytes' => ?_
        · rcases y with ⟨i, relocation⟩
          dsimp only
          refine .exceptBind (.liftPanic_nd _) fun _ => ?_
          refine .exceptBind (.liftPanic_nd _) fun _ => ?_
          refine .exceptBind (.liftPanic_nd _) fun bs => .exceptPure (ForInStep.yield bs)
        · refine .exceptBind (.liftPanic_nd _) fun _ => ?_
          refine .exceptBind (.liftResultPanic _) fun m' => .exceptPure (ForInStep.yield m')
      · refine .exceptBind (.forIn_list _ _ _ fun x s => ?_) fun res2 => ?_
        · rcases x with ⟨fn_name, _⟩
          dsimp only
          refine .exceptBind (concurrentMemory_allocate_finitelyBranching halloc s.fst .Function Size.ZERO Align.ONE)
            fun resF => .exceptPure (ForInStep.yield (resF.snd, s.snd.insertOnly fn_name resF.fst))
        · rcases res2 with ⟨mem3, fn_ptrs⟩
          dsimp only
          refine .exceptBind (.forIn_list _ _ _ fun x s => ?_) fun res3 => ?_
          · rcases x with ⟨vtable_name, _⟩
            dsimp only
            refine .exceptBind (concurrentMemory_allocate_finitelyBranching halloc s.fst .VTable Size.ZERO Align.ONE)
              fun resV => .exceptPure (ForInStep.yield (resV.snd, s.snd.insertOnly vtable_name resV.fst))
          · rcases res3 with ⟨mem4, vtable_ptrs⟩
            dsimp only
            refine .exceptBind (.liftPanic_nd _) fun start_fn => ?_
            refine .exceptBind (machine_newThread_finitelyBranching halloc _ start_fn [])
              fun resT => .exceptPure _

/-- Predicate asserting that every `.ret (.ok a)` leaf of a `SpecTree` satisfies `P a`. -/
def SpecTreePostSat {Prov ERes α : Type} (P : α → Prop) : SpecTree Prov (Except ERes α) → Prop
  | .ret (.ok a) => P a
  | .ret (.error _) => True
  | .vis _ k => ∀ r, SpecTreePostSat P (k r)

theorem SpecTreePostSat.true {Prov ERes α : Type} (t : SpecTree Prov (Except ERes α)) :
    SpecTreePostSat (fun _ => True) t := by
  induction t with
  | ret res => cases res <;> trivial
  | vis _ _ ih => intro r; exact ih r

theorem SpecTreePostSat.bind_raw_of {Prov ERes A B : Type} {Q : A → Prop} {P : B → Prop}
    {m : SpecTree Prov (Except ERes A)} {f : Except ERes A → SpecTree Prov (Except ERes B)}
    (hm : SpecTreePostSat Q m)
    (herr : ∀ e, SpecTreePostSat P (f (.error e)))
    (hok : ∀ a, Q a → SpecTreePostSat P (f (.ok a))) :
    SpecTreePostSat P (m >>= f) := by
  change SpecTreePostSat P (ITree.bind m f)
  induction m with
  | ret res =>
    cases res with
    | error e => exact herr e
    | ok a => exact hok a hm
  | vis _ _ ih => intro r; exact ih r (hm r)

theorem SpecTreePostSat.bind_any {Prov ERes α β : Type} {P : β → Prop}
    {m : ExceptT ERes (SpecTree Prov) α} {f : α → ExceptT ERes (SpecTree Prov) β}
    (hf : ∀ a, SpecTreePostSat P (f a).run) :
    SpecTreePostSat P (m >>= f).run :=
  SpecTreePostSat.bind_raw_of (SpecTreePostSat.true m.run) (fun _ => trivial) (fun a _ => hf a)

theorem SpecTreePostSat.bind_of {Prov ERes α β : Type} {Q : α → Prop} {P : β → Prop}
    {m : ExceptT ERes (SpecTree Prov) α} {f : α → ExceptT ERes (SpecTree Prov) β}
    (hm : SpecTreePostSat Q m.run) (hf : ∀ a, Q a → SpecTreePostSat P (f a).run) :
    SpecTreePostSat P (m >>= f).run :=
  SpecTreePostSat.bind_raw_of hm (fun _ => trivial) hf

theorem FinitelyBranchingSpecTree.bind_of {Prov ERes A B : Type} {Q : A → Prop}
    {m : SpecTree Prov (Except ERes A)} {f : Except ERes A → SpecTree Prov (Except ERes B)}
    (hm : FinitelyBranchingSpecTree m) (hsat : SpecTreePostSat Q m)
    (herr : ∀ e, FinitelyBranchingSpecTree (f (.error e)))
    (hok : ∀ a, Q a → FinitelyBranchingSpecTree (f (.ok a))) :
    FinitelyBranchingSpecTree (m >>= f) := by
  change FinitelyBranchingSpecTree (ITree.bind m f)
  induction hm with
  | ret res =>
    cases res with
    | error e => exact herr e
    | ok a => exact hok a hsat
  | panic msg k => dsimp [ITree.bind]; exact .panic msg _
  | write st txt k _ ih => dsimp [ITree.bind]; exact .write st txt _ (ih (hsat ()))
  | pick dom distr pred k _ ih =>
    dsimp [ITree.bind]; exact .pick dom distr pred _ (fun x => ih x (hsat x))
  | predict dom pred k hfin _ ih =>
    dsimp [ITree.bind]; exact .predict dom pred _ hfin (fun x => ih x (hsat x))

theorem FinitelyBranchingSpecTree.exceptBind_of {Prov ERes A B : Type} {Q : A → Prop}
    {m : ExceptT ERes (SpecTree Prov) A} {f : A → ExceptT ERes (SpecTree Prov) B}
    (hm : FinitelyBranchingSpecTree m.run) (hsat : SpecTreePostSat Q m.run)
    (hf : ∀ a, Q a → FinitelyBranchingSpecTree (f a).run) :
    FinitelyBranchingSpecTree (m >>= f).run := by
  change FinitelyBranchingSpecTree (ITree.bind m.run (ExceptT.bindCont f))
  exact hm.bind_of hsat (fun e => .ret (Except.error e)) hf

private theorem specTreePostSat_liftPanic_indexAtM {Prov α : Type}
    (l : SpecList α) (i : Int) :
    SpecTreePostSat (fun x => x ∈ l) (liftM (SpecList.indexAtM l i) : NdResultM Prov α).run := by
  unfold SpecList.indexAtM assertM
  by_cases hi : i ≥ 0
  · simp only [hi, decide_true, ↓reduceIte]
    cases hg : l[i.toNat]? with
    | none =>
      simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run,
        ExceptT.mk, Functor.map, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
      intro r; exact Empty.elim r
    | some a =>
      simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run,
        ExceptT.mk, Functor.map, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
      exact List.mem_of_getElem? hg
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, Bind.bind,
      ITree.bind, specPanic]
    intro r; exact Empty.elim r

/-- Predicate ruling out raw base `.predict` events in `LangStepSig M` trees. -/
def LangTreeNoPredict {M α : Type} [Memory M] :
    ITree (LangStepSig M) (Except TerminationInfo α) → Prop
  | .ret _ => True
  | .vis (.inl (.inl (.predict _ _))) _ => False
  | .vis _ k => ∀ r, LangTreeNoPredict (k r)

/-- Predicate ruling out raw base `.predict` events in `RaceLangSig M` trees. -/
def RaceTreeNoPredict {M α : Type} [Memory M] :
    ITree (RaceLangSig M) (Except TerminationInfo α) → Prop
  | .ret _ => True
  | .vis (.inl (.inl (.predict _ _))) _ => False
  | .vis _ k => ∀ r, RaceTreeNoPredict (k r)

/-- Pending-step list invariant: every active mid-step continuation has no raw base `.predict`. -/
def PendingListNoPredict {M : Type} [Memory M] (ps : SpecList (Option (PendingStep M))) : Prop :=
  ∀ p ∈ ps, match p with | none => True | some k => RaceTreeNoPredict k

/-- Machine-level inductive invariant guaranteeing finite branching of `Machine.step`. -/
def _root_.MiniRust.Machine.PendingNoPredict {M : Type} [Memory M] (m : Machine M) : Prop :=
  PendingListNoPredict m.pending

private theorem pendingListNoPredict_push_none {M : Type} [Memory M]
    {ps : SpecList (Option (PendingStep M))} (h : PendingListNoPredict ps) :
    PendingListNoPredict (SpecList.push ps none) := by
  intro p hp
  simp only [SpecList.push, List.mem_append, List.mem_singleton] at hp
  rcases hp with h1 | rfl
  · exact h p h1
  · trivial

private theorem pendingListNoPredict_set {M : Type} [Memory M]
    {ps : SpecList (Option (PendingStep M))} (h : PendingListNoPredict ps)
    (i : Nat) (v : Option (PendingStep M))
    (hv : match v with | none => True | some k => RaceTreeNoPredict k) :
    PendingListNoPredict (ps.set i v) := by
  intro p hp
  rcases List.mem_or_eq_of_mem_set hp with h1 | rfl
  · exact h p h1
  · exact hv

theorem expandNonAtomic_noPredict {M α : Type} [inst : Memory M]
    (t : ITree (LangStepSig M) (Except TerminationInfo α))
    (h : LangTreeNoPredict t) :
    RaceTreeNoPredict (expandNonAtomic t) := by
  induction t with
  | ret _ => trivial
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | castq⟩)
    · cases bq with
      | predict _ _ => exact False.elim h
      | panic _ | write _ _ | pick _ _ _ =>
        intro r; exact ih r (h r)
    · intro r; exact ih r (h r)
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

section StepLangNoPredict

private theorem langTreeNoPredict_pure {M α : Type} [Memory M] (a : α) :
    LangTreeNoPredict (Pure.pure a : LangStepM M α).run := trivial

private theorem langTreeNoPredict_throwUb {M α : Type} [Memory M] (msg : String) :
    LangTreeNoPredict (MiniRust.throwUb msg : LangStepM M α).run := trivial

private theorem langTreeNoPredict_throw {M α : Type} [Memory M] (info : TerminationInfo) :
    LangTreeNoPredict (MonadExceptOf.throw info : LangStepM M α).run := trivial

private theorem langTreeNoPredict_ensureElseUb {M : Type} [Memory M] (c : Bool) (msg : String) :
    LangTreeNoPredict (ensureElseUb (m := LangStepM M) c msg).run := by
  unfold ensureElseUb; split <;> trivial

private theorem langTreeNoPredict_throwUb_bind {M α β : Type} [Memory M]
    (msg : String) (f : α → LangStepM M β) :
    LangTreeNoPredict ((MiniRust.throwUb msg : LangStepM M α) >>= f).run := trivial

private theorem langTreeNoPredict_bind {M α β : Type} [Memory M]
    (m : LangStepM M α) (f : α → LangStepM M β)
    (hm : LangTreeNoPredict m.run) (hf : ∀ a, LangTreeNoPredict (f a).run) :
    LangTreeNoPredict (m >>= f).run := by
  have aux : ∀ t : ITree (LangStepSig M) (Except TerminationInfo α),
      LangTreeNoPredict t → LangTreeNoPredict (ITree.bind t (ExceptT.bindCont f)) := by
    intro t ht
    induction t with
    | ret res =>
      cases res with
      | ok a => exact hf a
      | error _ => trivial
    | vis q k ih =>
      rcases q with (⟨bq | cq⟩ | ⟨mq | castq⟩)
      · cases bq with
        | predict _ _ => exact False.elim ht
        | panic _ | write _ _ | pick _ _ _ => intro r; exact ih r (ht r)
      · intro r; exact ih r (ht r)
      · intro r; exact ih r (ht r)
      · intro r; exact ih r (ht r)
  exact aux m.run hm

private theorem langTreeNoPredict_liftM_panic {M α : Type} [Memory M] (p : PanicM α) :
    LangTreeNoPredict (liftM p : LangStepM M α).run := by
  cases p with
  | ret _ => trivial
  | vis q _ => cases q; intro r; exact Empty.elim r

private theorem langTreeNoPredict_liftM_resultPanic {M α : Type} [Memory M] (r : ResultPanicM α) :
    LangTreeNoPredict (liftM r : LangStepM M α).run := by
  change LangTreeNoPredict (ITree.liftPanic r.run)
  cases r.run with
  | ret _ => trivial
  | vis q _ => cases q; intro e; exact Empty.elim e

private theorem langTreeNoPredict_triggerMem {M : Type} [inst : Memory M]
    (q : MemReq inst.Provenance inst.FrameExtra) :
    LangTreeNoPredict (triggerMem (M := M) q).run := fun _ => trivial

private theorem langTreeNoPredict_triggerCast {M : Type} [inst : Memory M]
    (q : CastReq inst.Provenance) :
    LangTreeNoPredict (triggerCast (M := M) q).run := fun _ => trivial

private theorem langTreeNoPredict_triggerConcLang {M : Type} [Memory M]
    (q : ConcReq M) :
    LangTreeNoPredict (triggerConcLang q).run := fun _ => trivial

private theorem langTreeNoPredict_liftSpecLang_bind {M α β : Type} [inst : Memory M]
    (t : NdResultM inst.Provenance α) (f : α → NdResultM inst.Provenance β)
    (ht : LangTreeNoPredict (liftSpecLang (M := M) t).run)
    (hf : ∀ a, LangTreeNoPredict (liftSpecLang (M := M) (f a)).run) :
    LangTreeNoPredict (liftSpecLang (M := M) (t >>= f)).run := by
  have aux : ∀ tr : SpecTree inst.Provenance (Except TerminationInfo α),
      LangTreeNoPredict (ITree.inl (ITree.inl tr) : ITree (LangStepSig M) (Except TerminationInfo α)) →
      LangTreeNoPredict (ITree.inl (ITree.inl (ITree.bind tr (ExceptT.bindCont f))) :
        ITree (LangStepSig M) (Except TerminationInfo β)) := by
    intro tr htr
    induction tr with
    | ret res =>
      cases res with
      | ok a => exact hf a
      | error _ => trivial
    | vis q k ih =>
      cases q with
      | predict _ _ => exact False.elim htr
      | panic _ | write _ _ | pick _ _ _ => intro r; exact ih r (htr r)
  exact aux t.run ht

private theorem langTreeNoPredict_liftSpecLang_forIn {M α σ : Type} [inst : Memory M]
    (xs : List α) (init : σ) (body : α → σ → NdResultM inst.Provenance (ForInStep σ))
    (hbody : ∀ a s, LangTreeNoPredict (liftSpecLang (M := M) (body a s)).run) :
    LangTreeNoPredict (liftSpecLang (M := M) (ForIn.forIn xs init body)).run := by
  dsimp only [ForIn.forIn, List.forIn']
  have hloop : ∀ (l : List α) (b : σ) (hl : ∃ bs, bs ++ l = xs),
      LangTreeNoPredict (liftSpecLang (M := M) (List.forIn'.loop xs (fun a _ s => body a s) l b hl)).run := by
    intro l
    induction l with
    | nil => intro _ _; trivial
    | cons a rest ih =>
      intro b hl
      dsimp only [List.forIn'.loop]
      refine langTreeNoPredict_liftSpecLang_bind _ _ (hbody a b) fun step => ?_
      cases step with
      | done _ => trivial
      | yield b' => exact ih b' _
  exact hloop xs init ⟨[], rfl⟩

private theorem langTreeNoPredict_evalPrint {M : Type} [inst : Memory M]
    (stream : DynWrite) (arguments : SpecList (Value inst.Provenance × Ty)) :
    LangTreeNoPredict (liftSpecLang (M := M) (GlobalEnv.evalPrint stream arguments)).run := by
  unfold GlobalEnv.evalPrint
  refine langTreeNoPredict_liftSpecLang_bind _ _
    (langTreeNoPredict_liftSpecLang_forIn arguments PUnit.unit _ fun ⟨arg, _⟩ _ => ?_) fun _ => trivial
  cases arg with
  | Int _ | Bool _ =>
    refine langTreeNoPredict_liftSpecLang_bind _ _ (fun () => trivial) fun _ => trivial
  | Ptr _ | Tuple _ | Union _ | Variant _ _ =>
    refine langTreeNoPredict_liftSpecLang_bind _ _ trivial fun _ => trivial

private theorem langTreeNoPredict_list_forIn {M α σ : Type} [Memory M]
    (xs : List α) (init : σ) (body : α → σ → LangStepM M (ForInStep σ))
    (hbody : ∀ a s, LangTreeNoPredict (body a s).run) :
    LangTreeNoPredict (ForIn.forIn xs init body).run := by
  dsimp only [ForIn.forIn, List.forIn']
  have hloop : ∀ (l : List α) (b : σ) (hl : ∃ bs, bs ++ l = xs),
      LangTreeNoPredict (List.forIn'.loop xs (fun a _ s => body a s) l b hl).run := by
    intro l
    induction l with
    | nil => intro _ _; trivial
    | cons a rest ih =>
      intro b hl
      dsimp only [List.forIn'.loop]
      refine langTreeNoPredict_bind _ _ (hbody a b) fun step => ?_
      cases step with
      | done _ => trivial
      | yield b' => exact ih b' _
  exact hloop xs init ⟨[], rfl⟩

private theorem langTreeNoPredict_specList_mapStateM {M S A B : Type} [Memory M]
    (xs : SpecList A) (s : S) (f : A → S → LangStepM M (B × S))
    (hf : ∀ a s0, LangTreeNoPredict (f a s0).run) :
    LangTreeNoPredict (SpecList.mapStateM xs s f).run := by
  induction xs generalizing s with
  | nil => trivial
  | cons a rest ih =>
    unfold SpecList.mapStateM
    refine langTreeNoPredict_bind _ _ (hf a s) fun (_, s1) =>
      langTreeNoPredict_bind _ _ (ih s1) fun _ => trivial

private theorem langTreeNoPredict_decodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → Size → LangStepM M (SpecList (AbstractByte inst.Provenance)))
    (hacc : ∀ o s, LangTreeNoPredict (accessor o s).run) :
    ∀ d, LangTreeNoPredict (decodeDiscriminant T accessor d).run
  | .Known _ => by unfold decodeDiscriminant; trivial
  | .Invalid => by unfold decodeDiscriminant; trivial
  | .Branch offset value_type fallback children => by
    rw [decodeDiscriminant.eq_3]
    refine langTreeNoPredict_bind _ _ (hacc offset value_type.size) fun _ =>
      langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun res => ?_
    cases res with
    | none => trivial
    | some val =>
      dsimp only
      cases hfind : children.entries.find? (fun ((start, «end»), _) => start ≤ val && val < «end») with
      | none => exact langTreeNoPredict_decodeDiscriminant T accessor hacc fallback
      | some p =>
        cases p with
        | mk rng child =>
          have _hent := SpecMap.entries_sizeOf_lt children
          have _hlt : sizeOf (rng, child) < sizeOf children.entries := by
            have hmem := List.mem_of_find?_eq_some hfind
            exact List.sizeOf_lt_of_mem hmem
          exact langTreeNoPredict_decodeDiscriminant T accessor hacc child
termination_by d => sizeOf d
decreasing_by
  all_goals
    try simp only [Prod.mk.sizeOf_spec] at *
    simp_wf; omega

private theorem langTreeNoPredict_encodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → SpecList (AbstractByte inst.Provenance) → LangStepM M Unit)
    (hacc : ∀ o bs, LangTreeNoPredict (accessor o bs).run)
    (tagger : SpecMap Offset (IntType × Int)) :
    LangTreeNoPredict (encodeDiscriminant T accessor tagger).run := by
  unfold encodeDiscriminant
  refine langTreeNoPredict_bind _ _ ?_ (fun _ => trivial)
  apply langTreeNoPredict_list_forIn
  intro ⟨o, vt, v⟩ _
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun bytes =>
    langTreeNoPredict_bind _ _ (hacc o bytes) fun () => trivial

local macro "prove_np" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply langTreeNoPredict_pure
    | apply langTreeNoPredict_bind
    | apply langTreeNoPredict_evalPrint
    | apply langTreeNoPredict_liftM_panic
    | apply langTreeNoPredict_liftM_resultPanic
    | apply langTreeNoPredict_throwUb
    | apply langTreeNoPredict_throw
    | apply langTreeNoPredict_ensureElseUb
    | apply langTreeNoPredict_triggerMem
    | apply langTreeNoPredict_triggerCast
    | apply langTreeNoPredict_triggerConcLang
    | apply langTreeNoPredict_list_forIn
    | apply langTreeNoPredict_specList_mapStateM
    | split
    | intro _))

private theorem langTreeNoPredict_signedDereferenceableLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Int) :
    LangTreeNoPredict (signedDereferenceableLang (M := M) ptr len).run := by
  unfold signedDereferenceableLang; prove_np

private theorem langTreeNoPredict_deinitLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    LangTreeNoPredict (deinitLang (M := M) ptr len align).run := by
  unfold deinitLang; prove_np

private theorem langTreeNoPredict_storageDeadLang {M : Type} [Memory M]
    (self : StackFrame M) (loc : LocalName) :
    LangTreeNoPredict (self.storageDeadLang loc).run := by
  unfold StackFrame.storageDeadLang; prove_np

private theorem langTreeNoPredict_storageLiveLang {M : Type} [Memory M]
    (self : StackFrame M) (loc : LocalName) :
    LangTreeNoPredict (self.storageLiveLang loc).run := by
  unfold StackFrame.storageLiveLang
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_storageDeadLang self loc) fun _ => ?_
  prove_np

private theorem langTreeNoPredict_teardownLocalsLang {M : Type} [Memory M]
    (frame : StackFrame M) :
    LangTreeNoPredict frame.teardownLocalsLang.run := by
  unfold StackFrame.teardownLocalsLang
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_list_forIn _ _ _ fun _ _ =>
    langTreeNoPredict_bind _ _ (langTreeNoPredict_storageDeadLang _ _) fun _ => trivial) fun _ =>
    langTreeNoPredict_triggerMem _

private theorem langTreeNoPredict_checkPtrDerefLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    LangTreeNoPredict (self.checkPtrDerefLang ptr ptr_ty).run := by
  unfold GlobalEnv.checkPtrDerefLang; cases ptr_ty <;> prove_np

mutual
  private theorem langTreeNoPredict_checkValueDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) (value : Value inst.Provenance) (ty : Ty) :
      LangTreeNoPredict (self.checkValueDerefLang value ty).run := by
    cases ty with
    | PatternedPrim innerTy _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;>
        exact langTreeNoPredict_checkValueDerefLang self _ innerTy
    | Ptr ptr_ty =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langTreeNoPredict_checkPtrDerefLang self _ _ | exact langTreeNoPredict_liftM_panic _
    | Tuple sized_fields _ unsized_opt =>
      cases value <;> cases unsized_opt <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langTreeNoPredict_checkTupleFieldsDerefLang self _ _ | exact langTreeNoPredict_liftM_panic _
    | Array elem _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langTreeNoPredict_checkArrayValsDerefLang self _ _ | exact langTreeNoPredict_liftM_panic _
    | Enum variants _ _ _ _ =>
      cases value with
      | Variant d data =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; dsimp only
        cases hvar : variants.get d with
        | none => exact langTreeNoPredict_throwUb _
        | some v =>
          cases v with
          | mk vty _ =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact langTreeNoPredict_checkValueDerefLang self data vty
      | Ptr _ | Tuple _ | Int _ | Bool | Union _ =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; exact langTreeNoPredict_liftM_panic _
    | Int _ | Bool | Union _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact langTreeNoPredict_liftM_panic _
    | Slice _ | TraitObject _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> exact langTreeNoPredict_liftM_panic _
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoPredict_checkTupleFieldsDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)),
        LangTreeNoPredict (self.checkTupleFieldsDerefLang vals fields).run
    | [], _ => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | _ :: _, [] => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | v :: vs, (_, fty) :: rest => by
      rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_checkValueDerefLang self v fty) fun _ =>
        langTreeNoPredict_checkTupleFieldsDerefLang self vs rest
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoPredict_checkArrayValsDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) (elem : Ty) (vals : List (Value inst.Provenance)) :
      LangTreeNoPredict (self.checkArrayValsDerefLang elem vals).run := by
    cases vals <;> rw [GlobalEnv.checkArrayValsDerefLang.eq_def] <;> prove_np
    · exact langTreeNoPredict_checkValueDerefLang self _ elem
    · exact langTreeNoPredict_checkArrayValsDerefLang self elem _
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

private theorem langTreeNoPredict_typedStoreLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangTreeNoPredict (self.typedStoreLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreLang; prove_np

private theorem langTreeNoPredict_typedStoreUnwrapLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangTreeNoPredict (self.typedStoreUnwrapLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreUnwrapLang; prove_np

private theorem langTreeNoPredict_typedLoadLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangTreeNoPredict (self.typedLoadLang ptr ty align atomicity).run := by
  unfold GlobalEnv.typedLoadLang; prove_np
  exact langTreeNoPredict_checkValueDerefLang self _ _

private theorem langTreeNoPredict_transmuteLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (val : Value inst.Provenance) (type1 type2 : Ty) :
    LangTreeNoPredict (self.transmuteLang val type1 type2).run := by
  unfold GlobalEnv.transmuteLang; prove_np
  exact langTreeNoPredict_checkValueDerefLang self _ _

private theorem langTreeNoPredict_ptrOffsetInboundsLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (offset : Int) :
    LangTreeNoPredict (self.ptrOffsetInboundsLang ptr offset).run := by
  unfold GlobalEnv.ptrOffsetInboundsLang
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_signedDereferenceableLang ptr offset) fun _ => ?_
  prove_np

local macro "prove_np_env" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply langTreeNoPredict_pure
    | apply langTreeNoPredict_bind
    | apply langTreeNoPredict_evalPrint
    | apply langTreeNoPredict_liftM_panic
    | apply langTreeNoPredict_liftM_resultPanic
    | apply langTreeNoPredict_throwUb
    | apply langTreeNoPredict_throw
    | apply langTreeNoPredict_ensureElseUb
    | apply langTreeNoPredict_triggerMem
    | apply langTreeNoPredict_triggerCast
    | apply langTreeNoPredict_triggerConcLang
    | apply langTreeNoPredict_list_forIn
    | apply langTreeNoPredict_specList_mapStateM
    | apply langTreeNoPredict_signedDereferenceableLang
    | apply langTreeNoPredict_deinitLang
    | apply langTreeNoPredict_storageDeadLang
    | apply langTreeNoPredict_storageLiveLang
    | apply langTreeNoPredict_teardownLocalsLang
    | apply langTreeNoPredict_checkPtrDerefLang
    | apply langTreeNoPredict_checkValueDerefLang
    | apply langTreeNoPredict_typedStoreLang
    | apply langTreeNoPredict_typedStoreUnwrapLang
    | apply langTreeNoPredict_typedLoadLang
    | apply langTreeNoPredict_transmuteLang
    | apply langTreeNoPredict_ptrOffsetInboundsLang
    | split
    | intro _))

private theorem langTreeNoPredict_evalCastOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : CastOp) (x : Value inst.Provenance × Ty) :
    LangTreeNoPredict (self.evalCastOpLang op x).run := by
  unfold GlobalEnv.evalCastOpLang; cases op <;> dsimp only <;> prove_np_env

private theorem langTreeNoPredict_evalUnOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : UnOp) (x : Value inst.Provenance × Ty) :
    LangTreeNoPredict (self.evalUnOpLang op x).run := by
  unfold GlobalEnv.evalUnOpLang
  cases op <;> dsimp only <;> first | exact langTreeNoPredict_evalCastOpLang self _ _ | prove_np_env

private theorem langTreeNoPredict_evalBinOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : BinOp) (x y : Value inst.Provenance × Ty) :
    LangTreeNoPredict (self.evalBinOpLang op x y).run := by
  unfold GlobalEnv.evalBinOpLang; cases op <;> dsimp only <;> prove_np_env

private theorem langTreeNoPredict_placeLoadLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    LangTreeNoPredict (self.placeLoadLang place ty).run := by
  unfold GlobalEnv.placeLoadLang; prove_np_env

private theorem langTreeNoPredict_placeStoreLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    LangTreeNoPredict (self.placeStoreLang place val ty).run := by
  unfold GlobalEnv.placeStoreLang; prove_np_env

private theorem langTreeNoPredict_prepareForInplacePassingLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    LangTreeNoPredict (self.prepareForInplacePassingLang place ty).run := by
  unfold GlobalEnv.prepareForInplacePassingLang; prove_np_env

private theorem langTreeNoPredict_createFrameLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (func : Function) (pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    LangTreeNoPredict (self.createFrameLang func pop_action caller_conv caller_ret_ty caller_args).run := by
  unfold GlobalEnv.createFrameLang
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_storageLiveLang _ _) fun _ => ?_
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_list_forIn _ _ _ fun _ _ => by dsimp only; prove_np_env) fun _ => ?_
  dsimp only; prove_np_env

private theorem langTreeNoPredict_loadRawDataLang {M : Type} [inst : Memory M]
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    LangTreeNoPredict (GlobalEnv.loadRawDataLang (M := M) ptr ptr_ty).run := by
  unfold GlobalEnv.loadRawDataLang; prove_np

local macro "prove_np_fast" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply langTreeNoPredict_pure
    | apply langTreeNoPredict_bind
    | apply langTreeNoPredict_liftM_panic
    | apply langTreeNoPredict_liftM_resultPanic
    | apply langTreeNoPredict_throwUb
    | apply langTreeNoPredict_throw
    | apply langTreeNoPredict_triggerMem
    | apply langTreeNoPredict_triggerCast
    | apply langTreeNoPredict_typedStoreLang
    | apply langTreeNoPredict_typedLoadLang
    | split
    | intro _))

private theorem langTreeNoPredict_evalSharedIntrinsicLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (intrinsic : IntrinsicOp)
    (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    LangTreeNoPredict (self.evalSharedIntrinsicLang intrinsic arguments ret_ty).run := by
  unfold GlobalEnv.evalSharedIntrinsicLang
  cases intrinsic
  case Exit => unfold GlobalEnv.exitLang; prove_np
  case Abort => unfold MiniRust.throwAbort; prove_np
  case PrintStdout => dsimp only; prove_np
  case PrintStderr => dsimp only; prove_np
  case AtomicCompareExchange =>
    dsimp only
    split; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; rotate_left; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; · exact trivial
    split; rotate_left; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_triggerMem _) fun _ => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun o => ?_
    cases o with
    | none => dsimp only; exact langTreeNoPredict_liftM_panic _
    | some _ => exact trivial
  case AtomicFetchAndOp _ =>
    dsimp only
    split; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; rotate_left; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; · exact trivial
    split; rotate_left; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_triggerMem _) fun _ => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun o => ?_
    cases o with
    | none => dsimp only; exact langTreeNoPredict_liftM_panic _
    | some _ => exact trivial
  all_goals
    dsimp only; prove_np_fast <;>
      first
      | exact langTreeNoPredict_loadRawDataLang _ _
      | exact langTreeNoPredict_checkValueDerefLang self _ _

private theorem langTreeNoPredict_specList_mutateAtM {M T O : Type} [Memory M]
    (l : SpecList T) (i : Int) (f : T → LangStepM M (O × T))
    (hf : ∀ x, LangTreeNoPredict (f x).run) :
    LangTreeNoPredict (SpecList.mutateAtM l i f).run := by
  unfold SpecList.mutateAtM; prove_np; exact hf _

private theorem langTreeNoPredict_mutateCurStack {M α : Type} [Memory M]
    (self : Thread M) (f : SpecList (StackFrame M) → LangStepM M (α × SpecList (StackFrame M)))
    (hf : ∀ s, LangTreeNoPredict (f s).run) :
    LangTreeNoPredict (self.mutateCurStack f).run := by
  unfold Thread.mutateCurStack; prove_np; exact hf _

private theorem langTreeNoPredict_mutateCurFrame {M α : Type} [Memory M]
    (self : Thread M) (f : StackFrame M → LangStepM M (α × StackFrame M))
    (hf : ∀ fr, LangTreeNoPredict (f fr).run) :
    LangTreeNoPredict (self.mutateCurFrame f).run := by
  unfold Thread.mutateCurFrame
  split
  · exact langTreeNoPredict_liftM_panic _
  · exact langTreeNoPredict_bind _ _ (langTreeNoPredict_specList_mutateAtM _ _ f hf) fun _ => trivial

private theorem langTreeNoPredict_evalPlaceIndexTail {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (thin_ptr : ThinPointer inst.Provenance)
    (metaOpt : Option (PointerMeta inst.Provenance)) (aligned : Bool)
    (ty : Ty) (index : Int) (self2 : Thread M) (elem_ty : Ty) (count : Int) :
    LangTreeNoPredict (ExceptT.run (do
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
  · exact langTreeNoPredict_throwUb _
  · prove_np_env

mutual
  private theorem langTreeNoPredict_evalValueLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : ValueExpr) :
      LangTreeNoPredict (self.evalValueLang env val).run := by
    cases val with
    | Constant _ _ => rw [Thread.evalValueLang.eq_def]; dsimp only; prove_np_env
    | Tuple exprs _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueListLang self env exprs) fun _ => trivial
    | Union _ expr _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only; prove_np_env
      exact langTreeNoPredict_evalValueLang self env expr
    | Variant _ data _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only; prove_np_env
      exact langTreeNoPredict_evalValueLang self env data
    | GetDiscriminant placeExpr =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env placeExpr) fun ((place, ty), _) => ?_
      cases ty with
      | Enum _ _ discriminator _ _ =>
        dsimp only; split
        · exact langTreeNoPredict_throwUb _
        · refine langTreeNoPredict_bind _ _ (langTreeNoPredict_decodeDiscriminant inst.T _ (fun _ _ => by prove_np_env) discriminator) fun discOpt => ?_
          cases discOpt <;> trivial
      | Int _ | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ | Slice _ | TraitObject _ | PatternedPrim _ _ =>
        exact langTreeNoPredict_liftM_panic _
    | Load source =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env source) fun ((place, ty), _) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_placeLoadLang env place ty) fun _ => trivial
    | AddrOf target _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env target) fun _ => ?_
      prove_np_env
      apply langTreeNoPredict_mutateCurFrame; intro _; prove_np
    | UnOp op operand =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self env operand) fun (v, _) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_evalUnOpLang env op v) fun _ => trivial
    | BinOp op left right =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self env left) fun (lv, self1) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self1 env right) fun (rv, _) =>
          langTreeNoPredict_bind _ _ (langTreeNoPredict_evalBinOpLang env op lv rv) fun _ => trivial

  private theorem langTreeNoPredict_evalValueListLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (exprs : List ValueExpr), LangTreeNoPredict (self.evalValueListLang env exprs).run
    | [] => by rw [Thread.evalValueListLang.eq_def]; trivial
    | e :: rest => by
      rw [Thread.evalValueListLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self env e) fun (_, self1) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueListLang self1 env rest) fun _ => trivial

  private theorem langTreeNoPredict_evalPlaceLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (place : PlaceExpr) :
      LangTreeNoPredict (self.evalPlaceLang env place).run := by
    cases place with
    | Local _ => rw [Thread.evalPlaceLang.eq_def]; dsimp only; prove_np_env
    | Deref operand _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self env operand) fun _ => ?_
      prove_np_env
    | Field rootExpr _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env rootExpr) fun _ => ?_
      prove_np_env
    | Index rootExpr indexExpr =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env rootExpr) fun ((root, ty), self1) => ?_
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self1 env indexExpr) fun ((idxVal, _), self2) => ?_
      cases idxVal with
      | Int index =>
        dsimp only
        cases ty with
        | Array elem count =>
          exact langTreeNoPredict_evalPlaceIndexTail env root.ptr.thin_pointer root.ptr.metadata
            root.aligned (elem.Array count) index self2 elem count
        | Slice elem =>
          dsimp only
          cases root.ptr.metadata with
          | none => intro r; exact Empty.elim r
          | some m =>
            cases m with
            | ElementCount count =>
              exact langTreeNoPredict_evalPlaceIndexTail env root.ptr.thin_pointer
                (some (.ElementCount count)) root.aligned elem.Slice index self2 elem count
            | VTablePointer _ => intro r; exact Empty.elim r
        | Int _ | Bool | Ptr _ | Tuple _ _ _ | Union _ | Enum _ _ _ _ _ | TraitObject _ | PatternedPrim _ _ =>
          intro r; exact Empty.elim r
      | Bool | Union _ | Ptr _ | Tuple _ | Variant _ _ =>
        exact langTreeNoPredict_liftM_panic _
    | Downcast rootExpr _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env rootExpr) fun _ => ?_
      prove_np_env
end

mutual
  private theorem langTreeNoPredict_retagValLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool) :
      LangTreeNoPredict (self.retagValLang env val ty fn_entry).run := by
    cases ty with
    | Int _ | Bool | Union _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact langTreeNoPredict_liftM_panic _
    | Ptr _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | exact trivial
        | exact langTreeNoPredict_liftM_panic _
        | (prove_np; apply langTreeNoPredict_mutateCurFrame; intro _; prove_np)
    | PatternedPrim innerTy _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact langTreeNoPredict_retagValLang self env _ innerTy fn_entry
    | Tuple sized_fields _ _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | (exact langTreeNoPredict_bind _ _ (langTreeNoPredict_retagTupleFieldsLang self env _ sized_fields fn_entry) fun _ => trivial)
        | prove_np
    | Array elem _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | (exact langTreeNoPredict_bind _ _ (langTreeNoPredict_retagArrayValsLang self env _ elem fn_entry) fun _ => trivial)
        | prove_np
    | Enum variants _ _ _ _ =>
      cases val with
      | Variant d data =>
        rw [Thread.retagValLang.eq_def]; dsimp only
        cases hvar : variants.get d with
        | none => exact langTreeNoPredict_liftM_panic _
        | some v =>
          cases v with
          | mk vty _ =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact langTreeNoPredict_bind _ _ (langTreeNoPredict_retagValLang self env data vty fn_entry) fun _ => trivial
      | Int _ | Bool | Union _ | Ptr _ | Tuple _ =>
        rw [Thread.retagValLang.eq_def]; dsimp only; prove_np
    | Slice _ | TraitObject _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;> prove_np
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoPredict_retagTupleFieldsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)) (fn_entry : Bool),
        LangTreeNoPredict (self.retagTupleFieldsLang env vals fields fn_entry).run
    | [], _, _ => by rw [Thread.retagTupleFieldsLang.eq_def]; trivial
    | _ :: _, [], _ => by rw [Thread.retagTupleFieldsLang.eq_def]; trivial
    | v :: vs, (_, fty) :: fs, fn_entry => by
      rw [Thread.retagTupleFieldsLang.eq_def]; dsimp only
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_retagValLang self env v fty fn_entry) fun (_, self1) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_retagTupleFieldsLang self1 env vs fs fn_entry) fun _ => trivial
  termination_by _ fields _ => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoPredict_retagArrayValsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (vals : List (Value inst.Provenance)) (elem : Ty)
      (fn_entry : Bool) :
      LangTreeNoPredict (self.retagArrayValsLang env vals elem fn_entry).run := by
    cases vals <;> rw [Thread.retagArrayValsLang.eq_def] <;> dsimp only
    · trivial
    · exact langTreeNoPredict_bind _ _ (langTreeNoPredict_retagValLang self env _ elem fn_entry) fun (_, self1) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_retagArrayValsLang self1 env _ elem fn_entry) fun _ => trivial
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

private theorem langTreeNoPredict_evalStatementLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (stmt : Statement) :
    LangTreeNoPredict (self.evalStatementLang env stmt).run := by
  unfold Thread.evalStatementLang
  cases stmt with
  | Assign dst src =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env dst) fun ((place, ty), self1) =>
      langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self1 env src) fun ((val, _), _) =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_placeStoreLang env place val ty) fun _ => trivial
  | PlaceMention p =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env p) fun _ => trivial
  | SetDiscriminant dst value =>
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env dst) fun ((place, ty), _) => ?_
    cases ty with
    | Enum variants _ _ _ _ =>
      dsimp only; split
      · exact langTreeNoPredict_throwUb _
      · cases variants.get value with
        | none => exact langTreeNoPredict_liftM_panic _
        | some variant =>
          exact langTreeNoPredict_bind _ _ (langTreeNoPredict_encodeDiscriminant inst.T _ (fun _ _ => by prove_np_env) variant.tagger) fun _ => trivial
    | Int _ | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ | Slice _ | TraitObject _ | PatternedPrim _ _ =>
      exact langTreeNoPredict_liftM_panic _
  | Validate place fn_entry =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env place) fun ((p, ty), self1) =>
      langTreeNoPredict_bind _ _ (langTreeNoPredict_placeLoadLang env p ty) fun val0 =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_retagValLang self1 env val0 ty fn_entry) fun (val1, _) =>
          langTreeNoPredict_bind _ _ (langTreeNoPredict_placeStoreLang env p val1 ty) fun _ => trivial
  | Deinit place =>
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env place) fun _ => ?_
    prove_np_env
  | StorageLive _ =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_mutateCurFrame self _ fun _ => by prove_np_env) fun _ => trivial
  | StorageDead _ =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_mutateCurFrame self _ fun _ => by prove_np_env) fun _ => trivial

private theorem langTreeNoPredict_evalIntrinsicLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (intrinsic : IntrinsicOp)
    (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    LangTreeNoPredict (self.evalIntrinsicLang env intrinsic arguments ret_ty).run := by
  unfold Thread.evalIntrinsicLang
  cases intrinsic with
  | Lock lk => cases lk <;> dsimp only <;> prove_np
  | Spawn =>
    dsimp only; split
    · exact langTreeNoPredict_throwUb _
    · refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun _ =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_resultPanic _) fun _ =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun (_, data_ptr_ty) => ?_
      cases data_ptr_ty <;> dsimp only
      all_goals try exact langTreeNoPredict_throwUb _
      cases ret_ty <;> dsimp only
      all_goals try exact langTreeNoPredict_throwUb _
      exact langTreeNoPredict_bind _ _ (langTreeNoPredict_createFrameLang env _ _ _ _ _) fun _ => by prove_np
  | Join => dsimp only; prove_np
  | GetUnwindPayload => dsimp only; prove_np
  | _ =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalSharedIntrinsicLang env _ arguments ret_ty) fun _ => trivial

private theorem langTreeNoPredict_evalArgumentLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (arg : ArgumentExpr) :
    LangTreeNoPredict (self.evalArgumentLang env arg).run := by
  unfold Thread.evalArgumentLang
  cases arg with
  | ByValue v => exact langTreeNoPredict_evalValueLang self env v
  | InPlace p =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env p) fun ((place, ty), _) =>
      langTreeNoPredict_bind _ _ (langTreeNoPredict_placeLoadLang env place ty) fun _ =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_prepareForInplacePassingLang env place ty) fun _ => trivial

private theorem langTreeNoPredict_evalCallLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value inst.Provenance × Ty))
    (caller_ret : Place inst.Provenance × Ty) (next_block unwind_block : Option BbName) :
    LangTreeNoPredict (self.evalCallLang env callee caller_conv arguments caller_ret next_block unwind_block).run := by
  unfold Thread.evalCallLang
  exact langTreeNoPredict_bind _ _ (langTreeNoPredict_createFrameLang env callee _ caller_conv _ arguments) fun _ =>
    langTreeNoPredict_bind _ _ (langTreeNoPredict_mutateCurStack self _ fun _ => trivial) fun _ => trivial

private theorem langTreeNoPredict_evalTerminatorLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (term : Terminator) :
    LangTreeNoPredict (self.evalTerminatorLang env term).run := by
  unfold Thread.evalTerminatorLang
  cases term with
  | Goto _ => exact langTreeNoPredict_liftM_panic _
  | Switch val _ _ =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self env val) fun _ => by prove_np
  | Unreachable => exact langTreeNoPredict_throwUb _
  | Call callee caller_conv arguments ret_expr next_block unwind_block =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env ret_expr) fun ((ret_place, ret_ty), self1) =>
      langTreeNoPredict_bind _ _ (langTreeNoPredict_prepareForInplacePassingLang env ret_place ret_ty) fun _ =>
        langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self1 env callee) fun (_, self2) =>
          langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_resultPanic _) fun _ =>
            langTreeNoPredict_bind _ _ (langTreeNoPredict_specList_mapStateM _ _ _ fun arg th =>
              langTreeNoPredict_evalArgumentLang th env arg) fun _ =>
              langTreeNoPredict_evalCallLang _ _ _ _ _ _ _ _
  | Return =>
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_mutateCurStack self _ fun _ => by prove_np) fun (frame, _) => ?_
    prove_np_env
  | StartUnwind payload _ =>
    exact langTreeNoPredict_bind _ _ (langTreeNoPredict_evalValueLang self env payload) fun _ => by prove_np
  | StopUnwind _ =>
    dsimp only
    cases (SpecList.pop self.unwind_payloads).1 with
    | none => exact langTreeNoPredict_throwUb _
    | some _ => exact langTreeNoPredict_liftM_panic _
  | ResumeUnwind =>
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_mutateCurStack self _ fun _ => by prove_np) fun (frame, _) => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_teardownLocalsLang frame) fun _ => ?_
    cases frame.stack_pop_action with
    | BottomOfStack => exact langTreeNoPredict_throwUb _
    | BackToCaller _ unwind_block _ => cases unwind_block <;> prove_np
  | Intrinsic intrinsic arguments ret_expr next_block =>
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalPlaceLang self env ret_expr) fun ((ret_place, ret_ty), self1) => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_specList_mapStateM _ _ _ fun arg th =>
      langTreeNoPredict_evalValueLang th env arg) fun (evalArgs, self2) => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_evalIntrinsicLang self2 env intrinsic evalArgs ret_ty) fun (val, _) => ?_
    refine langTreeNoPredict_bind _ _ (langTreeNoPredict_placeStoreLang env ret_place val ret_ty) fun _ => ?_
    cases next_block <;> prove_np

theorem stepLang_noPredict {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) :
    LangTreeNoPredict (self.stepLang env).run := by
  unfold Thread.stepLang
  refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun frame =>
    langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun block => ?_
  split
  · exact langTreeNoPredict_evalTerminatorLang self env block.terminator
  · refine langTreeNoPredict_bind _ _ (langTreeNoPredict_liftM_panic _) fun stmt =>
      langTreeNoPredict_bind _ _ (langTreeNoPredict_evalStatementLang self env stmt) fun _ => ?_
    prove_np

end StepLangNoPredict

private theorem throwUb_bind_nd' {Prov α β : Type} (msg : String) (f : α → NdResultM Prov β) :
    ((MiniRust.throwUb msg : NdResultM Prov α) >>= f) = MiniRust.throwUb msg := rfl

private theorem handleMemReq_finitelyBranching {M : Type} [inst : Memory M]
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (shared : SharedMem M) (q : MemReq inst.Provenance inst.FrameExtra) :
    FinitelyBranchingSpecTree (shared.handleMemReq q).run := by
  cases q with
  | allocate kind size align =>
    exact .exceptBind (concurrentMemory_allocate_finitelyBranching halloc shared.mem kind size align) fun _ => .exceptPure _
  | deallocate _ _ _ _ | store _ _ _ _ | load _ _ _ _ | atomicRmw _ _ _ _
  | dereferenceable _ _ | retagPtr _ _ _ _ _ _ | endCall _ | leakCheck =>
    exact .exceptBind (.liftResultPanic _) fun _ => .exceptPure _
  | storeUnwrap _ _ _ _ | isDereferenceable _ _ =>
    exact .exceptBind (.liftPanic_nd _) fun _ => .exceptPure _

private theorem handleRaceMemCastReq_finitelyBranching {M : Type} [inst : Memory M]
    (hcmp : ∀ a b : inst.Provenance, compare a b == .eq → a = b)
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (shared : SharedMem M) (q : (RaceMemCastSig M).Req) :
    FinitelyBranchingSpecTree (shared.handleRaceMemCastReq q).run := by
  rcases q with (rq | cq)
  · cases rq with
    | beginNaStore _ _ _ | beginNaLoad _ _ _ | endAccess _ =>
      exact .exceptBind (.liftResultPanic _) fun _ => .exceptPure _
    | beginNaStoreUnwrap _ _ _ =>
      exact .exceptBind (.liftPanic_nd _) fun _ => .exceptPure _
    | base mq => exact handleMemReq_finitelyBranching halloc shared mq
  · cases cq with
    | expose _ => exact .exceptPure _
    | int2ptr addr =>
      exact .exceptBind (int2ptr_finitelyBranching hcmp shared.intptrcast addr) fun _ => .exceptPure _

private theorem handleConcReq_fb_and_pending {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (hpool : PendingListNoPredict pool.pending) (q : ConcReq M) :
    FinitelyBranchingSpecTree (pool.handleConcReq q).run ∧
    SpecTreePostSat (fun (_, pool') => PendingListNoPredict pool'.pending) (pool.handleConcReq q).run := by
  cases q with
  | spawn _ =>
    unfold SchedulerPool.handleConcReq; dsimp only
    exact ⟨.exceptPure _, pendingListNoPredict_push_none hpool⟩
  | join target =>
    unfold SchedulerPool.handleConcReq; dsimp only
    cases SpecList.get? pool.threads target with
    | none => exact ⟨.throwUb _, trivial⟩
    | some th => dsimp only; cases th.state <;> exact ⟨.exceptPure _, hpool⟩
  | lockCreate =>
    unfold SchedulerPool.handleConcReq; dsimp only
    exact ⟨.exceptPure _, hpool⟩
  | lockAcquire lockId =>
    unfold SchedulerPool.handleConcReq; dsimp only
    cases SpecList.get? pool.locks lockId with
    | none => exact ⟨.throwUb _, trivial⟩
    | some lk =>
      cases lk with
      | Unlocked =>
        exact ⟨.exceptBind (.liftPanic_nd _) fun _ => .exceptPure _,
          SpecTreePostSat.bind_any fun _ => hpool⟩
      | LockedBy _ => exact ⟨.exceptPure _, hpool⟩
  | lockRelease lockId =>
    unfold SchedulerPool.handleConcReq; dsimp only
    cases SpecList.get? pool.locks lockId with
    | none => exact ⟨.throwUb _, trivial⟩
    | some lk =>
      cases lk with
      | Unlocked => exact ⟨.throwUb _, trivial⟩
      | LockedBy tid =>
        by_cases hne : (tid != pool.active_thread) = true
        · simp only [hne, ↓reduceIte, throwUb_bind_nd']
          exact ⟨.throwUb _, trivial⟩
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases hblk : (pool.threads.any fun thread => thread.state == .BlockedOnLock lockId) = true
          · simp only [hblk, ↓reduceIte]
            exact ⟨.exceptBind (.liftSpecTree (.pickInt _ _)) fun _ =>
                .exceptBind (.liftPanic_nd _) fun _ =>
                .exceptBind (.liftPanic_nd _) fun _ => .exceptPure _,
              SpecTreePostSat.bind_any fun _ => SpecTreePostSat.bind_any fun _ =>
                SpecTreePostSat.bind_any fun _ => hpool⟩
          · simp only [hblk, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.exceptBind (.liftPanic_nd _) fun _ => .exceptPure _,
              SpecTreePostSat.bind_any fun _ => hpool⟩
  | finishBottomFrame =>
    unfold SchedulerPool.handleConcReq; dsimp only
    by_cases h0 : (pool.active_thread == 0) = true
    · simp only [h0, ↓reduceIte, throwUb_bind_nd']
      exact ⟨.throwUb _, trivial⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.exceptPure _, hpool⟩

private theorem stepUntilYield_bind_eq {Prov α β : Type}
    (t : SpecTree Prov (Except TerminationInfo α)) (f : α → SpecTree Prov (Except TerminationInfo β)) :
    (t >>= fun
      | .ok a => f a
      | .error info => .ret (.error info)) =
      ITree.bind t (ExceptT.bindCont fun a => ExceptT.mk (f a)) := by
  change ITree.bind t _ = ITree.bind t _
  congr 1; funext x; cases x <;> rfl

private theorem stepUntilYield_fb_and_sat {M : Type} [inst : Memory M]
    (hcmp : ∀ a b : inst.Provenance, compare a b == .eq → a = b)
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (tr : PendingStep M) (htr : RaceTreeNoPredict tr)
    (shared : SharedMem M) (pool : SchedulerPool M)
    (hpool : PendingListNoPredict pool.pending) :
    FinitelyBranchingSpecTree (stepUntilYield tr shared pool) ∧
    SpecTreePostSat (fun (outcome, _, pool') =>
      PendingListNoPredict pool'.pending ∧
      match outcome with | .inl _ => True | .inr k' => RaceTreeNoPredict k')
      (stepUntilYield tr shared pool) := by
  induction tr generalizing shared pool with
  | ret res =>
    cases res with
    | ok th => exact ⟨.ret _, ⟨hpool, trivial⟩⟩
    | error info => exact ⟨.ret _, trivial⟩
  | vis q k ih =>
    rcases q with (⟨bq | rcq⟩ | rq)
    · cases bq with
      | predict _ _ => exact False.elim htr
      | panic msg => exact ⟨.panic msg _, fun r => Empty.elim r⟩
      | write st txt =>
        have h1 := ih () (htr ()) shared pool hpool
        exact ⟨.write st txt _ h1.1, fun () => h1.2⟩
      | pick dom distr pred =>
        have h1 := fun x => ih x (htr x) shared pool hpool
        exact ⟨.pick dom distr pred _ (fun x => (h1 x).1), fun x => (h1 x).2⟩
    · cases rcq with
      | yield => exact ⟨.ret _, ⟨hpool, htr ()⟩⟩
      | base cq =>
        have hsu : stepUntilYield (.vis (.inl (.inr (.base cq))) k) shared pool =
            ITree.bind (pool.handleConcReq cq).run
              (ExceptT.bindCont fun (resp, pool') => ExceptT.mk (stepUntilYield (k resp) shared pool')) := by
          erw [stepUntilYield.eq_def]
          dsimp only
          change ITree.bind (pool.handleConcReq cq).run _ = ITree.bind (pool.handleConcReq cq).run _
          congr 1; funext x; cases x <;> rfl
        erw [hsu]
        have hc := handleConcReq_fb_and_pending pool hpool cq
        constructor
        · exact hc.1.bind_of hc.2 (fun e => .ret (Except.error e)) fun (resp, pool') hp' =>
            (ih resp (htr resp) shared pool' hp').1
        · exact SpecTreePostSat.bind_raw_of hc.2 (fun _ => trivial) fun (resp, pool') hp' =>
            (ih resp (htr resp) shared pool' hp').2
    · have hsu : stepUntilYield (.vis (.inr rq) k) shared pool =
          ITree.bind (shared.handleRaceMemCastReq rq).run
            (ExceptT.bindCont fun (resp, shared') => ExceptT.mk (stepUntilYield (k resp) shared' pool)) := by
        erw [stepUntilYield.eq_def]
        dsimp only
        change ITree.bind (shared.handleRaceMemCastReq rq).run _ = ITree.bind (shared.handleRaceMemCastReq rq).run _
        congr 1; funext x; cases x <;> rfl
      erw [hsu]
      have hr := handleRaceMemCastReq_finitelyBranching hcmp halloc shared rq
      constructor
      · exact hr.bind fun
          | .error e => .ret (Except.error e)
          | .ok (resp, shared') => (ih resp (htr resp) shared' pool hpool).1
      · exact SpecTreePostSat.bind_raw_of (SpecTreePostSat.true (shared.handleRaceMemCastReq rq).run)
          (fun _ => trivial) fun (resp, shared') _ =>
            (ih resp (htr resp) shared' pool hpool).2

theorem Machine.new_pendingNoPredict {M : Type} [inst : Memory M]
    (prog : Program) (mem_params : inst.Params) (stdout stderr : DynWrite) :
    SpecTreePostSat Machine.PendingNoPredict
      (Machine.new M prog mem_params stdout stderr).run := by
  unfold Machine.new
  cases prog.checkWf inst.T with
  | error _ => trivial
  | ok _ =>
    dsimp only
    refine SpecTreePostSat.bind_any fun _ => SpecTreePostSat.bind_any fun _ =>
      SpecTreePostSat.bind_any fun _ => SpecTreePostSat.bind_any fun _ =>
      SpecTreePostSat.bind_any fun _ => ?_
    refine SpecTreePostSat.bind_of (Q := fun (_, m') => m'.PendingNoPredict) ?_ fun ⟨_, m'⟩ hm' => hm'
    unfold Machine.newThread Machine.createFrame
    simp only [bind_assoc]
    refine SpecTreePostSat.bind_any fun _ => ?_
    simp only [pure_bind]
    exact pendingListNoPredict_push_none (M := M) (ps := []) (fun _ h => nomatch h)

private theorem step_cont_fb_and_sat {M : Type} [inst : Memory M]
    (hcmp : ∀ a b : inst.Provenance, compare a b == .eq → a = b)
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (self : Machine M) (hm : self.PendingNoPredict) (distr : IntDistribution) :
    let body : NdResultM inst.Provenance (Machine M) := do
      let active ← liftM (pickInt (Prov := inst.Provenance) distr fun id =>
        match SpecList.get? self.threads id with
        | some thread => thread.state == .Enabled
        | none => false)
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
    FinitelyBranchingSpecTree body.run ∧ SpecTreePostSat Machine.PendingNoPredict body.run := by
  dsimp only
  constructor
  · refine .exceptBind (.liftSpecTree (.pickInt _ _)) fun active => ?_
    let pool0 : SchedulerPool M := ({ self with active_thread := active } : Machine M).toSchedulerPool
    let env0 : GlobalEnv M := ({ self with active_thread := active } : Machine M).toGlobalEnv
    refine .exceptBind_of (.liftPanic_nd _) (specTreePostSat_liftPanic_indexAtM self.pending active) fun pendOpt hmem => ?_
    cases pendOpt with
    | some k =>
      simp only [pure_bind]
      exact .exceptBind (stepUntilYield_fb_and_sat hcmp halloc k (hm (some k) hmem)
        ⟨self.mem, self.intptrcast⟩ pool0 hm).1 fun _ => .exceptPure _
    | none =>
      refine .exceptBind (.liftPanic_nd _) fun th => ?_
      simp only [pure_bind]
      exact .exceptBind (stepUntilYield_fb_and_sat hcmp halloc _ (expandNonAtomic_noPredict _ (stepLang_noPredict th env0))
        ⟨self.mem, self.intptrcast⟩ pool0 hm).1 fun _ => .exceptPure _
  · refine SpecTreePostSat.bind_any fun active => ?_
    let pool0 : SchedulerPool M := ({ self with active_thread := active } : Machine M).toSchedulerPool
    let env0 : GlobalEnv M := ({ self with active_thread := active } : Machine M).toGlobalEnv
    refine SpecTreePostSat.bind_of (specTreePostSat_liftPanic_indexAtM self.pending active) fun pendOpt hmem => ?_
    cases pendOpt with
    | some k =>
      simp only [pure_bind]
      refine SpecTreePostSat.bind_of (stepUntilYield_fb_and_sat hcmp halloc k (hm (some k) hmem)
        ⟨self.mem, self.intptrcast⟩ pool0 hm).2 fun res hres => ?_
      rcases res with ⟨outcome, shared1, pool1⟩
      rcases hres with ⟨hpool1, hout⟩
      cases outcome with
      | inl th1 => exact pendingListNoPredict_set hpool1 _ none trivial
      | inr k' => exact pendingListNoPredict_set hpool1 _ (some k') hout
    | none =>
      refine SpecTreePostSat.bind_any fun th => ?_
      simp only [pure_bind]
      refine SpecTreePostSat.bind_of (stepUntilYield_fb_and_sat hcmp halloc _ (expandNonAtomic_noPredict _ (stepLang_noPredict th env0))
        ⟨self.mem, self.intptrcast⟩ pool0 hm).2 fun res hres => ?_
      rcases res with ⟨outcome, shared1, pool1⟩
      rcases hres with ⟨hpool1, hout⟩
      cases outcome with
      | inl th1 => exact pendingListNoPredict_set hpool1 _ none trivial
      | inr k' => exact pendingListNoPredict_set hpool1 _ (some k') hout

theorem Machine.step_fb_and_pendingNoPredict {M : Type} [inst : Memory M]
    (hcmp : ∀ a b : inst.Provenance, compare a b == .eq → a = b)
    (halloc : ∀ mem kind size align, FinitelyBranchingSpecTree (inst.allocate mem kind size align).run)
    (m : Machine M) (hm : m.PendingNoPredict) :
    FinitelyBranchingSpecTree (m.step).run ∧
    SpecTreePostSat Machine.PendingNoPredict (m.step).run := by
  unfold Machine.step
  by_cases hdead : (!(m.threads.any fun thread => thread.state == .Enabled)) = true
  · simp only [hdead, ↓reduceIte, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
      MiniRust.throwDeadlock, throw, throwThe, MonadExceptOf.throw, Pure.pure, ITree.pure,
      ITree.bind, ExceptT.bindCont]
    exact ⟨.ret (Except.error TerminationInfo.Deadlock), trivial⟩
  · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
    exact step_cont_fb_and_sat hcmp halloc m hm _

theorem basicProvenance_compare_eq (a b : BasicProvenance Unit)
    (h : compare a b == .eq) : a = b := by
  rcases a with ⟨⟨ia⟩, ⟨⟩⟩
  rcases b with ⟨⟨ib⟩, ⟨⟩⟩
  simp only [beq_iff_eq] at h
  change compareLex (compareOn (·.1)) (compareOn (·.2)) ((⟨ia⟩ : AllocId), ()) (⟨ib⟩, ()) = .eq at h
  dsimp [compareLex, compareOn, compare, Ord.compare] at h
  cases hc : instOrdAllocId.ord { id := ia } { id := ib } with
  | lt => simp [hc] at h
  | gt => simp [hc] at h
  | eq =>
    unfold instOrdAllocId.ord at hc
    dsimp [compare, Ord.compare] at hc
    cases hc2 : compareOfLessAndEq ia ib with
    | lt => simp [hc2] at hc
    | gt => simp [hc2] at hc
    | eq =>
      dsimp [compareOfLessAndEq] at hc2
      split at hc2
      · cases hc2
      · split at hc2
        · rename_i heq; subst heq; rfl
        · cases hc2

theorem basicMem_allocate_finitelyBranching {T : Type} [Target T]
    (mem : BasicMem T) (kind : AllocationKind) (size : Size) (align : Align) :
    FinitelyBranchingSpecTree (Memory.allocate mem kind size align).run := by
  change FinitelyBranchingSpecTree (BasicMemory.allocate mem kind size align () ()).run
  unfold BasicMemory.allocate
  by_cases hsz : (!Target.validSize T size) = true
  · simp only [hsz, ↓reduceIte, throwUb_bind_nd']; exact .throwUb _
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    exact .exceptBind (.liftSpecTree (.pickInt _ _)) fun _ => .exceptPure _

theorem Machine.new_basicMem_finitelyBranching {T : Type} [Target T]
    (prog : Program) (params : Unit) (stdout stderr : DynWrite) :
    FinitelyBranchingSpecTree (Machine.new (BasicMem T) prog params stdout stderr).run :=
  Machine.new_finitelyBranching basicMem_allocate_finitelyBranching prog params stdout stderr

theorem Machine.step_basicMem_finitelyBranching {T : Type} [Target T]
    (m : Machine (BasicMem T)) (hm : m.PendingNoPredict) :
    FinitelyBranchingSpecTree (m.step).run :=
  (Machine.step_fb_and_pendingNoPredict basicProvenance_compare_eq basicMem_allocate_finitelyBranching m hm).1

theorem Machine.step_basicMem_pendingNoPredict {T : Type} [Target T]
    (m : Machine (BasicMem T)) (hm : m.PendingNoPredict) :
    SpecTreePostSat Machine.PendingNoPredict (m.step).run :=
  (Machine.step_fb_and_pendingNoPredict basicProvenance_compare_eq basicMem_allocate_finitelyBranching m hm).2

end FiniteBranching

section StepReductions

/-! ## Operational Reduction Lemmas for `LangStep` Constructs -/

theorem liftPanic_ret_ls {M : Type} [Memory M] {α : Type} (a : α) :
    (liftM (ITree.ret a : PanicM α) : LangStepM M α) = pure a := rfl

@[simp] theorem liftM_pure_lang {M α : Type} [Memory M] (x : α) :
    (liftM (Pure.pure x : PanicM α) : LangStepM M α) = Pure.pure x := rfl

@[simp] theorem liftM_pure_resultPanic_lang {M α : Type} [Memory M] (x : α) :
    (liftM (Pure.pure x : ResultPanicM α) : LangStepM M α) = Pure.pure x := rfl

theorem evalPlaceLang_local {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (name : LocalName)
    (frame : StackFrame M) (ty : Ty) (ptr : ThinPointer inst.Provenance)
    (hcur : self.curFrame = .ret frame)
    (hty : frame.func.locals.get name = some ty)
    (hptr : frame.locals.get name = some ptr) :
    self.evalPlaceLang env (.Local name) =
      pure (({ ptr := ptr.widen none, aligned := true }, ty), self) := by
  unfold Thread.evalPlaceLang
  have h1 : (liftM self.curFrame : LangStepM M (StackFrame M)) = pure frame := by rw [hcur]; rfl
  have h2 : (liftM (frame.func.locals.indexAtM name) : LangStepM M Ty) = pure ty := by
    simp [SpecMap.indexAtM, hty]; rfl
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hptr]

theorem evalPlaceLang_deref_eq {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (operand : ValueExpr) (ty : Ty)
    (tyLay : LayoutStrategy) (tyAlign : Align)
    (hlay : ty.layout inst.T = .ret tyLay)
    (hal : ∀ md, env.computeAlign tyLay md = .ret tyAlign) :
    self.evalPlaceLang env (.Deref operand ty) = (do
      let ((val, opTy), self1) ← self.evalValueLang env operand
      let (.Ptr ptr, .Ptr ptr_type) := (val, opTy)
        | liftM (specPanic "dereferencing a non-pointer")
      match ptr_type.safePointee with
      | some pointee =>
        let pAlign ← liftM (env.computeAlign pointee.layout ptr.metadata)
        liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr) "evalPlace Deref: unaligned safe pointer")
        let pSize ← liftM (env.computeSize pointee.layout ptr.metadata)
        triggerMem (.dereferenceable ptr.thin_pointer pSize)
        return (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), self1)
      | none =>
        return (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), self1)) := by
  unfold Thread.evalPlaceLang
  refine congrArg (self.evalValueLang env operand >>= ·) (funext fun ((val, opTy), self1) => ?_)
  cases val <;> cases opTy <;> dsimp only <;> try rfl
  rename_i ptr ptr_type
  have h1 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure tyLay := by rw [hlay]; rfl
  have h2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM M Align) = pure tyAlign := by
    rw [hal]; rfl
  cases ptr_type.safePointee with
  | none =>
    simp only [h1, pure_bind, h2]
  | some pointee =>
    simp only [h1, pure_bind, h2]

theorem evalPlaceLang_deref_raw {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (operand : ValueExpr) (ty : Ty)
    (ptr : Pointer inst.Provenance) (ptr_type : PtrType)
    (tyLay : LayoutStrategy) (tyAlign : Align)
    (hval : self.evalValueLang env operand = pure ((.Ptr ptr, .Ptr ptr_type), self1))
    (hsafe : ptr_type.safePointee = none)
    (hlay : ty.layout inst.T = .ret tyLay)
    (hal : env.computeAlign tyLay ptr.metadata = .ret tyAlign) :
    self.evalPlaceLang env (.Deref operand ty) =
      pure (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), self1) := by
  unfold Thread.evalPlaceLang
  rw [hval, pure_bind]
  dsimp only
  rw [hsafe]
  have h1 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure tyLay := by rw [hlay]; rfl
  have h2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM M Align) = pure tyAlign := by
    rw [hal]; rfl
  simp only [h1, pure_bind, h2]

theorem evalPlaceLang_deref_safe {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (operand : ValueExpr) (ty : Ty)
    (ptr : Pointer inst.Provenance) (ptr_type : PtrType) (pointee : PointeeInfo)
    (pAlign tyAlign : Align) (pSize : Size) (tyLay : LayoutStrategy)
    (hval : self.evalValueLang env operand = pure ((.Ptr ptr, .Ptr ptr_type), self1))
    (hsafe : ptr_type.safePointee = some pointee)
    (hpal : env.computeAlign pointee.layout ptr.metadata = .ret pAlign)
    (hpaligned : pAlign.isAligned ptr.thin_pointer.addr = true)
    (hpsz : env.computeSize pointee.layout ptr.metadata = .ret pSize)
    (hlay : ty.layout inst.T = .ret tyLay)
    (hal : env.computeAlign tyLay ptr.metadata = .ret tyAlign) :
    self.evalPlaceLang env (.Deref operand ty) = (do
      triggerMem (.dereferenceable ptr.thin_pointer pSize)
      return (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), self1)) := by
  unfold Thread.evalPlaceLang
  rw [hval, pure_bind]
  dsimp only
  rw [hsafe]
  have hp1 : (liftM (env.computeAlign pointee.layout ptr.metadata) : LangStepM M Align) = pure pAlign := by
    rw [hpal]; rfl
  have hp2 : (liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr) "evalPlace Deref: unaligned safe pointer") :
      LangStepM M Unit) = pure () := by
    simp [hpaligned, assertM]
  have hp3 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM M Size) = pure pSize := by
    rw [hpsz]; rfl
  have h1 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure tyLay := by rw [hlay]; rfl
  have h2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM M Align) = pure tyAlign := by
    rw [hal]; rfl
  simp only [hp1, pure_bind, hp2, hp3, h1, h2]

theorem evalPlaceLang_field_tuple {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (rootExpr : PlaceExpr) (field : Int)
    (root : Place inst.Provenance)
    (sized_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (unsized : Option Ty)
    (offset : Offset) (field_ty : Ty) (tyLay fieldLay : LayoutStrategy) (totalSize : Size)
    (hroot : self.evalPlaceLang env rootExpr = pure ((root, .Tuple sized_fields headLay unsized), self1))
    (hge : field ≥ 0) (hlt : field < SpecList.len sized_fields)
    (hget : sized_fields[field.toNat]? = some (offset, field_ty))
    (hlay : (Ty.Tuple sized_fields headLay unsized).layout inst.T = .ret tyLay)
    (hsz : env.computeSize tyLay root.ptr.metadata = .ret totalSize)
    (hle : offset ≤ totalSize)
    (hflay : field_ty.layout inst.T = .ret fieldLay) :
    self.evalPlaceLang env (.Field rootExpr field) = (do
      let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
      let ptr' := if !fieldLay.isSized then ptr.widen root.ptr.metadata else ptr.widen none
      return (({ root with ptr := ptr' }, field_ty), self1)) := by
  unfold Thread.evalPlaceLang
  rw [hroot, pure_bind]
  dsimp only
  have hb : (decide (field ≥ 0) && decide (field < SpecList.len sized_fields)) = true := by
    simp [hge, hlt]
  have h0 : 0 ≤ field := hge
  have hidx : (liftM (SpecList.indexAtM sized_fields field) : LangStepM M (Offset × Ty)) = pure (offset, field_ty) := by
    simp [SpecList.indexAtM, assertM, h0, hget]; rfl
  have h1 : (liftM ((Ty.Tuple sized_fields headLay unsized).layout inst.T) : LangStepM M LayoutStrategy) = pure tyLay := by
    rw [hlay]; rfl
  have h2 : (liftM (env.computeSize tyLay root.ptr.metadata) : LangStepM M Size) = pure totalSize := by
    rw [hsz]; rfl
  have h3 : (liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size") :
      LangStepM M Unit) = pure () := by
    simp [hle, assertM]
  have h4 : (liftM (field_ty.layout inst.T) : LangStepM M LayoutStrategy) = pure fieldLay := by
    rw [hflay]; rfl
  simp only [hb, ↓reduceIte, hidx, pure_bind, h1, h2, h3, h4]

theorem evalPlaceLang_index_array {M : Type} [inst : Memory M]
    (self self1 self2 : Thread M) (env : GlobalEnv M) (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (root : Place inst.Provenance) (elem_ty : Ty) (count index : Int) (idxTy : Ty)
    (elemLay tyLay : LayoutStrategy) (elem_size offset totalSize : Size)
    (hroot : self.evalPlaceLang env rootExpr = pure ((root, .Array elem_ty count), self1))
    (hidx : self1.evalValueLang env indexExpr = pure ((.Int index, idxTy), self2))
    (hge : 0 ≤ index) (hlt : index < count)
    (helay : elem_ty.layout inst.T = .ret elemLay)
    (hesz : elemLay.expectSize "WF ensures array & slice elements are sized" = .ret elem_size)
    (hmul : elem_size.mulM index = .ret offset)
    (hlay : (Ty.Array elem_ty count).layout inst.T = .ret tyLay)
    (hsz : env.computeSize tyLay root.ptr.metadata = .ret totalSize)
    (hle : offset ≤ totalSize) :
    self.evalPlaceLang env (.Index rootExpr indexExpr) = (do
      let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
      return (({ root with ptr := ptr.widen none }, elem_ty), self2)) := by
  unfold Thread.evalPlaceLang
  rw [hroot, pure_bind]
  dsimp only
  rw [hidx, pure_bind]
  dsimp only
  have hbounds : (decide (index < 0) || decide (index ≥ count)) = false := by
    simp [show ¬(index < 0) by omega, show ¬(index ≥ count) by omega]
  have he1 : (liftM (elem_ty.layout inst.T) : LangStepM M LayoutStrategy) = pure elemLay := by
    rw [helay]; rfl
  have he2 : (liftM (elemLay.expectSize "WF ensures array & slice elements are sized") : LangStepM M Size) = pure elem_size := by
    rw [hesz]; rfl
  have he3 : (liftM (elem_size.mulM index) : LangStepM M Size) = pure offset := by rw [hmul]; rfl
  have h1 : (liftM ((Ty.Array elem_ty count).layout inst.T) : LangStepM M LayoutStrategy) = pure tyLay := by
    rw [hlay]; rfl
  have h2 : (liftM (env.computeSize tyLay root.ptr.metadata) : LangStepM M Size) = pure totalSize := by
    rw [hsz]; rfl
  have h3 : (liftM (assertM (offset ≤ totalSize)
      "sanity check: the indexed offset should not be outside what the type allows.") : LangStepM M Unit) = pure () := by
    simp [hle, assertM]
  simp only [hbounds, Bool.false_eq_true, ↓reduceIte, he1, pure_bind, he2, he3, h1, h2, h3]

theorem evalPlaceLang_downcast_enum {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (rootExpr : PlaceExpr) (discriminant : Int)
    (root : Place inst.Provenance)
    (variants : SpecMap Int Variant) (disc_ty : IntType) (discr : Discriminator)
    (size : Size) (align : Align) (v : Variant)
    (hroot : self.evalPlaceLang env rootExpr = pure ((root, .Enum variants disc_ty discr size align), self1))
    (hv : variants.get discriminant = some v) :
    self.evalPlaceLang env (.Downcast rootExpr discriminant) = pure ((root, v.ty), self1) := by
  unfold Thread.evalPlaceLang
  rw [hroot, pure_bind]
  dsimp only
  have hidx : (liftM (variants.indexAtM discriminant) : LangStepM M Variant) = pure v := by
    simp [SpecMap.indexAtM, hv, Option.unwrapM]
  simp only [hidx, pure_bind]

theorem evalValueLang_constant_int {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (i : Int) (ty : Ty) :
    self.evalValueLang env (.Constant (.Int i) ty) = pure ((.Int i, ty), self) := rfl

theorem evalValueLang_constant_bool {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (b : Bool) (ty : Ty) :
    self.evalValueLang env (.Constant (.Bool b) ty) = pure ((.Bool b, ty), self) := rfl

theorem evalValueLang_constant_ptrWithoutProv {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (addr : Int) (ty : Ty) :
    self.evalValueLang env (.Constant (.PointerWithoutProvenance addr) ty) =
      pure ((.Ptr ((ThinPointer.mk addr none).widen none), ty), self) := rfl

theorem evalValueLang_constant_global {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (reloc : Relocation) (ty : Ty)
    (ptr : ThinPointer inst.Provenance)
    (hptr : env.global_ptrs.get reloc.name = some ptr) :
    self.evalValueLang env (.Constant (.GlobalPointer reloc) ty) =
      pure ((.Ptr ((ptr.wrappingOffset inst.T reloc.offset.bytes).widen none), ty), self) := by
  unfold Thread.evalValueLang GlobalEnv.evalConstant
  simp [SpecMap.indexAtM, hptr, Option.unwrapM]

theorem evalValueLang_constant_fn {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (fn_name : FnName) (ty : Ty)
    (ptr : ThinPointer inst.Provenance)
    (hptr : env.fn_ptrs.get fn_name = some ptr) :
    self.evalValueLang env (.Constant (.FnPointer fn_name) ty) =
      pure ((.Ptr (ptr.widen none), ty), self) := by
  unfold Thread.evalValueLang GlobalEnv.evalConstant
  simp [SpecMap.indexAtM, hptr, Option.unwrapM]

theorem placeLoadLang_aligned {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty)
    (hal : place.aligned = true) :
    env.placeLoadLang place ty = env.typedLoadLang place.ptr.thin_pointer ty Align.ONE .None := by
  unfold GlobalEnv.placeLoadLang
  simp [hal]

theorem evalValueLang_load {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (source : PlaceExpr)
    (place : Place inst.Provenance) (ty : Ty)
    (hplace : self.evalPlaceLang env source = pure ((place, ty), self1))
    (hal : place.aligned = true) :
    self.evalValueLang env (.Load source) = (do
      let v ← env.typedLoadLang place.ptr.thin_pointer ty Align.ONE .None
      return ((v, ty), self1)) := by
  unfold Thread.evalValueLang
  rw [hplace, pure_bind]
  dsimp only
  rw [placeLoadLang_aligned _ _ _ hal]

theorem evalValueListLang_nil {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) :
    Thread.evalValueListLang self env [] = pure ([], self) := rfl

theorem evalValueListLang_cons {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (e : ValueExpr) (rest : List ValueExpr) :
    Thread.evalValueListLang self env (e :: rest) = (do
      let ((v, _), self1) ← self.evalValueLang env e
      let (vs, self2) ← Thread.evalValueListLang self1 env rest
      return (v :: vs, self2)) := rfl

theorem evalValueLang_tuple {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (exprs : List ValueExpr) (ty : Ty) :
    self.evalValueLang env (.Tuple exprs ty) = (do
      let (vals, self') ← Thread.evalValueListLang self env exprs
      return ((.Tuple vals, ty), self')) := rfl

theorem evalValueLang_variant {M : Type} [inst : Memory M]
    (self self' : Thread M) (env : GlobalEnv M) (discriminant : Int)
    (data : ValueExpr) (enum_ty data_ty : Ty) (v : Value inst.Provenance)
    (hval : self.evalValueLang env data = pure ((v, data_ty), self')) :
    self.evalValueLang env (.Variant discriminant data enum_ty) =
      pure ((.Variant discriminant v, enum_ty), self') := by
  unfold Thread.evalValueLang
  rw [hval, pure_bind]

theorem evalValueLang_addrOf_eq {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (target : PlaceExpr) (ptr_ty : PtrType) :
    self.evalValueLang env (.AddrOf target ptr_ty) = (do
      let ((place, _ty), self1) ← self.evalPlaceLang env target
      liftM (env.checkValue (.Ptr place.ptr) (.Ptr ptr_ty))
      env.checkPtrDerefLang place.ptr ptr_ty
      let lookup := env.vtableLookup
      let (ptr, self2) ← self1.mutateCurFrame fun frame => do
        let (ptr', extra') ←
          triggerMem (.retagPtr frame.extra place.ptr ptr_ty false true lookup)
        return (ptr', { frame with extra := extra' })
      return ((.Ptr ptr, .Ptr ptr_ty), self2)) := rfl

theorem Thread.curFrame_singleton {M : Type} [Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M))) :
    (Thread.mk [fr] st up).curFrame = .ret fr := rfl

theorem Thread.mutateCurFrame_singleton {M : Type} [Memory M] {O : Type}
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (f : StackFrame M → LangStepM M (O × StackFrame M)) :
    (Thread.mk [fr] st up).mutateCurFrame f = (do
      let (out, fr') ← f fr
      return (out, Thread.mk [fr'] st up)) := by
  unfold Thread.mutateCurFrame
  simp [List.isEmpty, SpecList.len, SpecList.mutateAtM, SpecList.indexAtM, assertM, Option.unwrapM]

theorem Thread.mutateCurFrame_singleton_panic {M : Type} [Memory M] {O : Type}
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (f : StackFrame M → PanicM (O × StackFrame M)) :
    (Thread.mk [fr] st up).mutateCurFrame f = (do
      let (out, fr') ← f fr
      return (out, Thread.mk [fr'] st up)) := by
  unfold Thread.mutateCurFrame
  simp [List.isEmpty, SpecList.len, SpecList.mutateAtM, SpecList.indexAtM, assertM, Option.unwrapM]

theorem evalValueLang_unOp {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (op : UnOp) (operand : ValueExpr)
    (v : Value inst.Provenance) (ty : Ty)
    (hval : self.evalValueLang env operand = pure ((v, ty), self1)) :
    self.evalValueLang env (.UnOp op operand) = (do
      let res ← env.evalUnOpLang op (v, ty)
      return (res, self1)) := by
  unfold Thread.evalValueLang
  rw [hval, pure_bind]

theorem evalCastOpLang_intToInt {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (int_ty old_ty : IntType) (i : Int) :
    env.evalCastOpLang (.IntToInt int_ty) (.Int i, .Int old_ty) =
      pure (.Int (int_ty.bringInBounds i), .Int int_ty) := rfl

theorem evalUnOpLang_getThinPointer {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    env.evalUnOpLang .GetThinPointer (.Ptr ptr, .Ptr ptr_ty) =
      pure (.Ptr { ptr with metadata := none }, .Ptr (.Raw .None)) := rfl

theorem evalUnOpLang_int {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (op : IntUnOp) (i res : Int) (int_ty ret_ty : IntType)
    (hret : ret_ty = match op with
      | .CountOnes => { signed := .Unsigned, size := Size.fromBytesConst 4 }
      | _ => int_ty)
    (heval : GlobalEnv.evalIntUnOp op i int_ty = .ret (.ok res))
    (hrep : ret_ty.canRepresent res = true) :
    env.evalUnOpLang (.Int op) (.Int i, .Int int_ty) =
      pure (.Int res, .Int ret_ty) := by
  unfold GlobalEnv.evalUnOpLang
  have h1 : (liftM (GlobalEnv.evalIntUnOp op i int_ty) : LangStepM M Int) = pure res := by
    rw [heval]; rfl
  subst hret
  simp only [h1, pure_bind]
  cases op <;> dsimp only at hrep ⊢ <;> unfold GlobalEnv.checkValue ResultPanicM.unwrapM <;>
    simp [ensureElseUb, hrep] <;> rfl

theorem evalValueLang_binOp {M : Type} [inst : Memory M]
    (self self1 self2 : Thread M) (env : GlobalEnv M) (op : BinOp) (left right : ValueExpr)
    (lv rv : Value inst.Provenance) (lty rty : Ty)
    (hleft : self.evalValueLang env left = pure ((lv, lty), self1))
    (hright : self1.evalValueLang env right = pure ((rv, rty), self2)) :
    self.evalValueLang env (.BinOp op left right) = (do
      let res ← env.evalBinOpLang op (lv, lty) (rv, rty)
      return (res, self2)) := by
  unfold Thread.evalValueLang
  rw [hleft, pure_bind]
  dsimp only
  rw [hright, pure_bind]

theorem evalBinOpLang_int {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (op : IntBinOp) (l r res : Int) (int_ty : IntType) (rty : Ty)
    (heval : GlobalEnv.evalIntBinOp op l r int_ty = .ret (.ok res)) :
    env.evalBinOpLang (.Int op) (.Int l, .Int int_ty) (.Int r, rty) =
      pure (.Int (int_ty.bringInBounds res), .Int int_ty) := by
  unfold GlobalEnv.evalBinOpLang
  have h1 : (liftM (GlobalEnv.evalIntBinOp op l r int_ty) : LangStepM M Int) = pure res := by
    rw [heval]; rfl
  simp only [h1, pure_bind]

theorem evalBinOpLang_rel_int {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (rel_op : RelOp) (l r : Int) (int_ty : IntType) (rty : Ty) :
    env.evalBinOpLang (.Rel rel_op) (.Int l, .Int int_ty) (.Int r, rty) =
      pure (GlobalEnv.evalRelOp rel_op (compare l r)) := rfl

theorem evalBinOpLang_ptrOffset_inbounds {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (off : Int) (lty rty : Ty) :
    env.evalBinOpLang (.PtrOffset true) (.Ptr (ptr.widen none), lty) (.Int off, rty) = (do
      let ptr' ← env.ptrOffsetInboundsLang ptr off
      return (.Ptr (ptr'.widen none), lty)) := rfl

theorem evalBinOpLang_ptrOffset_wrapping {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (off : Int) (lty rty : Ty) :
    env.evalBinOpLang (.PtrOffset false) (.Ptr (ptr.widen none), lty) (.Int off, rty) =
      pure (.Ptr ((env.ptrOffsetWrapping ptr off).widen none), lty) := rfl

theorem StackFrame.storageDeadLang_none {M : Type} [inst : Memory M]
    (self : StackFrame M) (loc : LocalName)
    (ty : Ty) (lay : LayoutStrategy) (sz : Size) (al : Align) (locals' : SpecMap LocalName (ThinPointer inst.Provenance))
    (hty : self.func.locals.get loc = some ty)
    (hlay : ty.layout inst.T = .ret lay)
    (hsz : lay.expectSize "WF ensures all locals are sized" = .ret sz)
    (hal : lay.expectAlign "WF ensures all locals are sized" = .ret al)
    (hrem : self.locals.remove loc = (none, locals')) :
    self.storageDeadLang loc = pure { self with locals := locals' } := by
  unfold StackFrame.storageDeadLang
  have h1 : (liftM (self.func.locals.indexAtM loc) : LangStepM M Ty) = pure ty := by
    simp [SpecMap.indexAtM, hty, Option.unwrapM]
  have h2 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure lay := by rw [hlay]; rfl
  have h3 : (liftM (lay.expectSize "WF ensures all locals are sized") : LangStepM M Size) = pure sz := by
    rw [hsz]; rfl
  have h4 : (liftM (lay.expectAlign "WF ensures all locals are sized") : LangStepM M Align) = pure al := by
    rw [hal]; rfl
  simp only [h1, pure_bind, h2, h3, h4, hrem]

theorem StackFrame.storageDeadLang_some {M : Type} [inst : Memory M]
    (self : StackFrame M) (loc : LocalName)
    (ty : Ty) (lay : LayoutStrategy) (sz : Size) (al : Align)
    (ptr : ThinPointer inst.Provenance) (locals' : SpecMap LocalName (ThinPointer inst.Provenance))
    (hty : self.func.locals.get loc = some ty)
    (hlay : ty.layout inst.T = .ret lay)
    (hsz : lay.expectSize "WF ensures all locals are sized" = .ret sz)
    (hal : lay.expectAlign "WF ensures all locals are sized" = .ret al)
    (hrem : self.locals.remove loc = (some ptr, locals')) :
    self.storageDeadLang loc = (do
      triggerMem (.deallocate ptr .Stack sz al)
      return { self with locals := locals' }) := by
  unfold StackFrame.storageDeadLang
  have h1 : (liftM (self.func.locals.indexAtM loc) : LangStepM M Ty) = pure ty := by
    simp [SpecMap.indexAtM, hty, Option.unwrapM]
  have h2 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure lay := by rw [hlay]; rfl
  have h3 : (liftM (lay.expectSize "WF ensures all locals are sized") : LangStepM M Size) = pure sz := by
    rw [hsz]; rfl
  have h4 : (liftM (lay.expectAlign "WF ensures all locals are sized") : LangStepM M Align) = pure al := by
    rw [hal]; rfl
  simp only [h1, pure_bind, h2, h3, h4, hrem]

theorem StackFrame.storageLiveLang_none {M : Type} [inst : Memory M]
    (self : StackFrame M) (loc : LocalName)
    (ty : Ty) (lay : LayoutStrategy) (sz : Size) (al : Align)
    (locals1 : SpecMap LocalName (ThinPointer inst.Provenance))
    (hty : self.func.locals.get loc = some ty)
    (hlay : ty.layout inst.T = .ret lay)
    (hsz : lay.expectSize "WF ensures all locals are sized" = .ret sz)
    (hal : lay.expectAlign "WF ensures all locals are sized" = .ret al)
    (hrem : self.locals.remove loc = (none, locals1)) :
    self.storageLiveLang loc = (do
      let ptr ← triggerMem (.allocate .Stack sz al)
      return { self with locals := locals1.insertOnly loc ptr }) := by
  unfold StackFrame.storageLiveLang
  rw [StackFrame.storageDeadLang_none self loc ty lay sz al locals1 hty hlay hsz hal hrem, pure_bind]
  dsimp only
  have h1 : (liftM (self.func.locals.indexAtM loc) : LangStepM M Ty) = pure ty := by
    simp [SpecMap.indexAtM, hty, Option.unwrapM]
  have h2 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure lay := by rw [hlay]; rfl
  have h3 : (liftM (lay.expectSize "WF ensures all locals are sized") : LangStepM M Size) = pure sz := by
    rw [hsz]; rfl
  have h4 : (liftM (lay.expectAlign "WF ensures all locals are sized") : LangStepM M Align) = pure al := by
    rw [hal]; rfl
  simp only [h1, pure_bind, h2, h3, h4]

theorem placeStoreLang_aligned {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty)
    (hal : place.aligned = true) :
    env.placeStoreLang place val ty = env.typedStoreLang place.ptr.thin_pointer val ty Align.ONE .None := by
  unfold GlobalEnv.placeStoreLang
  simp [hal]

theorem evalStatementLang_assign {M : Type} [inst : Memory M]
    (self self1 self2 : Thread M) (env : GlobalEnv M)
    (dest : PlaceExpr) (src : ValueExpr)
    (place : Place inst.Provenance) (ty : Ty) (val : Value inst.Provenance) (srcTy : Ty)
    (hdest : self.evalPlaceLang env dest = pure ((place, ty), self1))
    (hsrc : self1.evalValueLang env src = pure ((val, srcTy), self2))
    (hal : place.aligned = true) :
    self.evalStatementLang env (.Assign dest src) = (do
      env.typedStoreLang place.ptr.thin_pointer val ty Align.ONE .None
      return self2) := by
  unfold Thread.evalStatementLang
  dsimp only
  rw [hdest, pure_bind]
  dsimp only
  rw [hsrc, pure_bind]
  dsimp only
  rw [placeStoreLang_aligned _ _ _ _ hal]

theorem evalStatementLang_placeMention {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (place : PlaceExpr)
    (p : Place inst.Provenance) (ty : Ty)
    (hplace : self.evalPlaceLang env place = pure ((p, ty), self1)) :
    self.evalStatementLang env (.PlaceMention place) = pure self1 := by
  unfold Thread.evalStatementLang
  dsimp only
  rw [hplace, pure_bind]

theorem evalStatementLang_storageLive_singleton {M : Type} [inst : Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer inst.Provenance))
    (env : GlobalEnv M) (loc : LocalName)
    (ty : Ty) (lay : LayoutStrategy) (sz : Size) (al : Align)
    (locals1 : SpecMap LocalName (ThinPointer inst.Provenance))
    (hty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout inst.T = .ret lay)
    (hsz : lay.expectSize "WF ensures all locals are sized" = .ret sz)
    (hal : lay.expectAlign "WF ensures all locals are sized" = .ret al)
    (hrem : fr.locals.remove loc = (none, locals1)) :
    (Thread.mk [fr] st up).evalStatementLang env (.StorageLive loc) = (do
      let ptr ← triggerMem (.allocate .Stack sz al)
      return Thread.mk [{ fr with locals := locals1.insertOnly loc ptr }] st up) := by
  unfold Thread.evalStatementLang
  dsimp only
  rw [Thread.mutateCurFrame_singleton]
  simp only [StackFrame.storageLiveLang_none fr loc ty lay sz al locals1 hty hlay hsz hal hrem,
    bind_assoc, pure_bind]

theorem evalStatementLang_storageDead_singleton {M : Type} [inst : Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer inst.Provenance))
    (env : GlobalEnv M) (loc : LocalName)
    (ty : Ty) (lay : LayoutStrategy) (sz : Size) (al : Align)
    (ptr : ThinPointer inst.Provenance) (locals' : SpecMap LocalName (ThinPointer inst.Provenance))
    (hty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout inst.T = .ret lay)
    (hsz : lay.expectSize "WF ensures all locals are sized" = .ret sz)
    (hal : lay.expectAlign "WF ensures all locals are sized" = .ret al)
    (hrem : fr.locals.remove loc = (some ptr, locals')) :
    (Thread.mk [fr] st up).evalStatementLang env (.StorageDead loc) = (do
      triggerMem (.deallocate ptr .Stack sz al)
      return Thread.mk [{ fr with locals := locals' }] st up) := by
  unfold Thread.evalStatementLang
  dsimp only
  rw [Thread.mutateCurFrame_singleton]
  simp only [StackFrame.storageDeadLang_some fr loc ty lay sz al ptr locals' hty hlay hsz hal hrem,
    bind_assoc, pure_bind]

theorem evalStatementLang_deinit {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (place : PlaceExpr)
    (p : Place inst.Provenance) (ty : Ty) (lay : LayoutStrategy) (sz : Size)
    (hplace : self.evalPlaceLang env place = pure ((p, ty), self1))
    (hal : p.aligned = true)
    (hlay : ty.layout inst.T = .ret lay)
    (hsz : lay.expectSize "WF ensures deinits are sized" = .ret sz) :
    self.evalStatementLang env (.Deinit place) = (do
      triggerMem (.store p.ptr.thin_pointer (List.replicate sz.bytesNat .Uninit) Align.ONE .None)
      return self1) := by
  unfold Thread.evalStatementLang deinitLang
  dsimp only
  rw [hplace, pure_bind]
  dsimp only
  have h1 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = pure lay := by rw [hlay]; rfl
  have h2 : (liftM (lay.expectSize "WF ensures deinits are sized") : LangStepM M Size) = pure sz := by
    rw [hsz]; rfl
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, pure_bind, h2]

theorem evalStatementLang_setDiscriminant {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (dest : PlaceExpr) (value : Int)
    (place : Place inst.Provenance)
    (variants : SpecMap Int Variant) (disc_ty : IntType) (discr : Discriminator)
    (size : Size) (align : Align) (variant : Variant)
    (hdest : self.evalPlaceLang env dest = pure ((place, .Enum variants disc_ty discr size align), self1))
    (hal : place.aligned = true)
    (hvar : variants.get value = some variant) :
    self.evalStatementLang env (.SetDiscriminant dest value) = (do
      encodeDiscriminant inst.T
        (fun offset bytes => do
          let ptr ← env.ptrOffsetInboundsLang place.ptr.thin_pointer offset.bytes
          triggerMem (.store ptr bytes Align.ONE .None))
        variant.tagger
      return self1) := by
  unfold Thread.evalStatementLang
  dsimp only
  rw [hdest, pure_bind]
  dsimp only
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hvar]

theorem evalStatementLang_validate {M : Type} [inst : Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (place : PlaceExpr) (fn_entry : Bool)
    (p : Place inst.Provenance) (ty : Ty)
    (hplace : self.evalPlaceLang env place = pure ((p, ty), self1))
    (hal : p.aligned = true) :
    self.evalStatementLang env (.Validate place fn_entry) = (do
      let val0 ← env.typedLoadLang p.ptr.thin_pointer ty Align.ONE .None
      let (val1, self2) ← self1.retagValLang env val0 ty fn_entry
      env.typedStoreLang p.ptr.thin_pointer val1 ty Align.ONE .None
      return self2) := by
  unfold Thread.evalStatementLang
  dsimp only
  rw [hplace, pure_bind]
  dsimp only
  simp only [placeStoreLang_aligned _ _ _ _ hal, placeLoadLang_aligned _ _ _ hal]

theorem retagValLang_int {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (i : Int) (ty : Ty) (fn_entry : Bool) :
    self.retagValLang env (.Int i) ty fn_entry = pure (.Int i, self) := by
  unfold Thread.retagValLang; rfl

theorem retagValLang_bool {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (b : Bool) (ty : Ty) (fn_entry : Bool) :
    self.retagValLang env (.Bool b) ty fn_entry = pure (.Bool b, self) := by
  unfold Thread.retagValLang; rfl

theorem retagValLang_ptr_singleton {M : Type} [inst : Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer inst.Provenance))
    (env : GlobalEnv M) (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) (fn_entry : Bool) :
    (Thread.mk [fr] st up).retagValLang env (.Ptr ptr) (.Ptr ptr_ty) fn_entry = (do
      let (ptr', extra') ←
        triggerMem (.retagPtr fr.extra ptr ptr_ty fn_entry fr.func.implicit_writes env.vtableLookup)
      return (.Ptr ptr', Thread.mk [{ fr with extra := extra' }] st up)) := by
  unfold Thread.retagValLang
  dsimp only
  rw [Thread.mutateCurFrame_singleton]
  simp only [bind_assoc, pure_bind]

theorem Thread.jumpToBlock_singleton {M : Type} [Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (block : BbName) :
    (Thread.mk [fr] st up).jumpToBlock block =
      .ret (Thread.mk [fr.jumpToBlock block] st up) := by
  unfold Thread.jumpToBlock
  rw [Thread.mutateCurFrame_singleton_panic]
  rfl

theorem evalTerminatorLang_goto {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (block : BbName) :
    self.evalTerminatorLang env (.Goto block) = liftM (self.jumpToBlock block) := rfl

theorem evalTerminatorLang_goto_singleton {M : Type} [Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (block : BbName) :
    (Thread.mk [fr] st up).evalTerminatorLang env (.Goto block) =
      pure (Thread.mk [fr.jumpToBlock block] st up) := by
  unfold Thread.evalTerminatorLang
  dsimp only
  rw [Thread.jumpToBlock_singleton]
  rfl

theorem evalTerminatorLang_switch_int {M : Type} [Memory M]
    (self self1 : Thread M) (env : GlobalEnv M) (value : ValueExpr)
    (cases : SpecMap Int BbName) (fallback : BbName)
    (v : Int) (ty : Ty)
    (hval : self.evalValueLang env value = pure ((.Int v, ty), self1)) :
    self.evalTerminatorLang env (.Switch value cases fallback) =
      liftM (self1.jumpToBlock ((cases.get v).getD fallback)) := by
  unfold Thread.evalTerminatorLang
  dsimp only
  rw [hval, pure_bind]

theorem evalTerminatorLang_call {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (callee : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (next_block unwind_block : Option BbName) :
    self.evalTerminatorLang env (.Call callee caller_conv arguments ret_expr next_block unwind_block) = (do
      let ((ret_place, ret_ty), self1) ← self.evalPlaceLang env ret_expr
      env.prepareForInplacePassingLang ret_place ret_ty
      let ((callee_val, _), self2) ← self1.evalValueLang env callee
      let callee_fn ← liftM (env.fnFromPtr callee_val)
      let (evalArgs, self3) ← SpecList.mapStateM arguments self2 fun arg th => th.evalArgumentLang env arg
      self3.evalCallLang env callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block) := rfl

theorem evalTerminatorLang_return_bottom {M : Type} [inst : Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer inst.Provenance))
    (env : GlobalEnv M)
    (callee_ty : Ty) (callee_lay : LayoutStrategy) (align : Align)
    (ret_local_ptr : ThinPointer inst.Provenance)
    (hpop : fr.stack_pop_action = .BottomOfStack)
    (hty : fr.func.locals.get fr.func.ret = some callee_ty)
    (hlay : callee_ty.layout inst.T = .ret callee_lay)
    (hal : callee_lay.expectAlign "the return value is a local and thus sized" = .ret align)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr) :
    (Thread.mk [fr] st up).evalTerminatorLang env .Return = (do
      let _ ← env.typedLoadLang ret_local_ptr callee_ty align .None
      fr.teardownLocalsLang
      triggerConcLang .finishBottomFrame
      return Thread.mk [] .Terminated up) := by
  unfold Thread.evalTerminatorLang
  dsimp only
  have hstack : (Thread.mk [fr] st up).mutateCurStack (m := LangStepM M) (fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr' ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
      pure (fr', rest)) = pure (fr, Thread.mk [] st up) := by
    unfold Thread.mutateCurStack
    simp [SpecList.pop, Option.unwrapM]
  have h1 : (liftM (fr.func.locals.indexAtM fr.func.ret) : LangStepM M Ty) = pure callee_ty := by
    simp [SpecMap.indexAtM, hty, Option.unwrapM]
  have h2 : (liftM (callee_ty.layout inst.T) : LangStepM M LayoutStrategy) = pure callee_lay := by
    rw [hlay]; rfl
  have h3 : (liftM (callee_lay.expectAlign "the return value is a local and thus sized") :
      LangStepM M Align) = pure align := by rw [hal]; rfl
  have h4 : (liftM (fr.locals.indexAtM fr.func.ret) : LangStepM M (ThinPointer inst.Provenance)) =
      pure ret_local_ptr := by
    simp [SpecMap.indexAtM, hloc, Option.unwrapM]
  rw [hstack, pure_bind]
  dsimp only
  simp only [h1, pure_bind, h2, h3, h4, hpop]
  rfl

theorem evalTerminatorLang_return_backToCaller {M : Type} [inst : Memory M]
    (caller_fr fr : StackFrame M) (caller_rest : SpecList (StackFrame M))
    (st : ThreadState) (up : SpecList (ThinPointer inst.Provenance))
    (env : GlobalEnv M) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer inst.Provenance)
    (callee_ty : Ty) (callee_lay : LayoutStrategy) (align : Align)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hty : fr.func.locals.get fr.func.ret = some callee_ty)
    (hlay : callee_ty.layout inst.T = .ret callee_lay)
    (hal : callee_lay.expectAlign "the return value is a local and thus sized" = .ret align)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr) :
    (Thread.mk (caller_rest ++ [caller_fr, fr]) st up).evalTerminatorLang env .Return = (do
      let ret_val ← env.typedLoadLang ret_local_ptr callee_ty align .None
      fr.teardownLocalsLang
      env.typedStoreLang caller_ret_ptr ret_val callee_ty align .None
      liftM ((Thread.mk (caller_rest ++ [caller_fr]) st up).jumpToBlock nb)) := by
  unfold Thread.evalTerminatorLang
  dsimp only
  have hstack : (Thread.mk (caller_rest ++ [caller_fr, fr]) st up).mutateCurStack (m := LangStepM M)
      (fun stack => do
        let (popped, rest) := SpecList.pop stack
        let fr' ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
        pure (fr', rest)) = pure (fr, Thread.mk (caller_rest ++ [caller_fr]) st up) := by
    unfold Thread.mutateCurStack
    have hconc : caller_rest ++ [caller_fr, fr] = (caller_rest ++ [caller_fr]) ++ [fr] := by simp
    simp only [hconc, SpecList.pop, List.getLast?_concat, List.dropLast_concat, Option.unwrapM]
    rfl
  have h1 : (liftM (fr.func.locals.indexAtM fr.func.ret) : LangStepM M Ty) = pure callee_ty := by
    simp [SpecMap.indexAtM, hty, Option.unwrapM]
  have h2 : (liftM (callee_ty.layout inst.T) : LangStepM M LayoutStrategy) = pure callee_lay := by
    rw [hlay]; rfl
  have h3 : (liftM (callee_lay.expectAlign "the return value is a local and thus sized") :
      LangStepM M Align) = pure align := by rw [hal]; rfl
  have h4 : (liftM (fr.locals.indexAtM fr.func.ret) : LangStepM M (ThinPointer inst.Provenance)) =
      pure ret_local_ptr := by
    simp [SpecMap.indexAtM, hloc, Option.unwrapM]
  have hne : (!(caller_rest ++ [caller_fr]).isEmpty) = true := by simp
  rw [hstack, pure_bind]
  dsimp only
  simp only [h1, pure_bind, h2, h3, h4, hpop, hne, assertM]
  rfl

theorem evalIntrinsicLang_allocate {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (sizeBytes alignBytes : Int) (szTy alTy : Ty) (ptr_ty : PtrType)
    (size : Size) (align : Align)
    (hsz : Size.fromBytes sizeBytes = some size)
    (hal : Align.fromBytes alignBytes = some align)
    (hmeta : ptr_ty.metaKind = .None) :
    self.evalIntrinsicLang env .Allocate [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] (.Ptr ptr_ty) = (do
      let alloc ← triggerMem (.allocate .Heap size align)
      return (.Ptr (alloc.widen none), self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  simp [SpecList.len, SpecList.indexAtM, assertM, Option.unwrapM, liftM_pure_lang, hsz, hal, hmeta, bne]
  rfl

theorem evalIntrinsicLang_deallocate {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (sizeBytes alignBytes : Int)
    (ptrTy szTy alTy : Ty) (size : Size) (align : Align)
    (hsz : Size.fromBytes sizeBytes = some size)
    (hal : Align.fromBytes alignBytes = some align) :
    self.evalIntrinsicLang env .Deallocate
      [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] unitTy = (do
      triggerMem (.deallocate ptr .Heap size align)
      return (unitValue, self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  have hunit : (unitTy == unitTy) = true := by
    simp [BEq.beq, unitTy]; unfold Ty.beq; simp [Ty.beqFields, Ty.beqOpt]; rfl
  simp [SpecList.len, SpecList.indexAtM, assertM, Option.unwrapM, liftM_pure_lang, hsz, hal,
    ThinPointer.widen, bne, hunit]

theorem evalIntrinsicLang_pointerExposeProvenance {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (ptrTy : Ty) :
    self.evalIntrinsicLang env .PointerExposeProvenance
      [(.Ptr (ptr.widen none), ptrTy)] (.Int { signed := .Unsigned, size := Target.ptrSize inst.T }) = (do
      triggerCast (.expose ptr)
      return (.Int ptr.addr, self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  have hty : (Ty.Int { signed := .Unsigned, size := Target.ptrSize inst.T } ==
      Ty.Int { signed := .Unsigned, size := Target.ptrSize inst.T }) = true := by
    simp [BEq.beq]; unfold Ty.beq
    cases Target.ptrSize inst.T
    simp [BEq.beq, instBEqIntType.beq, instBEqSize.beq]; rfl
  simp [SpecList.len, SpecList.indexAtM, assertM, Option.unwrapM, liftM_pure_lang,
    ThinPointer.widen, bne, hty]

theorem evalIntrinsicLang_printStdout {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (args : SpecList (Value inst.Provenance × Ty)) :
    self.evalIntrinsicLang env .PrintStdout args unitTy = (do
      liftSpecLang (GlobalEnv.evalPrint env.stdout args)
      return (unitValue, self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  have hunit : (unitTy == unitTy) = true := by
    simp [BEq.beq, unitTy]; unfold Ty.beq; simp [Ty.beqFields, Ty.beqOpt]; rfl
  simp [bne, hunit]

theorem evalIntrinsicLang_exit {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (args : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    self.evalIntrinsicLang env .Exit args ret_ty = (do
      let val ← GlobalEnv.exitLang (M := M)
      return (val, self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  rfl

theorem evalTerminatorLang_intrinsic {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName) :
    self.evalTerminatorLang env (.Intrinsic intrinsic arguments ret_expr (some nb)) = (do
      let ((ret_place, ret_ty), self1) ← self.evalPlaceLang env ret_expr
      let (evalArgs, self2) ← SpecList.mapStateM arguments self1 fun arg th => th.evalValueLang env arg
      let (value, self3) ← self2.evalIntrinsicLang env intrinsic evalArgs ret_ty
      env.placeStoreLang ret_place value ret_ty
      liftM (self3.jumpToBlock nb)) := rfl

theorem Thread.stepLang_stmt_singleton {M : Type} [Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == SpecList.len blk.statements) = false)
    (hstmt : SpecList.indexAtM blk.statements fr.next_stmt = .ret stmt) :
    (Thread.mk [fr] st up).stepLang env = (do
      let self1 ← (Thread.mk [fr] st up).evalStatementLang env stmt
      let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr' =>
        pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })
      return self2) := by
  unfold Thread.stepLang
  have hcur : (liftM (Thread.mk [fr] st up).curFrame : LangStepM M (StackFrame M)) = pure fr := rfl
  have hb : (liftM (fr.func.blocks.indexAtM fr.next_block) : LangStepM M BasicBlock) = pure blk := by
    simp [SpecMap.indexAtM, hblk, Option.unwrapM, liftM_pure_lang]
  have hs : (liftM (SpecList.indexAtM blk.statements fr.next_stmt) : LangStepM M Statement) = pure stmt := by
    rw [hstmt]; rfl
  rw [hcur, pure_bind, hb, pure_bind]
  dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hs, pure_bind]

theorem Thread.stepLang_terminator_singleton {M : Type} [Memory M]
    (fr : StackFrame M) (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : fr.next_stmt == SpecList.len blk.statements) :
    (Thread.mk [fr] st up).stepLang env =
      (Thread.mk [fr] st up).evalTerminatorLang env blk.terminator := by
  unfold Thread.stepLang
  have hcur : (liftM (Thread.mk [fr] st up).curFrame : LangStepM M (StackFrame M)) = pure fr := rfl
  have hb : (liftM (fr.func.blocks.indexAtM fr.next_block) : LangStepM M BasicBlock) = pure blk := by
    simp [SpecMap.indexAtM, hblk, Option.unwrapM, liftM_pure_lang]
  rw [hcur, pure_bind, hb, pure_bind]
  dsimp only
  simp only [heq, ↓reduceIte]

end StepReductions

end MiniRust.Iris
