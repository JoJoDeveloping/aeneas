import Proofs.MiniRust.Iris.ConcLangWP
import Proofs.MiniRust.Iris.MachineInit

/-!
# Call/Return Lifecycle, Multi-Frame Stepping, and Stack-Polymorphic Function Specs (`CallWP`)

1. Multi-frame `stepLang` reductions (`Thread.stepLang_stmt`, `Thread.stepLang_terminator`) and
   weakest-precondition wrappers (`iwp_stepLang_stmt`, `iwp_stepLang_terminator`) for arbitrary
   `stack := callers ++ [fr]` over `langH`.
2. Complete `ArgumentExpr` and Call/Return frame lifecycle:
   - `iwp_evalArgumentLang_byValue`, `iwp_evalArgumentLang_inPlace`,
     `iwp_evalArgumentLang_inPlace_noSafePtrs`, `evalArgsWP`, `evalArgsWP_mono`,
     `iwp_evalArgumentsLang`, `iwp_evalArgumentsLang_nil`, `iwp_evalArgumentsLang_cons`
   - General `iwp_createFrameLang` for arbitrary `func.locals` and `func.args`
   - General `iwp_teardownLocalsLang` for arbitrary `fr.locals`
   - `iwp_evalCallLang`, `iwp_evalTerminator_call_complete`, `iwp_evalTerminator_return_complete`
3. Unified stack- and thread-polymorphic `fn_wp` / `fn_spec` directly on `threadWP`,
   Löb recursion (`fn_spec_loeb`, `prog_fn_specs_sound`), `threadWP_call_spec`, and
   compatibility aliases (`par_fn_wp`, `par_fn_spec`, `par_fn_spec_loeb`,
   `par_prog_fn_specs_sound`, `par_thread_steps_call_spec`, `iwp_thread_steps_call_spec`).
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

section SpecMapAndListSepHelpers

private theorem ord_then_eq_callwp (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private instance : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_callwp, ord_then_eq_callwp]
    exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd Name where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_callwp] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd Name where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_callwp]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_callwp] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_callwp, ord_then_eq_callwp]
    exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_callwp] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_callwp]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_callwp] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private theorem specMap_insertOnly_nil_callwp {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v).entries = [(k, v)] := rfl

private theorem specMap_insertOnly_cons_callwp {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_get_insertOnly_self_callwp {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    (m.insertOnly k v).get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil_callwp, List.find?,
      Std.ReflCmp.compare_self, beq_self_eq_true]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons_callwp]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, Std.ReflCmp.compare_self]
    | eq => simp [List.find?, Std.ReflCmp.compare_self]
    | gt =>
      have hne : (compare ek k == .eq) = false := by
        have hswap : compare ek k = .lt := by
          have := Std.OrientedOrd.eq_swap (a := ek) (b := k)
          rw [hcmp] at this; cases h : compare ek k <;> simp_all
        simp [hswap]
      simp only [List.find?, hne]
      exact ih

private theorem specMap_get_insertOnly_ne_callwp {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') (v : V) :
    (m.insertOnly k v).get k' = m.get k' := by
  cases m with | mk entries =>
  have hncmp : (compare k k' == .eq) = false := by
    cases h : compare k k' <;> simp
    exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
  induction entries with
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil_callwp, List.find?, hncmp]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons_callwp]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, hncmp]
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq; simp [List.find?, hncmp]
    | gt =>
      simp only [SpecMap.get, List.find?] at ih ⊢
      cases compare ek k' <;> simp [ih]

private theorem specMap_remove_nil_callwp {K V : Type} [Ord K] (k : K) :
    (SpecMap.mk ([] : List (K × V))).remove k = (none, ⟨[]⟩) := rfl

private theorem specMap_remove_cons_callwp {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    m.remove k = (none, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil => exact specMap_remove_nil_callwp k
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    have htl : ∀ p ∈ tl, p.1 ≠ k := fun p hp => hnot p (by simp [hp])
    rw [specMap_remove_cons_callwp]
    cases hcmp : compare k ek with
    | lt => rfl
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      dsimp only
      rw [ih htl]

private theorem specMap_remove_cons_head {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (k : K) (v : V) (rest : List (K × V)) :
    (SpecMap.mk ((k, v) :: rest)).remove k = (some v, ⟨rest⟩) := by
  rw [specMap_remove_cons_callwp, Std.ReflOrd.compare_self (a := k)]

private theorem specMap_insertOnly_entries_perm {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    List.Perm (m.insertOnly k v).entries ((k, v) :: m.entries) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    rw [specMap_insertOnly_nil_callwp]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    have htl : ∀ p ∈ tl, p.1 ≠ k := fun p hp => hnot p (by simp [hp])
    rw [specMap_insertOnly_cons_callwp]
    cases hcmp : compare k ek with
    | lt => exact .refl _
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      exact ((ih htl).cons (ek, ev)).trans (List.Perm.swap (k, v) (ek, ev) tl)

private theorem specMap_insertOnly_mem_iff {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k)
    (p : K × V) :
    p ∈ (m.insertOnly k v).entries ↔ p = (k, v) ∨ p ∈ m.entries := by
  have hperm := specMap_insertOnly_entries_perm m k v hnot
  simpa [List.mem_cons] using hperm.mem_iff (a := p)

private theorem specMap_mem_insertOnly_entries_callwp {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (k : K) (v : V) (entries : List (K × V)) {p : K × V}
    (hp : p ∈ ((SpecMap.mk entries).insertOnly k v).entries) :
    p = (k, v) ∨ p ∈ entries := by
  induction entries with
  | nil =>
    rw [specMap_insertOnly_nil_callwp] at hp
    simp only [List.mem_singleton] at hp
    exact Or.inl hp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_insertOnly_cons_callwp] at hp
    cases hcmp : compare k ek <;> rw [hcmp] at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mpr hp')
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hp')
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hp' with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ htl)

theorem specMap_insertOnly_pairwise_lt {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V)
    (hpw : List.Pairwise (fun p q => compare p.1 q.1 = .lt) m.entries) :
    List.Pairwise (fun p q => compare p.1 q.1 = .lt) (m.insertOnly k v).entries := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    rw [specMap_insertOnly_nil_callwp]
    exact List.pairwise_singleton _ _
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have h1 := List.pairwise_cons.mp hpw
    rw [specMap_insertOnly_cons_callwp]
    cases hcmp : compare k ek with
    | lt =>
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hcmp
      · exact Std.TransCmp.lt_trans (cmp := compare) hcmp (h1.1 p hp')
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      refine List.pairwise_cons.mpr ⟨?_, h1.2⟩
      intro p hp
      exact h1.1 p hp
    | gt =>
      refine List.pairwise_cons.mpr ⟨?_, ih h1.2⟩
      intro p hp
      rcases specMap_mem_insertOnly_entries_callwp k v tl hp with rfl | hp'
      · have := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at this
        cases h : compare ek k <;> simp_all
      · exact h1.1 p hp'

theorem listSep_perm {GF : BundledGFunctors} {α : Type} (P : α → IProp GF)
    {xs ys : List α} (h : List.Perm xs ys) :
    listSep P xs ⊣⊢ listSep P ys := by
  induction h with
  | nil => exact .rfl
  | cons x _ ih =>
    dsimp only [listSep]
    exact sep_congr .rfl ih
  | swap x y zs =>
    dsimp only [listSep]
    exact sep_assoc.symm.trans ((sep_congr sep_comm .rfl).trans sep_assoc)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listSep_split_at {GF : BundledGFunctors} {α : Type} (P : α → IProp GF)
    (pref suff : List α) (x : α) :
    listSep P (pref ++ x :: suff) ⊣⊢ iprop(P x ∗ listSep P (pref ++ suff)) := by
  have hp : List.Perm (pref ++ x :: suff) (x :: (pref ++ suff)) :=
    List.perm_middle
  exact (listSep_perm P hp).trans .rfl

end SpecMapAndListSepHelpers

section MultiFrameStepLemmas

theorem Thread.curFrame_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M))) :
    (Thread.mk (callers ++ [fr]) st up).curFrame = .ret fr := by
  unfold Thread.curFrame SpecList.last
  simp
  rfl

theorem Thread.mutateCurFrame_append_singleton_panic {M : Type} [Memory M] {O : Type}
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (f : StackFrame M → PanicM (O × StackFrame M)) :
    (Thread.mk (callers ++ [fr]) st up).mutateCurFrame f = (do
      let (out, fr') ← f fr
      return (out, Thread.mk (callers ++ [fr']) st up)) := by
  unfold Thread.mutateCurFrame
  have hne : (callers ++ [fr]).isEmpty = false := by cases callers <;> rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold SpecList.mutateAtM SpecList.len SpecList.indexAtM
  have hlen_eq : Int.ofNat (callers ++ [fr]).length - 1 = Int.ofNat callers.length := by
    simp [List.length_append]
  have hge : decide (Int.ofNat callers.length ≥ 0) = true :=
    decide_eq_true (Int.natCast_nonneg _)
  have hget : (callers ++ [fr])[callers.length]? = some fr := by simp
  have hnat : (Int.ofNat callers.length).toNat = callers.length := rfl
  simp only [hlen_eq, assertM, hge, ↓reduceIte, Option.unwrapM, Bind.bind, Pure.pure,
    Specr.ITree.bind, Specr.ITree.pure, liftM, MonadLiftT.monadLift]
  rw [hnat, hget]
  dsimp only [Specr.ITree.bind]
  have hbind : ∀ {α β γ : Type} (t : Specr.ITree PanicSig α)
      (g : α → Specr.ITree PanicSig β) (h : β → Specr.ITree PanicSig γ),
      Specr.ITree.bind (Specr.ITree.bind t g) h =
        Specr.ITree.bind t (fun a => Specr.ITree.bind (g a) h) := by
    intro α β γ t g h
    induction t with
    | ret a => rfl
    | vis q k ih => simp only [Specr.ITree.bind]; congr 1; funext r; exact ih r
  rw [hbind]
  congr 1; funext (out, fr')
  have hset' : (callers ++ [fr]).set callers.length fr' = callers ++ [fr'] := by
    induction callers with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp only [Specr.ITree.bind, hset']

theorem Thread.jumpToBlock_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (block : BbName) :
    (Thread.mk (callers ++ [fr]) st up).jumpToBlock block =
      .ret (Thread.mk (callers ++ [fr.jumpToBlock block]) st up) := by
  unfold Thread.jumpToBlock
  rw [Thread.mutateCurFrame_append_singleton_panic]
  rfl

theorem Thread.stepLang_stmt {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == SpecList.len blk.statements) = false)
    (hstmt : SpecList.indexAtM blk.statements fr.next_stmt = .ret stmt) :
    (Thread.mk (callers ++ [fr]) st up).stepLang env = (do
      let self1 ← (Thread.mk (callers ++ [fr]) st up).evalStatementLang env stmt
      let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr' =>
        pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })
      return self2) := by
  unfold Thread.stepLang
  have hcur : (liftM (Thread.mk (callers ++ [fr]) st up).curFrame : LangStepM M (StackFrame M)) = pure fr := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
    rw [Thread.curFrame_append_singleton]; rfl
  have hb : (liftM (fr.func.blocks.indexAtM fr.next_block) : LangStepM M BasicBlock) = pure blk := by
    simp [SpecMap.indexAtM, hblk, Option.unwrapM, liftM_pure_lang]
  have hs : (liftM (SpecList.indexAtM blk.statements fr.next_stmt) : LangStepM M Statement) = pure stmt := by
    rw [hstmt]; rfl
  rw [hcur, pure_bind, hb, pure_bind]
  dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hs, pure_bind]

theorem Thread.stepLang_terminator {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : fr.next_stmt == SpecList.len blk.statements) :
    (Thread.mk (callers ++ [fr]) st up).stepLang env =
      (Thread.mk (callers ++ [fr]) st up).evalTerminatorLang env blk.terminator := by
  unfold Thread.stepLang
  have hcur : (liftM (Thread.mk (callers ++ [fr]) st up).curFrame : LangStepM M (StackFrame M)) = pure fr := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
    rw [Thread.curFrame_append_singleton]; rfl
  have hb : (liftM (fr.func.blocks.indexAtM fr.next_block) : LangStepM M BasicBlock) = pure blk := by
    simp [SpecMap.indexAtM, hblk, Option.unwrapM, liftM_pure_lang]
  rw [hcur, pure_bind, hb, pure_bind]
  dsimp only
  simp only [heq, ↓reduceIte]

private theorem mutateCurFrame_nextStmt_eq_callwp {M : Type} [Memory M]
    (th : Thread M) (init : List (StackFrame M)) (fr : StackFrame M)
    (hstack : th.stack = init ++ [fr]) :
    (th.mutateCurFrame (m := PanicM) fun fr' => pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })) =
      .ret ((), { th with stack := init ++ [{ fr with next_stmt := fr.next_stmt + 1 }] }) := by
  rcases th with ⟨stack, st, up⟩
  dsimp only at hstack
  subst hstack
  rw [Thread.mutateCurFrame_append_singleton_panic]
  rfl

theorem iwp_stepLang_stmt {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (heval : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalStatementLang env stmt).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1]⌝ ∗
        Φ { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }) }}) :
    P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  rw [Thread.stepLang_stmt callers fr st up env blk stmt hblk hne hstmt]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := heval $$ HP
  iapply wpi_wand $$ H1
  iintro %th1 ⟨%init1, %fr1, %hstack, HΦ⟩
  have hmut : (liftM (th1.mutateCurFrame (m := PanicM) fun fr' =>
      pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })) :
      LangStepM (BasicMem T) (Unit × Thread (BasicMem T))) =
      pure ((), { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
    rw [mutateCurFrame_nextStmt_eq_callwp th1 init1 fr1 hstack]; rfl
  rw [hmut, pure_bind, embedLangStep_pure]
  iapply wpi_pure
  iexact HΦ

theorem iwp_stepLang_terminator {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hterm : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env
        blk.terminator).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  rw [Thread.stepLang_terminator callers fr st up env blk hblk heq]
  exact hterm

end MultiFrameStepLemmas

section ArgumentEvalWP

private theorem place_pts_to_uninit_and_valid {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p (.own 1) v ty ⊢@{IProp GF}
      iprop(place_pts_uninit T env p (.own 1) ty ∗ val_valid T env v ty) := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, %_, Hraw, Hv⟩
  isplitl [Hraw]
  · iexists bs; iexact Hraw
  · iexact Hv

private theorem place_pts_to_uninit_callwp {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, %_, Hraw, _⟩
  iexists bs; iexact Hraw

theorem iwp_evalArgumentLang_byValue {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (valExpr : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env valExpr).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    P ⊢ WPi (embedLangStep tid (self.evalArgumentLang env (.ByValue valExpr)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} :=
  hval

theorem iwp_evalArgumentLang_inPlace {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env placeExpr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ v D,
        ⌜ty.Wf T env.prog ∧
          (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
            langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        place_pts T env p (.own 1) v ty ∗ D ∗
        (place_pts_uninit T env p (.own 1) ty ∗ val_valid T env v ty ∗ D -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalArgumentLang env (.InPlace placeExpr)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalArgumentLang
  dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (self.evalPlaceLang env placeExpr))
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res
  rcases res with ⟨⟨p, ty⟩, th1⟩
  iintro ⟨%v, %D, %⟨hwf, hDeref⟩, Hp, HD, Hwand⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.placeLoadLang p ty))
  ihave Hld := iwp_placeLoad SpawnOblig NoErrPost tid env p (.own 1) v ty D hwf hDeref $$ [Hp HD]
  · isplitl [Hp]; · iexact Hp
    · iexact HD
  iapply wpi_wand $$ Hld
  iintro %val ⟨%hval, Hp', HD'⟩; subst val
  ihave ⟨Huninit, Hv⟩ := place_pts_to_uninit_and_valid env p v ty $$ Hp'
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.prepareForInplacePassingLang p ty))
  ihave Hprep := iwp_prepareForInplacePassingLang SpawnOblig NoErrPost tid env p ty $$ Huninit
  iapply wpi_wand $$ Hprep
  iintro %u Huninit'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  isplitl [Huninit']; · iexact Huninit'
  isplitl [Hv]; · iexact Hv
  iexact HD'

theorem iwp_evalArgumentLang_inPlace_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env placeExpr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ v,
        ⌜ty.Wf T env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
        place_pts T env p (.own 1) v ty ∗
        (place_pts_uninit T env p (.own 1) ty ∗ val_valid T env v ty -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalArgumentLang env (.InPlace placeExpr)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalArgumentLang_inPlace SpawnOblig TermPost tid self env placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res
  rcases res with ⟨⟨p, ty⟩, th1⟩
  iintro ⟨%v, %⟨hwf, hno⟩, Hp, Hwand⟩
  ihave ⟨Hp', #Hv⟩ := (show place_pts T env p (.own 1) v ty ⊢@{IProp GF}
      iprop(place_pts T env p (.own 1) v ty ∗ val_valid T env v ty) from by
    unfold place_pts
    iintro ⟨%bs, %hdec, Hraw, #Hv⟩
    isplitl [Hraw]
    · iexists bs; isplitr; · ipureintro; exact hdec
      isplitl [Hraw]; · iexact Hraw
      · iexact Hv
    · iexact Hv) $$ Hp
  iexists v, iprop(val_valid T env v ty)
  isplitr
  · ipureintro
    refine ⟨hwf, ?_⟩
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv'
    iapply wpi_wand $$ Hdf
    iintro %u _; cases u; iexact Hv'
  isplitl [Hp']; · iexact Hp'
  isplitr [Hwand]; · iexact Hv
  iintro ⟨Huninit, Hv1, _⟩
  iapply Hwand
  isplitl [Huninit]; · iexact Huninit
  iexact Hv1

/-- Recursive weakest-precondition combinator for evaluating `SpecList ArgumentExpr` left-to-right. -/
def evalArgsWP {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) :
    SpecList ArgumentExpr → Thread (BasicMem T) →
    (SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) → IProp GF
  | [], th, Φ => Φ ([], th)
  | arg :: rest, th, Φ =>
    WPi (embedLangStep tid (th.evalArgumentLang env arg).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun (v, th1) => evalArgsWP SpawnOblig tid env rest th1 (fun (vs, th2) => Φ (v :: vs, th2)) }}

theorem evalArgsWP_mono {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (args : SpecList ArgumentExpr) (th : Thread (BasicMem T))
    (Φ Ψ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    (∀ res, Φ res -∗ Ψ res) ∗ evalArgsWP SpawnOblig tid env args th Φ ⊢
      evalArgsWP SpawnOblig tid env args th Ψ := by
  induction args generalizing th Φ Ψ with
  | nil =>
    dsimp only [evalArgsWP]
    iintro ⟨Hwand, Hφ⟩
    iapply Hwand $$ Hφ
  | cons arg rest ih =>
    dsimp only [evalArgsWP]
    iintro ⟨Hwand, Hwp⟩
    iapply wpi_wand $$ Hwp
    iintro %res Hrest
    rcases res with ⟨v, th1⟩
    iapply (ih th1 (fun (vs, th2) => Φ (v :: vs, th2)) (fun (vs, th2) => Ψ (v :: vs, th2)))
    isplitl [Hwand]
    · iintro %res2
      rcases res2 with ⟨vs, th2⟩
      iintro Hφ
      iapply Hwand $$ Hφ
    · iexact Hrest

theorem iwp_evalArgumentsLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (args : SpecList ArgumentExpr) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    evalArgsWP SpawnOblig tid env args th Φ ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM args th fun arg th' => th'.evalArgumentLang env arg).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  induction args generalizing TermPost th Φ with
  | nil =>
    dsimp only [evalArgsWP, SpecList.mapStateM]
    rw [embedLangStep_pure]
    iintro Hφ; iapply wpi_pure; iexact Hφ
  | cons arg rest ih =>
    dsimp only [evalArgsWP, SpecList.mapStateM]
    iintro Hwp
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (th.evalArgumentLang env arg))
    iapply wpi_wand $$ Hwp
    iintro %res Hrest
    rcases res with ⟨v, th1⟩
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
    ihave Hih := ih NoErrPost th1 (fun (vs, th2) => Φ (v :: vs, th2)) $$ Hrest
    iapply wpi_wand $$ Hih
    iintro %res2 HΦ
    rcases res2 with ⟨vs, th2⟩
    rw [embedLangStep_pure]
    iapply wpi_pure; iexact HΦ

theorem iwp_evalArgumentsLang_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM [] th fun arg th' => th'.evalArgumentLang env arg).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} :=
  iwp_evalArgumentsLang SpawnOblig TermPost tid env [] th Φ

theorem iwp_evalArgumentsLang_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (arg : ArgumentExpr) (rest : SpecList ArgumentExpr) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (th.evalArgumentLang env arg).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun (v, th1) => WPi (embedLangStep tid
        (SpecList.mapStateM rest th1 fun a t => t.evalArgumentLang env a).run) @>
        langH T SpawnOblig NoErrPost; ⊤
        {{ fun (vs, th2) => Φ (v :: vs, th2) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (SpecList.mapStateM (arg :: rest) th fun a t => t.evalArgumentLang env a).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  dsimp only [SpecList.mapStateM]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res H2
  rcases res with ⟨v, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ H2
  iintro %res2 HΦ
  rcases res2 with ⟨vs, th2⟩
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

end ArgumentEvalWP

section AbiAndWfHelpers

private theorem panicM_bind_ret_eq {α β : Type} (m : PanicM α) (f : α → PanicM β) (b : β)
    (h : (m >>= f) = .ret b) : ∃ a, m = .ret a ∧ f a = .ret b := by
  cases m with
  | ret a => exact ⟨a, rfl, h⟩
  | vis q k => cases h

private theorem checkAbiCompatibility_patterned_left (inner ty2 : Ty) (pat : PrimPattern) :
    checkAbiCompatibility (.PatternedPrim inner pat) ty2 = checkAbiCompatibility inner ty2 := by
  rw [checkAbiCompatibility.eq_def]

private theorem checkAbiCompatibility_patterned_right (ty1 inner : Ty) (pat : PrimPattern) :
    checkAbiCompatibility ty1 (.PatternedPrim inner pat) = checkAbiCompatibility ty1 inner := by
  match ty1 with
  | .PatternedPrim t1 p1 =>
    rw [checkAbiCompatibility_patterned_left, checkAbiCompatibility_patterned_left]
    exact checkAbiCompatibility_patterned_right t1 inner pat
  | .Int _ | .Bool | .Ptr _ | .Tuple _ _ _ | .Array _ _
  | .Union _ _ _ _ | .Enum _ _ _ _ _ | .Slice _ | .TraitObject _ =>
    rw [checkAbiCompatibility.eq_def]
termination_by sizeOf ty1
decreasing_by simp_wf; omega

private theorem intType_beq_eq {a b : IntType} (h : (a == b) = true) : a = b := by
  cases a with | mk sa sza => cases b with | mk sb szb =>
  cases sza with | mk na => cases szb with | mk nb =>
  cases sa <;> cases sb <;>
    simp [BEq.beq, instBEqIntType.beq, instBEqSignedness.beq, instBEqSize.beq,
      Signedness.ctorIdx] at h
  · subst h; rfl
  · subst h; rfl

private theorem pointerMetaKind_beq_eq {a b : PointerMetaKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    simp [BEq.beq, instBEqPointerMetaKind.beq, instBEqTraitName.beq, instBEqName.beq] at h <;>
    try rfl
  rename_i t1 t2
  cases t1 with | mk r1 => cases t2 with | mk r2 =>
  cases r1 with | mk n1 => cases r2 with | mk n2 =>
  simp only at h; subst h; rfl

private theorem size_beq_eq {a b : Size} (h : (a == b) = true) : a = b := by
  cases a with | mk na => cases b with | mk nb =>
  simp [BEq.beq, instBEqSize.beq] at h
  subst h; rfl

private theorem align_beq_eq {a b : Align} (h : (a == b) = true) : a = b := by
  cases a with | mk la => cases b with | mk lb =>
  simp [BEq.beq, instBEqAlign.beq] at h
  subst h; rfl

private theorem checkAbiCompatibility_layout_aux (T : Type) [Target T] :
    ∀ (a b : Ty), checkAbiCompatibility a b = .ret true →
      a.layout? T = b.layout? T ∧ a.layout T = b.layout T
  | .PatternedPrim a' _, b, h => by
    rw [checkAbiCompatibility_patterned_left] at h
    have ih := checkAbiCompatibility_layout_aux T a' b h
    exact ⟨ih.1, ih.2⟩
  | .Int i1, .PatternedPrim b' _, h | .Bool, .PatternedPrim b' _, h | .Ptr _, .PatternedPrim b' _, h
  | .Tuple _ _ _, .PatternedPrim b' _, h | .Array _ _, .PatternedPrim b' _, h
  | .Union _ _ _ _, .PatternedPrim b' _, h | .Enum _ _ _ _ _, .PatternedPrim b' _, h
  | .Slice _, .PatternedPrim b' _, h | .TraitObject _, .PatternedPrim b' _, h => by
    rw [checkAbiCompatibility_patterned_right] at h
    have ih := checkAbiCompatibility_layout_aux T _ b' h
    exact ⟨ih.1, ih.2⟩
  | .Int i1, .Int i2, h => by
    rw [checkAbiCompatibility.eq_def] at h
    have heq := intType_beq_eq (Specr.ITree.ret.inj h)
    subst heq; exact ⟨rfl, rfl⟩
  | .Bool, .Bool, _ => ⟨rfl, rfl⟩
  | .Ptr p1, .Ptr p2, h => by
    rw [checkAbiCompatibility.eq_def] at h
    have hmk := pointerMetaKind_beq_eq (Specr.ITree.ret.inj h)
    simp [Ty.layout?, Ty.layout, hmk]
  | .Tuple cFields cHead cUnsized, .Tuple kFields kHead kUnsized, h => by
    rw [checkAbiCompatibility.eq_def] at h
    dsimp only at h
    obtain ⟨_, h1, h2⟩ := panicM_bind_ret_eq _ _ _ h
    obtain ⟨_, h3, h4⟩ := panicM_bind_ret_eq _ _ _ h2
    have hcu : cUnsized = none := by cases cUnsized with | none => rfl | some _ => cases h1
    have hku : kUnsized = none := by cases kUnsized with | none => rfl | some _ => cases h3
    subst hcu hku
    by_cases hlen : (cFields.length != kFields.length) = true
    · simp [hlen] at h4; cases h4
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h4
      obtain ⟨_, _, h5⟩ := panicM_bind_ret_eq _ _ _ h4
      have hres := Specr.ITree.ret.inj h5
      simp only [Bool.and_eq_true] at hres
      rcases hres with ⟨⟨_, hsz⟩, hal⟩
      have hsz' := size_beq_eq hsz
      have hal' := align_beq_eq hal
      simp only [Ty.layout?, Ty.layout, hsz', hal']
      exact ⟨trivial, trivial⟩
  | .Array cElem cCount, .Array kElem kCount, h => by
    rw [checkAbiCompatibility.eq_def] at h
    dsimp only at h
    obtain ⟨elemOk, helem, hret⟩ := panicM_bind_ret_eq _ _ _ h
    have hres := Specr.ITree.ret.inj hret
    simp only [Bool.and_eq_true, beq_iff_eq] at hres
    rcases hres with ⟨rfl, rfl⟩
    have ih := checkAbiCompatibility_layout_aux T cElem kElem helem
    simp only [Ty.layout?, Ty.layout, ih.1, ih.2]
    exact ⟨trivial, trivial⟩
  | .Union cFields cChunks cSize cAlign, .Union kFields kChunks kSize kAlign, h => by
    rw [checkAbiCompatibility.eq_def] at h
    dsimp only at h
    by_cases hlen : (cFields.length != kFields.length) = true
    · simp [hlen] at h; cases h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h5⟩ := panicM_bind_ret_eq _ _ _ h
      have hres := Specr.ITree.ret.inj h5
      simp only [Bool.and_eq_true] at hres
      rcases hres with ⟨⟨⟨_, _⟩, hsz⟩, hal⟩
      have hsz' := size_beq_eq hsz
      have hal' := align_beq_eq hal
      subst hsz' hal'; exact ⟨rfl, rfl⟩
  | .Enum ⟨cEntries⟩ cDiscTy cDisc cSize cAlign,
    .Enum ⟨kEntries⟩ kDiscTy kDisc kSize kAlign, h => by
    rw [checkAbiCompatibility.eq_def] at h
    dsimp only at h
    by_cases hlen : (cEntries.length != kEntries.length) = true
    · simp [hlen] at h; cases h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h5⟩ := panicM_bind_ret_eq _ _ _ h
      have hres := Specr.ITree.ret.inj h5
      simp only [Bool.and_eq_true] at hres
      rcases hres with ⟨⟨⟨⟨_, _⟩, _⟩, hsz⟩, hal⟩
      have hsz' := size_beq_eq hsz
      have hal' := align_beq_eq hal
      subst hsz' hal'; exact ⟨rfl, rfl⟩
  | .Int _, .Bool, h | .Int _, .Ptr _, h | .Int _, .Tuple _ _ _, h
  | .Int _, .Array _ _, h | .Int _, .Union _ _ _ _, h | .Int _, .Enum _ _ _ _ _, h
  | .Int _, .Slice _, h | .Int _, .TraitObject _, h
  | .Bool, .Int _, h | .Bool, .Ptr _, h | .Bool, .Tuple _ _ _, h
  | .Bool, .Array _ _, h | .Bool, .Union _ _ _ _, h | .Bool, .Enum _ _ _ _ _, h
  | .Bool, .Slice _, h | .Bool, .TraitObject _, h
  | .Ptr _, .Int _, h | .Ptr _, .Bool, h | .Ptr _, .Tuple _ _ _, h
  | .Ptr _, .Array _ _, h | .Ptr _, .Union _ _ _ _, h | .Ptr _, .Enum _ _ _ _ _, h
  | .Ptr _, .Slice _, h | .Ptr _, .TraitObject _, h
  | .Tuple _ _ _, .Int _, h | .Tuple _ _ _, .Bool, h | .Tuple _ _ _, .Ptr _, h
  | .Tuple _ _ _, .Array _ _, h | .Tuple _ _ _, .Union _ _ _ _, h | .Tuple _ _ _, .Enum _ _ _ _ _, h
  | .Tuple _ _ _, .Slice _, h | .Tuple _ _ _, .TraitObject _, h
  | .Array _ _, .Int _, h | .Array _ _, .Bool, h | .Array _ _, .Ptr _, h
  | .Array _ _, .Tuple _ _ _, h | .Array _ _, .Union _ _ _ _, h | .Array _ _, .Enum _ _ _ _ _, h
  | .Array _ _, .Slice _, h | .Array _ _, .TraitObject _, h
  | .Union _ _ _ _, .Int _, h | .Union _ _ _ _, .Bool, h | .Union _ _ _ _, .Ptr _, h
  | .Union _ _ _ _, .Tuple _ _ _, h | .Union _ _ _ _, .Array _ _, h | .Union _ _ _ _, .Enum _ _ _ _ _, h
  | .Union _ _ _ _, .Slice _, h | .Union _ _ _ _, .TraitObject _, h
  | .Enum _ _ _ _ _, .Int _, h | .Enum _ _ _ _ _, .Bool, h | .Enum _ _ _ _ _, .Ptr _, h
  | .Enum _ _ _ _ _, .Tuple _ _ _, h | .Enum _ _ _ _ _, .Array _ _, h | .Enum _ _ _ _ _, .Union _ _ _ _, h
  | .Enum _ _ _ _ _, .Slice _, h | .Enum _ _ _ _ _, .TraitObject _, h
  | .Slice _, .Int _, h | .Slice _, .Bool, h | .Slice _, .Ptr _, h
  | .Slice _, .Tuple _ _ _, h | .Slice _, .Array _ _, h | .Slice _, .Union _ _ _ _, h
  | .Slice _, .Enum _ _ _ _ _, h | .Slice _, .Slice _, h | .Slice _, .TraitObject _, h
  | .TraitObject _, .Int _, h | .TraitObject _, .Bool, h | .TraitObject _, .Ptr _, h
  | .TraitObject _, .Tuple _ _ _, h | .TraitObject _, .Array _ _, h | .TraitObject _, .Union _ _ _ _, h
  | .TraitObject _, .Enum _ _ _ _ _, h | .TraitObject _, .Slice _, h | .TraitObject _, .TraitObject _, h => by
    rw [checkAbiCompatibility.eq_def] at h; cases h
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem checkAbiCompatibility_layout (T : Type) [Target T] :
    ∀ (ty1 ty2 : Ty), checkAbiCompatibility ty1 ty2 = .ret true →
      ty1.layout? T = ty2.layout? T ∧ ty1.layout T = ty2.layout T :=
  checkAbiCompatibility_layout_aux T

theorem place_pts_uninit_cast_layout {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (ty1 ty2 : Ty)
    (hopt : ty1.layout? T = ty2.layout? T)
    (hret : ty1.layout T = ty2.layout T) :
    place_pts_uninit T env p dq ty1 ⊢@{IProp GF} place_pts_uninit T env p dq ty2 := by
  unfold place_pts_uninit place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists bs, id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]
  · ipureintro; exact ⟨h1, h2, h3, hopt.symm.trans h4, hret.symm.trans h5, h6, h7⟩
  isplitl [Hinfo]; · iexact Hinfo
  iexact Hsl

theorem place_pts_uninit_cast_abi {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (ty1 ty2 : Ty) (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) :
    place_pts_uninit T env p dq ty1 ⊢@{IProp GF} place_pts_uninit T env p dq ty2 :=
  have hl := checkAbiCompatibility_layout T ty1 ty2 hcompat
  place_pts_uninit_cast_layout env p dq ty1 ty2 hl.1 hl.2

theorem place_pts_uninit_widen_thin {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (ty : Ty) :
    place_pts_uninit T env p dq ty ⊢@{IProp GF}
      place_pts_uninit T env { ptr := p.ptr.thin_pointer.widen none, aligned := true } dq ty := by
  unfold place_pts_uninit place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists bs, id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]
  · ipureintro
    refine ⟨rfl, h2, h3, h4, h5, h6, h7⟩
  isplitl [Hinfo]; · iexact Hinfo
  iexact Hsl

theorem place_pts_uninit_to_orig {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (ty : Ty)
    (hal : p.aligned = true) :
    place_pts_uninit T env { ptr := p.ptr.thin_pointer.widen none, aligned := true } dq ty ⊢@{IProp GF}
      place_pts_uninit T env p dq ty := by
  unfold place_pts_uninit place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%_, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists bs, id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]
  · ipureintro; exact ⟨hal, h2, h3, h4, h5, h6, h7⟩
  isplitl [Hinfo]; · iexact Hinfo
  iexact Hsl

theorem place_pts_to_orig {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (hal : p.aligned = true) :
    place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := true } dq v ty ⊢@{IProp GF}
      place_pts T env p dq v ty := by
  unfold place_pts place_pts_raw
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  iexists bs
  isplitr; · ipureintro; exact hdec
  isplitl [Hraw]
  · icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%_, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
    iexists id, kind, ba, asz, aal, off, sz, al
    isplitr [Hinfo Hsl]; · ipureintro; exact ⟨hal, h2, h3, h4, h5, h6, h7⟩
    isplitl [Hinfo]; · iexact Hinfo
    iexact Hsl
  iexact Hv

/-- Decidable check that every local in `func` has a sized layout with `Target.validSize T sz = true`. -/
def _root_.MiniRust.Function.localsValidSize (T : Type) [Target T] (func : Function) : Bool :=
  func.locals.entries.all fun (_, ty) =>
    match ty.layout? T with
    | some (.Sized sz _) => Target.validSize T sz
    | _ => false

theorem _root_.MiniRust.Function.localsValidSize_spec {T : Type} [Target T] {func : Function}
    (h : func.localsValidSize T = true) {loc : LocalName} {ty : Ty}
    (hget : func.locals.get loc = some ty) {sz : Size} {al : Align}
    (hlay : ty.layout? T = some (.Sized sz al)) :
    Target.validSize T sz = true := by
  unfold _root_.MiniRust.Function.localsValidSize at h
  rw [List.all_eq_true] at h
  unfold SpecMap.get at hget
  cases hf : func.locals.entries.find? (fun (ek, _) => compare ek loc == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget
    injection hget with hp
    have hmem := List.mem_of_find?_eq_some hf
    have h1 := h p hmem
    rcases p with ⟨pk, pty⟩
    dsimp only at hp h1
    subst hp
    rw [hlay] at h1
    exact h1

private theorem except_bind_ok_callwp {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {r : β}
    (h : (m >>= f) = .ok r) : ∃ a, m = .ok a ∧ f a = .ok r := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem forIn_wfm_loop_all {α β : Type} (step : α → β → WfM (ForInStep β))
    (hd : ∀ a b u, step a b ≠ .ok (.done u)) :
    ∀ (l0 l : List α) (b : β) (hl : ∃ bs, bs ++ l = l0) (r : β),
      List.forIn'.loop (m := WfM) l0 (fun x _ s => step x s) l b hl = .ok r →
      ∀ x ∈ l, ∃ s1 s2, step x s1 = .ok (.yield s2) := by
  intro l0 l
  induction l with
  | nil => intro _ _ _ _ x hx; cases hx
  | cons y ys ih =>
    intro b hl r hrun x hx
    unfold List.forIn'.loop at hrun
    dsimp only at hrun
    cases hy : step y b with
    | error _ => simp [hy, Bind.bind, Except.bind] at hrun
    | ok st =>
      cases st with
      | done u => exact False.elim (hd y b u hy)
      | yield b' =>
        simp only [hy, Bind.bind, Except.bind] at hrun
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨b, b', hy⟩
        · have htl : ∃ bs, bs ++ ys = l0 := by
            rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [y], by simp⟩
          exact ih b' htl r hrun x hrest

theorem Function.wf_locals_get {T : Type} [Target T] {prog : Program} {func : Function}
    (hwf : func.Wf T prog) {loc : LocalName} {ty : Ty}
    (hget : func.locals.get loc = some ty) :
    ty.Wf T prog ∧ ∃ sz al, ty.layout? T = some (.Sized sz al) ∧
      ty.layout T = .ret (.Sized sz al) := by
  have hwf_ok : func.checkWf T prog = .ok () := by
    unfold Function.Wf at hwf
    cases hc : func.checkWf T prog with
    | error _ => simp [hc, Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Function.checkWf at hwf_ok
  let step : Ty → PUnit → WfM (ForInStep PUnit) := fun ty _ => do
    ty.checkWf T prog
    let some lay := ty.layout? T | throwWf "Function: invalid local variable layout"
    ensureWfPure lay.isSized "Function: unsized local variable"
    Pure.pure (ForInStep.yield PUnit.unit)
  obtain ⟨r, hfor, _⟩ := except_bind_ok_callwp hwf_ok
  have hmem_ty : ty ∈ func.locals.values := by
    unfold SpecMap.get at hget
    cases hf : func.locals.entries.find? (fun (ek, _) => compare ek loc == .eq) with
    | none => rw [hf] at hget; cases hget
    | some p =>
      rw [hf] at hget
      injection hget with hp
      have hm := List.mem_of_find?_eq_some hf
      rw [← hp]
      exact List.mem_map.mpr ⟨p, hm, rfl⟩
  have hd : ∀ a b u, step a b ≠ .ok (.done u) := by
    intro a b u hs
    dsimp only [step] at hs
    obtain ⟨_, _, h1⟩ := except_bind_ok_callwp hs
    cases hlay : a.layout? T with
    | none => rw [hlay] at h1; cases h1
    | some lay =>
      rw [hlay] at h1
      obtain ⟨_, _, h2⟩ := except_bind_ok_callwp h1
      cases h2
  have hfor_loop : List.forIn'.loop (m := WfM) func.locals.values (fun ty _ s => step ty s)
      func.locals.values PUnit.unit ⟨[], rfl⟩ = .ok r := hfor
  obtain ⟨_, _, hstep⟩ := forIn_wfm_loop_all step hd func.locals.values func.locals.values
    PUnit.unit ⟨[], rfl⟩ r hfor_loop ty hmem_ty
  dsimp only [step] at hstep
  obtain ⟨_, hty_wf, hrest⟩ := except_bind_ok_callwp hstep
  have hty_wf' : ty.Wf T prog := by simp [Ty.Wf, hty_wf, Except.isOk, Except.toBool]
  cases hlay : ty.layout? T with
  | none => rw [hlay] at hrest; cases hrest
  | some lay =>
    rw [hlay] at hrest
    obtain ⟨_, hisz, _⟩ := except_bind_ok_callwp hrest
    have hsz_b : lay.isSized = true := by
      unfold ensureWfPure at hisz
      cases hb : lay.isSized with
      | false => simp [hb] at hisz
      | true => rfl
    cases lay with
    | Sized sz al =>
      exact ⟨hty_wf', sz, al, rfl, Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay⟩
    | Slice _ _ | TraitObject _ | Tuple _ _ => cases hsz_b

private theorem specSet_insert_cons_callwp {K : Type} [Ord K] (x e : K) (tl : List K) :
    ((SpecSet.mk (e :: tl)).insert x).elements =
      match compare x e with
      | .lt => x :: e :: tl
      | .eq => e :: tl
      | .gt => e :: ((SpecSet.mk tl).insert x).elements := by
  unfold SpecSet.insert
  dsimp only
  conv => lhs; whnf
  cases compare x e <;> rfl

private theorem specSet_mem_insert_iff {K : Type} [Ord K] [Std.LawfulEqOrd K]
    (elems : List K) (x y : K) :
    y ∈ ((SpecSet.mk elems).insert x).elements ↔ y = x ∨ y ∈ elems := by
  induction elems with
  | nil =>
    change y ∈ [x] ↔ y = x ∨ y ∈ []
    simp
  | cons e es ih =>
    rw [specSet_insert_cons_callwp]
    cases hcmp : compare x e with
    | lt => simp [List.mem_cons]
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      simp only [List.mem_cons]
      constructor
      · intro h'; exact Or.inr h'
      · intro h'; rcases h' with rfl | h'; exact Or.inl rfl; exact h'
    | gt =>
      simp only [List.mem_cons, ih]
      constructor
      · intro h'; rcases h' with rfl | (rfl | h')
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h')
      · intro h'; rcases h' with rfl | (rfl | h')
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h')

private theorem specSet_tryInsert_ok {K : Type} [Ord K] [Std.LawfulEqOrd K]
    {s next : SpecSet K} {x : K}
    (h : s.tryInsert x = .ok next) :
    x ∉ s.elements ∧ ∀ y, y ∈ next.elements ↔ y = x ∨ y ∈ s.elements := by
  unfold SpecSet.tryInsert at h
  by_cases hc : s.contains x = true
  · simp [hc] at h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    have hnotin : x ∉ s.elements := by
      intro hx
      have hcon : s.contains x = true := by
        unfold SpecSet.contains
        exact List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr (Std.ReflOrd.compare_self (a := x))⟩
      exact hc hcon
    refine ⟨hnotin, fun y => ?_⟩
    cases s with | mk elems =>
    exact specSet_mem_insert_iff elems x y

theorem Function.wf_args_nodup_and_ret {T : Type} [Target T] {prog : Program} {func : Function}
    (hwf : func.Wf T prog) :
    func.args.Nodup ∧ func.ret ∉ func.args ∧
      func.locals.containsKey func.ret = true ∧
      ∀ a ∈ func.args, func.locals.containsKey a = true := by
  have hwf_ok : func.checkWf T prog = .ok () := by
    unfold Function.Wf at hwf
    cases hc : func.checkWf T prog with
    | error _ => simp [hc, Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Function.checkWf at hwf_ok
  obtain ⟨_, _, h1⟩ := except_bind_ok_callwp hwf_ok
  obtain ⟨start_live, hfor, h2⟩ := except_bind_ok_callwp h1
  obtain ⟨_, hret_c, h3⟩ := except_bind_ok_callwp h2
  have hret_contains : func.locals.containsKey func.ret = true := by
    unfold ensureWfPure at hret_c
    cases hc : func.locals.containsKey func.ret with
    | false => simp [hc] at hret_c
    | true => rfl
  have hret_try : ∃ next, start_live.tryInsert func.ret = .ok next := by
    cases ht : start_live.tryInsert func.ret with
    | error _ => rw [ht] at h3; cases h3
    | ok next => exact ⟨next, rfl⟩
  obtain ⟨next, hnext⟩ := hret_try
  have hret_notin_sl := (specSet_tryInsert_ok hnext).1
  let step : LocalName → SpecSet LocalName → WfM (ForInStep (SpecSet LocalName)) :=
    fun arg sl => do
      ensureWfPure (func.locals.containsKey arg) "Function: argument local does not exist"
      match sl.tryInsert arg with
      | .ok next => Pure.pure (ForInStep.yield next)
      | .error () => throwWf "Function: two arguments refer to the same local"
  have hloop : ∀ (l0 l : List LocalName) (sl0 : SpecSet LocalName) (hl : ∃ bs, bs ++ l = l0)
      (sl1 : SpecSet LocalName),
      List.forIn'.loop (m := WfM) l0 (fun arg _ sl => step arg sl) l sl0 hl = .ok sl1 →
      l.Nodup ∧ (∀ a ∈ l, func.locals.containsKey a = true ∧ a ∉ sl0.elements) ∧
        (∀ x, x ∈ sl1.elements ↔ x ∈ l ∨ x ∈ sl0.elements) := by
    intro l0 l
    induction l with
    | nil =>
      intro sl0 _ sl1 hr
      unfold List.forIn'.loop at hr
      injection hr with heq; subst heq
      exact ⟨List.nodup_nil, by simp, by simp⟩
    | cons a rest ih =>
      intro sl0 hl sl1 hr
      unfold List.forIn'.loop at hr
      dsimp only [step] at hr
      cases hc : ensureWfPure (func.locals.containsKey a) "Function: argument local does not exist" with
      | error _ => simp [hc, Bind.bind, Except.bind] at hr
      | ok _ =>
        have hca : func.locals.containsKey a = true := by
          unfold ensureWfPure at hc
          cases hb : func.locals.containsKey a with
          | false => simp [hb] at hc
          | true => rfl
        cases hti : sl0.tryInsert a with
        | error _ =>
          simp only [hc, hti, Bind.bind, Except.bind] at hr
          unfold throwWf at hr; cases hr
        | ok sl' =>
          have hok := specSet_tryInsert_ok hti
          have htl : ∃ bs, bs ++ rest = l0 := by
            rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [a], by simp⟩
          have hr' : List.forIn'.loop (m := WfM) l0 (fun arg _ sl => step arg sl) rest sl' htl = .ok sl1 := by
            simpa [step, hc, hti, Bind.bind, Except.bind, Pure.pure, Except.pure] using hr
          have ⟨hnodup_rest, hall_rest, hmem_rest⟩ := ih sl' htl sl1 hr'
          refine ⟨List.nodup_cons.mpr ⟨fun ha_in => ?_, hnodup_rest⟩, ?_, ?_⟩
          · have hnot := (hall_rest a ha_in).2
            exact hnot ((hok.2 a).mpr (Or.inl rfl))
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx_rest
            · exact ⟨hca, hok.1⟩
            · have hx' := hall_rest x hx_rest
              exact ⟨hx'.1, fun hxin => hx'.2 ((hok.2 x).mpr (Or.inr hxin))⟩
          · intro x
            rw [hmem_rest x, hok.2 x, List.mem_cons]
            constructor
            · intro h'; rcases h' with h' | (rfl | h')
              · exact Or.inl (Or.inr h')
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr h'
            · intro h'; rcases h' with (rfl | h') | h'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h'
              · exact Or.inr (Or.inr h')
  have hfor' : List.forIn'.loop (m := WfM) func.args (fun arg _ sl => step arg sl)
      func.args SpecSet.empty ⟨[], rfl⟩ = .ok start_live := hfor
  have ⟨hnodup, hall, hmem_sl⟩ := hloop func.args func.args SpecSet.empty ⟨[], rfl⟩ start_live hfor'
  refine ⟨hnodup, ?_, hret_contains, fun a ha => (hall a ha).1⟩
  intro hret_in
  exact hret_notin_sl ((hmem_sl func.ret).mpr (Or.inl hret_in))

end AbiAndWfHelpers

section FrameLifecycleWP

private theorem liftM_panic_ret_callwp {M : Type} [Memory M] {α : Type} (x : α)
    (t : Specr.ITree PanicSig α) (ht : t = .ret x) :
    (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic (Functor.map Except.ok t) = _
  rw [ht]; rfl

private theorem place_pts_uninit_unpack_callwp {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (aid : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hprov : ptr.provenance = some (aid, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    alloc_info (T := T) aid .Stack ptr.addr sz al ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      ∃ bs, ⌜bs.length = sz.bytesNat⌝ ∗ alloc_slice_pts (T := T) aid ⟨0⟩ (.own 1) bs := by
  iintro ⟨#Hinfo, Huninit⟩
  ieval (unfold place_pts_uninit place_pts_raw) at Huninit
  icases Huninit with ⟨%bs, %id', %kind', %base_addr', %alloc_sz', %alloc_al', %off', %size', %align',
    ⟨%_, %hp', %hoff', %hl', %_, %_, %hlen'⟩, #Hinfo', Hslice⟩
  have hid : id' = aid := by
    have : (some (id', ()) : Option (AllocId × Unit)) = some (aid, ()) := by
      simpa [ThinPointer.widen] using hp'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  cases hid
  ihave Hw := alloc_info_agree aid .Stack kind' ptr.addr base_addr'
    sz alloc_sz' al alloc_al' $$ Hinfo
  ihave ⟨%hk, %hb, %hsz_eq, %hal_eq⟩ := Hw $$ Hinfo'
  have hsz' : size' = sz := by
    have : some (LayoutStrategy.Sized size' align') = some (LayoutStrategy.Sized sz al) := hl'.symm.trans hlay
    exact (LayoutStrategy.Sized.inj (Option.some.inj this)).1
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1
    simpa [Size.bytes, ThinPointer.widen, hb] using hoff'
  subst hoff0 hsz'
  iexists bs
  isplitr [Hslice]; · ipureintro; exact hlen'
  iexact Hslice

/-- Ownership of a single live stack local slot `(loc, ptr)` in `fr.func`, sufficient for
    deallocation in `teardownLocalsLang`. -/
def local_slot_res (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (func : Function)
    (entry : LocalName × ThinPointer (BasicProvenance Unit)) : IProp GF :=
  iprop(∃ id sz al ty,
    ⌜func.locals.get entry.1 = some ty ∧
      ty.layout? T = some (.Sized sz al) ∧
      entry.2.provenance = some (id, ())⌝ ∗
    alloc_info (T := T) id .Stack entry.2.addr sz al ∗
    alloc_alive (T := T) id .Stack sz (.own 1) ∗
    place_pts_uninit T env { ptr := entry.2.widen none, aligned := true } (.own 1) ty)

private theorem iwp_storageDead_local_callwp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (fr : StackFrame (BasicMem T)) (k : LocalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (aid : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hidx : fr.func.locals.indexAtM k = .ret ty)
    (hrem : fr.locals.remove k = (some ptr, locals'))
    (hprov : ptr.provenance = some (aid, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    alloc_info (T := T) aid .Stack ptr.addr sz al ∗
      alloc_alive (T := T) aid .Stack sz (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (fr.storageDeadLang k).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun fr' => iprop(⌜fr' = { fr with locals := locals' }⌝) }} := by
  iintro ⟨#Hinfo, Halive, Huninit⟩
  ihave ⟨%bs, %hbs_len, Hslice⟩ := place_pts_uninit_unpack_callwp env ptr aid sz al ty hprov hlay $$ [Hinfo Huninit]
  · isplitr; · iexact Hinfo
    iexact Huninit
  have hlay_ret : ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay
  iapply (iwp_stackFrame_storageDeadLang SpawnOblig TermPost tid (Ms := Ms)
    fr k ty sz al ptr locals' aid bs hidx hlay_ret hrem hprov hbs_len) $$ [Hinfo Halive Hslice]
  isplitr [Halive Hslice]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

private theorem forIn'_loop_nil {m : Type → Type} [Monad m] {α β : Type}
    (l0 : List α) (f : (a : α) → a ∈ l0 → β → m (ForInStep β)) (b : β)
    (hl : ∃ bs, bs ++ [] = l0) :
    List.forIn'.loop l0 f [] b hl = pure b := by
  rw [List.forIn'.loop.eq_def]

private theorem forIn'_loop_cons {m : Type → Type} [Monad m] {α β : Type}
    (l0 : List α) (f : (a : α) → a ∈ l0 → β → m (ForInStep β)) (a : α) (rest : List α) (b : β)
    (hl : ∃ bs, bs ++ a :: rest = l0) :
    List.forIn'.loop l0 f (a :: rest) b hl =
      (do
        let r ← f a (by rcases hl with ⟨bs, rfl⟩; simp) b
        match r with
        | .done b' => pure b'
        | .yield b' =>
          List.forIn'.loop l0 f rest b' (by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [a], by simp⟩)) := by
  rw [List.forIn'.loop.eq_def]; rfl

/-- General stack-frame teardown WP for an arbitrary `fr.locals` map. -/
theorem iwp_teardownLocalsLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T)) :
    listSep (local_slot_res T env fr.func) fr.locals.entries ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
  let step : LocalName → StackFrame (BasicMem T) → LangStepM (BasicMem T) (ForInStep (StackFrame (BasicMem T))) :=
    fun loc fr0 => do
      let fr1 ← fr0.storageDeadLang loc
      Pure.pure (ForInStep.yield fr1)
  have hloop : ∀ (keys0 keys : List LocalName)
      (entries : List (LocalName × ThinPointer (BasicProvenance Unit)))
      (fr0 : StackFrame (BasicMem T))
      (hl : ∃ bs, bs ++ keys = keys0),
      keys = entries.map Prod.fst →
      fr0.locals = ⟨entries⟩ →
      listSep (local_slot_res T env fr0.func) entries ⊢
        WPi (embedLangStep tid
          (List.forIn'.loop (m := LangStepM (BasicMem T)) keys0 (fun loc _ s => step loc s)
            keys fr0 hl).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun fr1 => iprop(⌜fr1.extra = fr0.extra⌝) }} := by
    intro keys0 keys entries
    induction entries generalizing keys with
    | nil =>
      intro fr0 hl hkeys _
      simp only [List.map_nil] at hkeys
      subst hkeys
      rw [forIn'_loop_nil, embedLangStep_pure]
      iintro _; iapply wpi_pure; ipureintro; rfl
    | cons hd tl ih =>
      rcases hd with ⟨k, ptr⟩
      intro fr0 hl hkeys hloc
      simp only [List.map_cons] at hkeys
      subst hkeys
      dsimp only [listSep, local_slot_res]
      iintro ⟨Hhd, Htl⟩
      rw [forIn'_loop_cons]
      dsimp only [step]
      iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
      iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms (fr0.storageDeadLang k))
      icases Hhd with ⟨%id, %sz, %al, %ty, %⟨hfty, hlay, hprov⟩, Hinfo, Halive, Huninit⟩
      have hidx : fr0.func.locals.indexAtM k = .ret ty := by
        dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
      have hrem : fr0.locals.remove k = (some ptr, ⟨tl⟩) := by
        rw [hloc]; exact specMap_remove_cons_head k ptr tl
      ihave Hsd := iwp_storageDead_local_callwp SpawnOblig NoErrPost tid (Ms := Ms)
        env fr0 k ptr ⟨tl⟩ id sz al ty hidx hrem hprov hlay $$ [Hinfo Halive Huninit]
      · isplitl [Hinfo]; · iexact Hinfo
        isplitl [Halive]; · iexact Halive
        iexact Huninit
      iapply wpi_wand $$ Hsd
      iintro %fr1 %hfr1
      subst hfr1
      rw [embedLangStep_pure]
      iapply wpi_pure
      have htl_mem : ∃ bs, bs ++ tl.map Prod.fst = keys0 := by
        rcases hl with ⟨bs, hleq⟩
        exact ⟨bs ++ [k], by simpa using hleq⟩
      iapply (ih (tl.map Prod.fst) { fr0 with locals := ⟨tl⟩ } htl_mem rfl rfl)
      iexact Htl
  iintro Hlocs
  unfold StackFrame.teardownLocalsLang
  dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  have hfor : (forIn (m := LangStepM (BasicMem T)) fr.locals.keys fr
      (fun loc fr0 => do let fr1 ← fr0.storageDeadLang loc; Pure.pure (ForInStep.yield fr1))) =
      List.forIn'.loop (m := LangStepM (BasicMem T)) fr.locals.keys
        (fun loc _ s => step loc s) (fr.locals.entries.map Prod.fst) fr ⟨[], rfl⟩ := rfl
  rw [hfor]
  ihave H1 := hloop fr.locals.keys (fr.locals.entries.map Prod.fst) fr.locals.entries fr ⟨[], rfl⟩ rfl rfl $$ Hlocs
  iapply wpi_wand $$ H1
  iintro %fr1 %_
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_endCall (T := T) (H := langH T SpawnOblig TermPost) Ms Ms fr1.extra)
  imodintro; itrivial

/-- Ownership of the freshly allocated return local slot in `frame`. -/
def frame_ret_pts (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty) : IProp GF :=
  iprop(∃ id sz al,
    ⌜frame.locals.get frame.func.ret = some ret_ptr ∧
      ret_ptr.provenance = some (id, ()) ∧
      0 < ret_ptr.addr ∧ al.isAligned ret_ptr.addr = true ∧
      ret_ty.layout? T = some (.Sized sz al) ∧
      SpecInt.inBounds (ret_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
    alloc_info (T := T) id .Stack ret_ptr.addr sz al ∗
    alloc_alive (T := T) id .Stack sz (.own 1) ∗
    place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty)

/-- Ownership of a single freshly allocated and initialized argument slot in `frame`. -/
def frame_arg_pts (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (entry : LocalName × ThinPointer (BasicProvenance Unit) × (Value (BasicProvenance Unit) × Ty)) : IProp GF :=
  iprop(∃ id sz al callee_ty,
    ⌜frame.locals.get entry.1 = some entry.2.1 ∧
      frame.func.locals.get entry.1 = some callee_ty ∧
      checkAbiCompatibility entry.2.2.2 callee_ty = .ret true ∧
      entry.2.1.provenance = some (id, ()) ∧
      0 < entry.2.1.addr ∧ al.isAligned entry.2.1.addr = true ∧
      callee_ty.layout? T = some (.Sized sz al) ∧
      SpecInt.inBounds (entry.2.1.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
    alloc_info (T := T) id .Stack entry.2.1.addr sz al ∗
    alloc_alive (T := T) id .Stack sz (.own 1) ∗
    place_pts T env { ptr := entry.2.1.widen none, aligned := true } (.own 1) entry.2.2.1 entry.2.2.2)

/-- Separating conjunction of `frame_arg_pts` over all arguments passed to `frame`. -/
def frame_args_pts (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) : IProp GF :=
  listSep (frame_arg_pts T env frame) (arg_locs.zip (arg_ptrs.zip args))

theorem frame_ret_pts_to_local_slot_res {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty)
    (hret : frame.func.locals.get frame.func.ret = some ret_ty) :
    frame_ret_pts T env frame ret_ptr ret_ty ⊢@{IProp GF}
      local_slot_res T env frame.func (frame.func.ret, ret_ptr) := by
  unfold frame_ret_pts local_slot_res
  iintro ⟨%id, %sz, %al, %⟨_, hprov, _, _, hlay, _⟩, Hinfo, Halive, Huninit⟩
  iexists id, sz, al, ret_ty
  isplitr [Hinfo Halive Huninit]
  · ipureintro; exact ⟨hret, hlay, hprov⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Huninit

theorem frame_arg_pts_to_local_slot_res {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (entry : LocalName × ThinPointer (BasicProvenance Unit) × (Value (BasicProvenance Unit) × Ty)) :
    frame_arg_pts T env frame entry ⊢@{IProp GF}
      local_slot_res T env frame.func (entry.1, entry.2.1) := by
  unfold frame_arg_pts local_slot_res
  iintro ⟨%id, %sz, %al, %callee_ty, %⟨_, hfty, hcompat, hprov, _, _, hlay, _⟩, Hinfo, Halive, Hpts⟩
  iexists id, sz, al, callee_ty
  isplitr [Hinfo Halive Hpts]
  · ipureintro; exact ⟨hfty, hlay, hprov⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (place_pts_uninit_cast_abi env _ (.own 1) entry.2.2.2 callee_ty hcompat)
  iapply (place_pts_to_uninit_callwp env _ (.own 1) entry.2.2.1 entry.2.2.2)
  iexact Hpts

theorem frame_ret_and_args_to_locals_res {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty)
    (arg_locs : SpecList LocalName)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hret : frame.func.locals.get frame.func.ret = some ret_ty)
    (hlen1 : arg_locs.length = arg_ptrs.length)
    (hlen2 : arg_ptrs.length = args.length)
    (hperm : List.Perm frame.locals.entries ((frame.func.ret, ret_ptr) :: arg_locs.zip arg_ptrs)) :
    frame_ret_pts T env frame ret_ptr ret_ty ∗
      frame_args_pts T env frame arg_locs arg_ptrs args ⊢@{IProp GF}
      listSep (local_slot_res T env frame.func) frame.locals.entries := by
  have hargs_sub : ∀ (arg_locs : SpecList LocalName)
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      arg_locs.length = arg_ptrs.length →
      arg_ptrs.length = args.length →
      frame_args_pts T env frame arg_locs arg_ptrs args ⊢@{IProp GF}
        listSep (local_slot_res T env frame.func) (arg_locs.zip arg_ptrs) := by
    intro arg_locs
    induction arg_locs with
    | nil =>
      intro arg_ptrs args h1 h2
      cases arg_ptrs with
      | nil =>
        cases args with
        | nil => dsimp only [frame_args_pts, List.zip_nil_left, listSep]; exact .rfl
        | cons _ _ => cases h2
      | cons _ _ => cases h1
    | cons loc locs ih =>
      intro arg_ptrs args h1 h2
      cases arg_ptrs with
      | nil => cases h1
      | cons ptr ptrs =>
        cases args with
        | nil => cases h2
        | cons arg args' =>
          dsimp only [frame_args_pts, List.zip_cons_cons, listSep]
          exact sep_mono (frame_arg_pts_to_local_slot_res env frame (loc, ptr, arg))
            (ih ptrs args' (Nat.succ.inj h1) (Nat.succ.inj h2))
  iintro ⟨Hret, Hargs⟩
  iapply (listSep_perm (local_slot_res T env frame.func) hperm).2
  dsimp only [listSep]
  isplitl [Hret]
  · iapply (frame_ret_pts_to_local_slot_res env frame ret_ptr ret_ty hret); iexact Hret
  · iapply (hargs_sub arg_locs arg_ptrs args hlen1 hlen2); iexact Hargs

private theorem iwp_createFrame_allocArgs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (args0 : List LocalName) :
    ∀ (args : List LocalName) (frame : StackFrame (BasicMem T))
      (hl : ∃ bs, bs ++ args = args0),
      args.Nodup →
      (∀ a ∈ args, ∀ p ∈ frame.locals.entries, p.1 ≠ a) →
      (∀ a ∈ args, ∃ ty sz al,
        frame.func.locals.get a = some ty ∧
        ty.layout? T = some (.Sized sz al) ∧
        ty.layout T = .ret (.Sized sz al) ∧
        Target.validSize T sz = true) →
      List.Pairwise (fun p q => compare p.1 q.1 = .lt) frame.locals.entries →
      (emp : IProp GF) ⊢
        WPi (embedLangStep tid
          (List.forIn'.loop (m := LangStepM (BasicMem T)) args0
            (fun arg_local _ fr => do
              let fr' ← fr.storageLiveLang arg_local
              Pure.pure (ForInStep.yield fr'))
            args frame hl).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun frame' => iprop(∃ arg_ptrs : List (ThinPointer (BasicProvenance Unit)),
            ⌜arg_ptrs.length = args.length ∧
              frame'.func = frame.func ∧
              frame'.stack_pop_action = frame.stack_pop_action ∧
              frame'.next_block = frame.next_block ∧
              frame'.next_stmt = frame.next_stmt ∧
              frame'.extra = frame.extra ∧
              List.Perm frame'.locals.entries (args.zip arg_ptrs ++ frame.locals.entries) ∧
              (∀ p ∈ frame.locals.entries, frame'.locals.get p.1 = frame.locals.get p.1) ∧
              (∀ a ptr, (a, ptr) ∈ args.zip arg_ptrs → frame'.locals.get a = some ptr) ∧
              List.Pairwise (fun p q => compare p.1 q.1 = .lt) frame'.locals.entries⌝ ∗
            listSep (fun (a, ptr) =>
              iprop(∃ id sz al ty,
                ⌜frame.func.locals.get a = some ty ∧
                  ty.layout? T = some (.Sized sz al) ∧
                  ptr.provenance = some (id, ()) ∧
                  0 < ptr.addr ∧ al.isAligned ptr.addr = true ∧
                  SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
                alloc_info (T := T) id .Stack ptr.addr sz al ∗
                alloc_alive (T := T) id .Stack sz (.own 1) ∗
                place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty))
              (args.zip arg_ptrs)) }} := by
  intro args
  induction args with
  | nil =>
    intro frame hl _ _ _ hpw
    rw [forIn'_loop_nil, embedLangStep_pure]
    iintro _; iapply wpi_pure
    iexists []
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, .refl _, fun _ _ => rfl, by simp, hpw⟩
    · dsimp only [List.zip_nil_left, listSep]; itrivial
  | cons a rest ih =>
    intro frame hl hnodup hdisj hmem hpw
    have ⟨hnotin_rest, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    obtain ⟨ty, sz, al, hfty, hlay_opt, hlay_ret, hsz⟩ := hmem a (by simp)
    have hidx : frame.func.locals.indexAtM a = .ret ty := by
      dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
    have hrem : frame.locals.remove a = (none, frame.locals) :=
      specMap_remove_not_mem frame.locals a (hdisj a (by simp))
    iintro Hemp
    rw [forIn'_loop_cons]
    dsimp only
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms (frame.storageLiveLang a))
    ihave Hsl := iwp_stackFrame_storageLiveLang SpawnOblig NoErrPost tid (Ms := Ms)
      frame a ty sz al frame.locals hidx hlay_ret hrem hsz $$ Hemp
    iapply wpi_wand $$ Hsl
    iintro %frame1 ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hf1⟩, #Hinfo, Halive, Hslice⟩
    subst hf1
    let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
    let frame1' : StackFrame (BasicMem T) := { frame with locals := frame.locals.insertOnly a ptr }
    have htl : ∃ bs, bs ++ rest = args0 := by
      rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [a], by simp⟩
    have hdisj_rest : ∀ b ∈ rest, ∀ p ∈ frame1'.locals.entries, p.1 ≠ b := by
      intro b hb p hp
      rw [specMap_insertOnly_mem_iff frame.locals a ptr (hdisj a (by simp)) p] at hp
      rcases hp with rfl | hp
      · intro heq; simp at heq; exact hnotin_rest (heq ▸ hb)
      · exact hdisj b (by simp [hb]) p hp
    have hmem_rest : ∀ b ∈ rest, ∃ ty sz al,
        frame1'.func.locals.get b = some ty ∧
        ty.layout? T = some (.Sized sz al) ∧
        ty.layout T = .ret (.Sized sz al) ∧
        Target.validSize T sz = true :=
      fun b hb => hmem b (by simp [hb])
    have hpw1 : List.Pairwise (fun p q => compare p.1 q.1 = .lt) frame1'.locals.entries :=
      specMap_insertOnly_pairwise_lt frame.locals a ptr hpw
    rw [embedLangStep_pure]
    iapply wpi_pure
    ihave Hrest := ih frame1' htl hnodup_rest hdisj_rest hmem_rest hpw1 $$ []
    · itrivial
    iapply wpi_wand $$ Hrest
    iintro %frame' ⟨%rest_ptrs, %⟨hlen_r, hf_r, hspa_r, hnb_r, hns_r, hex_r, hperm_r, hget_old, hget_new, hpw_r⟩, Hrest_sep⟩
    iexists (ptr :: rest_ptrs)
    have hperm_step : List.Perm frame1'.locals.entries ((a, ptr) :: frame.locals.entries) :=
      specMap_insertOnly_entries_perm frame.locals a ptr (hdisj a (by simp))
    have hperm_all : List.Perm frame'.locals.entries ((a, ptr) :: rest.zip rest_ptrs ++ frame.locals.entries) := by
      refine hperm_r.trans ?_
      refine (List.Perm.append_left (rest.zip rest_ptrs) hperm_step).trans ?_
      exact List.perm_middle
    have hget_prev : ∀ p ∈ frame.locals.entries, frame'.locals.get p.1 = frame.locals.get p.1 := by
      intro p hp
      have hp1 : p ∈ frame1'.locals.entries :=
        (specMap_insertOnly_mem_iff frame.locals a ptr (hdisj a (by simp)) p).mpr (Or.inr hp)
      rw [hget_old p hp1]
      have hne : a ≠ p.1 := fun heq => hdisj a (by simp) p hp heq.symm
      exact specMap_get_insertOnly_ne_callwp frame.locals hne ptr
    have hget_curr : ∀ b ptrb, (b, ptrb) ∈ (a :: rest).zip (ptr :: rest_ptrs) →
        frame'.locals.get b = some ptrb := by
      intro b ptrb hmem_b
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem_b
      rcases hmem_b with ⟨rfl, rfl⟩ | hmem_rest
      · have hp1 : (b, ptr) ∈ frame1'.locals.entries :=
          (specMap_insertOnly_mem_iff frame.locals b ptr (hdisj b (by simp)) (b, ptr)).mpr (Or.inl rfl)
        rw [hget_old (b, ptr) hp1]
        exact specMap_get_insertOnly_self_callwp frame.locals b ptr
      · exact hget_new b ptrb hmem_rest
    isplitr [Hrest_sep Halive Hslice]
    · ipureintro
      exact ⟨by simp [hlen_r], hf_r, hspa_r, hnb_r, hns_r, hex_r, hperm_all, hget_prev, hget_curr, hpw_r⟩
    simp only [List.zip_cons_cons, listSep]
    isplitl [Halive Hslice]
    · iexists id, sz, al, ty
      isplitr [Halive Hslice]
      · ipureintro; exact ⟨hfty, hlay_opt, rfl, hgt, hal, hinb⟩
      isplitr [Halive Hslice]; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      unfold place_pts_uninit place_pts_raw
      iexists (List.replicate sz.bytesNat .Uninit), id, .Stack, addr, sz, al, ⟨0⟩, sz, al
      isplitr [Hslice]
      · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, ptr], hlay_opt, hlay_ret, hal, List.length_replicate⟩
      isplitr [Hslice]; · iexact Hinfo
      iexact Hslice
    · iexact Hrest_sep

private theorem iwp_createFrame_initArgs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T))
    (pairs0 : List (LocalName × (Value (BasicProvenance Unit) × Ty))) :
    ∀ (pairs : List (LocalName × (Value (BasicProvenance Unit) × Ty)))
      (triples : List (LocalName × ThinPointer (BasicProvenance Unit) × (Value (BasicProvenance Unit) × Ty)))
      (hl : ∃ bs, bs ++ pairs = pairs0),
      pairs = triples.map (fun t => (t.1, t.2.2)) →
      (∀ t ∈ triples, ∃ ty sz al,
        frame.locals.get t.1 = some t.2.1 ∧
        frame.func.locals.get t.1 = some ty ∧
        checkAbiCompatibility t.2.2.2 ty = .ret true ∧
        t.2.2.2.Wf T env.prog ∧
        ty.layout? T = some (.Sized sz al)) →
      (listSep (fun t =>
          iprop(∃ id sz al ty,
            ⌜frame.func.locals.get t.1 = some ty ∧
              ty.layout? T = some (.Sized sz al) ∧
              t.2.1.provenance = some (id, ()) ∧
              0 < t.2.1.addr ∧ al.isAligned t.2.1.addr = true ∧
              SpecInt.inBounds (t.2.1.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            alloc_info (T := T) id .Stack t.2.1.addr sz al ∗
            alloc_alive (T := T) id .Stack sz (.own 1) ∗
            place_pts_uninit T env { ptr := t.2.1.widen none, aligned := true } (.own 1) ty)) triples ∗
        listSep (fun t => val_valid T env t.2.2.1 t.2.2.2) triples) ⊢
        WPi (embedLangStep tid
          (List.forIn'.loop (m := LangStepM (BasicMem T)) pairs0
            (fun (callee_local, (caller_val, caller_ty)) _ () => do
              let callee_arg_ty ← liftM (frame.func.locals.indexAtM callee_local)
              let argCompat ← liftM (checkAbiCompatibility caller_ty callee_arg_ty)
              if !argCompat then do
                throwUb "call ABI violation: argument types are not compatible"
                let caller_lay ← liftM (caller_ty.layout T)
                let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
                let local_ptr ← liftM (frame.locals.indexAtM callee_local)
                env.typedStoreUnwrapLang local_ptr caller_val caller_ty align .None
                Pure.pure (ForInStep.yield ())
              else do
                let caller_lay ← liftM (caller_ty.layout T)
                let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
                let local_ptr ← liftM (frame.locals.indexAtM callee_local)
                env.typedStoreUnwrapLang local_ptr caller_val caller_ty align .None
                Pure.pure (ForInStep.yield ()))
            pairs () hl).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun () => listSep (frame_arg_pts T env frame) triples }} := by
  intro pairs triples
  induction triples generalizing pairs with
  | nil =>
    intro hl hpairs _
    simp only [List.map_nil] at hpairs
    subst hpairs
    rw [forIn'_loop_nil, embedLangStep_pure]
    dsimp only [listSep]
    iintro _; iapply wpi_pure; itrivial
  | cons hd tl ih =>
    rcases hd with ⟨loc, ptr, cval, cty⟩
    intro hl hpairs hall
    simp only [List.map_cons] at hpairs
    subst hpairs
    obtain ⟨callee_ty, sz0, al0, hget_loc, hget_fty, hcompat, hcty_wf, hlay_0⟩ := hall (loc, ptr, (cval, cty)) (by simp)
    dsimp only [listSep]
    iintro ⟨⟨Hslot, Hslots⟩, ⟨Hv, Hvs⟩⟩
    icases Hslot with ⟨%id, %sz, %al, %ty', %⟨hfty', hlay', hprov, hpos, hal, hinb⟩, Hinfo, Halive, Huninit⟩
    have heq_ty : ty' = callee_ty := Option.some.inj (hfty'.symm.trans hget_fty)
    subst ty'
    have heq_sa : sz = sz0 ∧ al = al0 := by
      have : some (LayoutStrategy.Sized sz al) = some (LayoutStrategy.Sized sz0 al0) := hlay'.symm.trans hlay_0
      exact LayoutStrategy.Sized.inj (Option.some.inj this)
    rcases heq_sa with ⟨rfl, rfl⟩
    have hc_lay := checkAbiCompatibility_layout T cty callee_ty hcompat
    have hcty_lay_ret : cty.layout T = .ret (.Sized sz al) :=
      hc_lay.2.trans (Ty.layout_eq_ret_of_layout? T callee_ty (.Sized sz al) hlay')
    have hidx_fty : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure callee_ty :=
      liftM_panic_ret_callwp callee_ty _ (by dsimp [SpecMap.indexAtM]; rw [hget_fty]; rfl)
    have hab : (liftM (checkAbiCompatibility cty callee_ty) : LangStepM (BasicMem T) Bool) =
        (pure true : LangStepM (BasicMem T) Bool) :=
      liftM_panic_ret_callwp true _ hcompat
    have hlay_m : (liftM (cty.layout T) : LangStepM (BasicMem T) LayoutStrategy) = pure (.Sized sz al) :=
      liftM_panic_ret_callwp (LayoutStrategy.Sized sz al) _ hcty_lay_ret
    have hal_m : (liftM (LayoutStrategy.expectAlign (.Sized sz al) "WF ensures function arguments are sized") :
        LangStepM (BasicMem T) Align) = pure al := rfl
    have hloc_idx : (liftM (frame.locals.indexAtM loc) : LangStepM (BasicMem T) (ThinPointer (BasicProvenance Unit))) =
        pure ptr :=
      liftM_panic_ret_callwp ptr _ (by dsimp [SpecMap.indexAtM]; rw [hget_loc]; rfl)
    rw [forIn'_loop_cons]
    dsimp only
    simp only [hidx_fty, pure_bind, hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hlay_m, hal_m, hloc_idx]
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid ⊤ ⊤ ⊤)
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid ⊤ ⊤ ⊤
      (env.typedStoreUnwrapLang ptr cval cty al .None))
    ihave Huninit_c := place_pts_uninit_cast_layout env _ (.own 1) callee_ty cty hc_lay.1.symm hc_lay.2.symm $$ Huninit
    ihave Hst := iwp_typedStoreUnwrapLang_uninit hwide SpawnOblig NoErrPost tid
      env ptr al cval cty hal hcty_wf $$ [Hv Huninit_c]
    · isplitl [Hv]; · iexact Hv
      iexact Huninit_c
    iapply wpi_wand $$ Hst
    iintro %u Hpts; cases u
    rw [embedLangStep_pure]
    iapply wpi_pure
    have htl_mem : ∃ bs, bs ++ tl.map (fun t => (t.1, t.2.2)) = pairs0 := by
      rcases hl with ⟨bs, hleq⟩
      exact ⟨bs ++ [(loc, (cval, cty))], by simpa using hleq⟩
    have hall_tl : ∀ t ∈ tl, ∃ ty sz al,
        frame.locals.get t.1 = some t.2.1 ∧
        frame.func.locals.get t.1 = some ty ∧
        checkAbiCompatibility t.2.2.2 ty = .ret true ∧
        t.2.2.2.Wf T env.prog ∧
        ty.layout? T = some (.Sized sz al) :=
      fun t ht => hall t (by simp [ht])
    ihave Hrest := ih (tl.map fun t => (t.1, t.2.2)) htl_mem rfl hall_tl $$ [Hslots Hvs]
    · isplitl [Hslots]; · iexact Hslots
      iexact Hvs
    iapply wpi_wand $$ Hrest
    iintro %u Htl_args; cases u
    isplitr [Htl_args]
    · unfold frame_arg_pts
      iexists id, sz, al, callee_ty
      isplitr [Hinfo Halive Hpts]
      · ipureintro; exact ⟨hget_loc, hget_fty, hcompat, hprov, hpos, hal, hlay', hinb⟩
      isplitl [Hinfo]; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      iexact Hpts
    · iexact Htl_args

private theorem list_zip_map_triples {α β γ : Type} :
    ∀ (xs : List α) (ys : List β) (zs : List γ),
      xs.length = ys.length → ys.length = zs.length →
      (xs.zip (ys.zip zs)).map (fun t => (t.1, t.2.2)) = xs.zip zs ∧
      (xs.zip (ys.zip zs)).map (fun t => (t.1, t.2.1)) = xs.zip ys
  | [], [], [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    have ih := list_zip_map_triples xs ys zs (Nat.succ.inj h1) (Nat.succ.inj h2)
    simp [ih.1, ih.2]

private theorem listSep_zip_triples_val_valid {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) :
    ∀ (xs : List LocalName) (ys : List (ThinPointer (BasicProvenance Unit)))
      (zs : List (Value (BasicProvenance Unit) × Ty)),
      xs.length = ys.length → ys.length = zs.length →
      listSep (fun (v, ty) => val_valid T env v ty) zs ⊢@{IProp GF}
        listSep (fun t => val_valid T env t.2.2.1 t.2.2.2) (xs.zip (ys.zip zs))
  | [], [], [], _, _ => .rfl
  | x :: xs, y :: ys, (v, ty) :: zs, h1, h2 => by
    simp only [List.zip_cons_cons, listSep]
    exact sep_mono .rfl (listSep_zip_triples_val_valid env xs ys zs (Nat.succ.inj h1) (Nat.succ.inj h2))

private theorem listSep_zip_perm_map {GF : BundledGFunctors} {α β γ : Type}
    (P : α × β → IProp GF) (Q : α × β × γ → IProp GF)
    (hPQ : ∀ a b c, P (a, b) ⊢ Q (a, b, c)) :
    ∀ (xs : List α) (ys : List β) (zs : List γ),
      xs.length = ys.length → ys.length = zs.length →
      listSep P (xs.zip ys) ⊢ listSep Q (xs.zip (ys.zip zs))
  | [], [], [], _, _ => .rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [List.zip_cons_cons, listSep]
    exact sep_mono (hPQ x y z) (listSep_zip_perm_map P Q hPQ xs ys zs (Nat.succ.inj h1) (Nat.succ.inj h2))

/-- General `createFrameLang` WP for arbitrary `func : Function` (`func.locals`, `func.args`). -/
theorem iwp_createFrameLang {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (func : Function)
    (spa : StackPopAction (BasicProvenance Unit))
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value (BasicProvenance Unit) × Ty))
    (callee_ret_ty : Ty)
    (hwf_fn : func.Wf T env.prog)
    (hvalid_sz : func.localsValidSize T = true)
    (hconv : caller_conv = func.calling_convention)
    (hret_ty : func.locals.get func.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility caller_ret_ty callee_ret_ty = .ret true)
    (hlen : func.args.length = caller_args.length)
    (hargs_compat : ∀ (loc : LocalName) (cval : Value (BasicProvenance Unit)) (cty : Ty),
      (loc, (cval, cty)) ∈ func.args.zip caller_args →
      ∃ aty, func.locals.get loc = some aty ∧
        checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) :
    listSep (fun (v, ty) => val_valid T env v ty) caller_args ⊢
      WPi (embedLangStep tid
        (env.createFrameLang func spa caller_conv caller_ret_ty caller_args).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun frame => iprop(∃ ret_ptr arg_ptrs,
          ⌜arg_ptrs.length = caller_args.length ∧
            frame.func = func ∧
            frame.stack_pop_action = spa ∧
            frame.next_block = func.start ∧
            frame.next_stmt = 0 ∧
            frame.extra = () ∧
            List.Perm frame.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
            List.Pairwise (fun p q => compare p.1 q.1 = .lt) frame.locals.entries⌝ ∗
          frame_ret_pts T env frame ret_ptr callee_ret_ty ∗
          frame_args_pts T env frame func.args arg_ptrs caller_args) }} := by
  have ⟨hnodup, hret_notin, _, hargs_cont⟩ := Function.wf_args_nodup_and_ret hwf_fn
  have ⟨_, ret_sz, ret_al, hret_lay_opt, hret_lay_ret⟩ := Function.wf_locals_get hwf_fn hret_ty
  have hret_vsz : Target.validSize T ret_sz = true :=
    func.localsValidSize_spec hvalid_sz hret_ty hret_lay_opt
  let frame0 : StackFrame (BasicMem T) := {
    func := func
    locals := SpecMap.empty
    stack_pop_action := spa
    next_block := func.start
    next_stmt := 0
    extra := ()
  }
  have hret_idx : frame0.func.locals.indexAtM func.ret = .ret callee_ret_ty := by
    dsimp [SpecMap.indexAtM]; rw [hret_ty]; rfl
  have hret_rem : frame0.locals.remove func.ret = (none, SpecMap.empty) := rfl
  iintro Hvals
  unfold GlobalEnv.createFrameLang
  dsimp only [instMemoryBasicMemOfTarget]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (frame0.storageLiveLang func.ret))
  ihave Hsl0 := iwp_stackFrame_storageLiveLang SpawnOblig NoErrPost tid (Ms := ⊤)
    frame0 func.ret callee_ret_ty ret_sz ret_al SpecMap.empty hret_idx hret_lay_ret hret_rem hret_vsz $$ []
  · itrivial
  iapply wpi_wand $$ Hsl0
  iintro %frame1 ⟨%retId, %retAddr, ⟨%hr_pos, %hr_al, %hr_inb, %hf1⟩, #HretInfo, HretAlive, HretSlice⟩
  subst hf1
  let retPtr : ThinPointer (BasicProvenance Unit) := { addr := retAddr, provenance := some (retId, ()) }
  let frame1' : StackFrame (BasicMem T) := { frame0 with locals := SpecMap.empty.insertOnly func.ret retPtr }
  have hdisj1 : ∀ a ∈ func.args, ∀ p ∈ frame1'.locals.entries, p.1 ≠ a := by
    intro a ha p hp
    change p ∈ [(func.ret, retPtr)] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    intro heq; simp at heq; exact hret_notin (heq ▸ ha)
  have hmem1 : ∀ a ∈ func.args, ∃ ty sz al,
      frame1'.func.locals.get a = some ty ∧
      ty.layout? T = some (.Sized sz al) ∧
      ty.layout T = .ret (.Sized sz al) ∧
      Target.validSize T sz = true := by
    intro a ha
    have hc := hargs_cont a ha
    unfold SpecMap.containsKey at hc
    cases hg : func.locals.get a with
    | none => simp [hg] at hc
    | some ty =>
      have ⟨_, sz, al, hl_opt, hl_ret⟩ := Function.wf_locals_get hwf_fn hg
      exact ⟨ty, sz, al, rfl, hl_opt, hl_ret, func.localsValidSize_spec hvalid_sz hg hl_opt⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  have hfor1 : (forIn (m := LangStepM (BasicMem T)) func.args frame1'
      (fun arg_local fr => do
        let fr' ← fr.storageLiveLang arg_local
        Pure.pure (ForInStep.yield fr'))) =
      List.forIn'.loop (m := LangStepM (BasicMem T)) func.args
        (fun arg_local _ fr => do
          let fr' ← fr.storageLiveLang arg_local
          Pure.pure (ForInStep.yield fr'))
        func.args frame1' ⟨[], rfl⟩ := rfl
  rw [hfor1]
  have hpw1 : List.Pairwise (fun p q => compare p.1 q.1 = .lt) frame1'.locals.entries :=
    specMap_insertOnly_pairwise_lt SpecMap.empty func.ret retPtr List.Pairwise.nil
  ihave Hloop1 := iwp_createFrame_allocArgs SpawnOblig tid (Ms := ⊤) env func.args func.args frame1'
    ⟨[], rfl⟩ hnodup hdisj1 hmem1 hpw1 $$ []
  · itrivial
  iapply wpi_wand $$ Hloop1
  iintro %frame2 ⟨%arg_ptrs, %⟨hlen_ap, hf_2, hspa_2, hnb_2, hns_2, hex_2, hperm_2, hget_ret, hget_args, hpw_2⟩, Hslots⟩
  have hconv_bne : (caller_conv != func.calling_convention) = false := by
    rw [hconv]; cases func.calling_convention <;> rfl
  have hret_idx2 : (liftM (func.locals.indexAtM func.ret) : LangStepM (BasicMem T) Ty) = pure callee_ret_ty :=
    liftM_panic_ret_callwp callee_ret_ty _ (by dsimp [SpecMap.indexAtM]; rw [hret_ty]; rfl)
  have hret_ab : (liftM (checkAbiCompatibility caller_ret_ty callee_ret_ty) : LangStepM (BasicMem T) Bool) =
      (pure true : LangStepM (BasicMem T) Bool) :=
    liftM_panic_ret_callwp true _ hret_compat
  have hlen_args : (SpecList.len func.args != SpecList.len caller_args) = false := by
    simp [SpecList.len, hlen]
  simp only [hconv_bne, Bool.false_eq_true, ↓reduceIte, hret_idx2, pure_bind, hret_ab, Bool.not_true,
    hlen_args]
  have hlen_ap_ca : arg_ptrs.length = caller_args.length := hlen_ap.trans hlen
  have hmaps := list_zip_map_triples func.args arg_ptrs caller_args hlen_ap.symm hlen_ap_ca
  let triples := func.args.zip (arg_ptrs.zip caller_args)
  have Hvals_t : listSep (fun (v, ty) => val_valid T env v ty) caller_args ⊢@{IProp GF}
      listSep (fun t => val_valid T env t.2.2.1 t.2.2.2) triples :=
    listSep_zip_triples_val_valid env func.args arg_ptrs caller_args hlen_ap.symm hlen_ap_ca
  have Hslots_t : listSep (fun (a, ptr) =>
      iprop(∃ id sz al ty,
        ⌜frame1'.func.locals.get a = some ty ∧ ty.layout? T = some (.Sized sz al) ∧
          ptr.provenance = some (id, ()) ∧ 0 < ptr.addr ∧ al.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        alloc_info (T := T) id .Stack ptr.addr sz al ∗
        alloc_alive (T := T) id .Stack sz (.own 1) ∗
        place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty)) (func.args.zip arg_ptrs) ⊢@{IProp GF}
      listSep (fun t =>
        iprop(∃ id sz al ty,
          ⌜frame2.func.locals.get t.1 = some ty ∧ ty.layout? T = some (.Sized sz al) ∧
            t.2.1.provenance = some (id, ()) ∧ 0 < t.2.1.addr ∧ al.isAligned t.2.1.addr = true ∧
            SpecInt.inBounds (t.2.1.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          alloc_info (T := T) id .Stack t.2.1.addr sz al ∗
          alloc_alive (T := T) id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := t.2.1.widen none, aligned := true } (.own 1) ty)) triples :=
    listSep_zip_perm_map _ _ (fun a ptr c => by
      rw [hf_2]) func.args arg_ptrs caller_args hlen_ap.symm hlen_ap_ca
  have hall_triples : ∀ t ∈ triples, ∃ ty sz al,
      frame2.locals.get t.1 = some t.2.1 ∧
      frame2.func.locals.get t.1 = some ty ∧
      checkAbiCompatibility t.2.2.2 ty = .ret true ∧
      t.2.2.2.Wf T env.prog ∧
      ty.layout? T = some (.Sized sz al) := by
    intro t ht
    have hmem_ap : (t.1, t.2.1) ∈ func.args.zip arg_ptrs := by
      rw [← hmaps.2]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    have hmem_ac : (t.1, t.2.2) ∈ func.args.zip caller_args := by
      rw [← hmaps.1]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨aty, haty, hcompat_a, hcty_wf⟩ := hargs_compat t.1 t.2.2.1 t.2.2.2 hmem_ac
    have ⟨_, sz, al, hl_opt, _⟩ := Function.wf_locals_get hwf_fn haty
    exact ⟨aty, sz, al, hget_args t.1 t.2.1 hmem_ap, by rw [hf_2]; exact haty, hcompat_a, hcty_wf, hl_opt⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  have hfn2 : frame2.func.locals = func.locals := by rw [hf_2]
  conv => arg 2; rw [← hfn2]
  conv =>
    arg 2
    change (WPi (embedLangStep tid
      (List.forIn'.loop (m := LangStepM (BasicMem T)) (func.args.zip caller_args)
        (fun (callee_local, (caller_val, caller_ty)) _ () => do
          let callee_arg_ty ← liftM (frame2.func.locals.indexAtM callee_local)
          let argCompat ← liftM (checkAbiCompatibility caller_ty callee_arg_ty)
          if !argCompat then do
            throwUb "call ABI violation: argument types are not compatible"
            let caller_lay ← liftM (caller_ty.layout T)
            let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
            let local_ptr ← liftM (frame2.locals.indexAtM callee_local)
            env.typedStoreUnwrapLang local_ptr caller_val caller_ty align .None
            Pure.pure (ForInStep.yield ())
          else do
            let caller_lay ← liftM (caller_ty.layout T)
            let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
            let local_ptr ← liftM (frame2.locals.indexAtM callee_local)
            env.typedStoreUnwrapLang local_ptr caller_val caller_ty align .None
            Pure.pure (ForInStep.yield ()))
        (func.args.zip caller_args) () ⟨[], rfl⟩).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ _ }})
  ihave Hslots' := Hslots_t $$ Hslots
  ihave Hvals' := Hvals_t $$ Hvals
  ihave Hloop2 := iwp_createFrame_initArgs hwide SpawnOblig tid
    env frame2 (func.args.zip caller_args) (func.args.zip caller_args) triples
    ⟨[], rfl⟩ hmaps.1.symm hall_triples $$ [Hslots' Hvals']
  · isplitl [Hslots']; · iexact Hslots'
    iexact Hvals'
  iapply wpi_wand $$ Hloop2
  iintro %u Hargs_pts; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  have hret_mem1 : (func.ret, retPtr) ∈ frame1'.locals.entries := by
    change (func.ret, retPtr) ∈ [(func.ret, retPtr)]
    simp
  have hret_get2 : frame2.locals.get func.ret = some retPtr := by
    rw [hget_ret (func.ret, retPtr) hret_mem1]
    exact specMap_get_insertOnly_self_callwp SpecMap.empty func.ret retPtr
  have hperm_final : List.Perm frame2.locals.entries ((func.ret, retPtr) :: func.args.zip arg_ptrs) := by
    refine hperm_2.trans ?_
    change List.Perm (func.args.zip arg_ptrs ++ [(func.ret, retPtr)]) ((func.ret, retPtr) :: func.args.zip arg_ptrs)
    exact List.perm_append_singleton (func.ret, retPtr) (func.args.zip arg_ptrs)
  iexists retPtr, arg_ptrs
  isplitr [Hargs_pts HretAlive HretSlice]
  · ipureintro; exact ⟨hlen_ap_ca, hf_2, hspa_2, hnb_2, hns_2, hex_2, hperm_final, hpw_2⟩
  isplitl [HretAlive HretSlice]
  · unfold frame_ret_pts
    iexists retId, ret_sz, ret_al
    isplitr [HretAlive HretSlice]
    · ipureintro; exact ⟨by rw [hf_2]; exact hret_get2, rfl, hr_pos, hr_al, hret_lay_opt, hr_inb⟩
    isplitr [HretAlive HretSlice]; · iexact HretInfo
    isplitl [HretAlive]; · iexact HretAlive
    unfold place_pts_uninit place_pts_raw
    iexists (List.replicate ret_sz.bytesNat .Uninit), retId, .Stack, retAddr, ret_sz, ret_al, ⟨0⟩, ret_sz, ret_al
    isplitr [HretSlice]
    · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, retPtr], hret_lay_opt, hret_lay_ret, hr_al, List.length_replicate⟩
    isplitr [HretSlice]; · iexact HretInfo
    iexact HretSlice
  · unfold frame_args_pts; iexact Hargs_pts

/-- Complete `evalCallLang` WP rule pushing the freshly allocated `callee` frame onto `self.stack`. -/
theorem iwp_evalCallLang {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value (BasicProvenance Unit) × Ty))
    (caller_ret : Place (BasicProvenance Unit) × Ty)
    (next_block unwind_block : Option BbName)
    (callee_ret_ty : Ty)
    (hwf_fn : callee.Wf T env.prog)
    (hvalid_sz : callee.localsValidSize T = true)
    (hconv : caller_conv = callee.calling_convention)
    (hret_ty : callee.locals.get callee.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility caller_ret.2 callee_ret_ty = .ret true)
    (hlen : callee.args.length = arguments.length)
    (hargs_compat : ∀ (loc : LocalName) (cval : Value (BasicProvenance Unit)) (cty : Ty),
      (loc, (cval, cty)) ∈ callee.args.zip arguments →
      ∃ aty, callee.locals.get loc = some aty ∧
        checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) :
    listSep (fun (v, ty) => val_valid T env v ty) arguments ⊢
      WPi (embedLangStep tid
        (self.evalCallLang env callee caller_conv arguments caller_ret next_block unwind_block).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun th' => iprop(∃ callee_fr ret_ptr arg_ptrs,
          ⌜th' = { self with stack := self.stack ++ [callee_fr] } ∧
            arg_ptrs.length = arguments.length ∧
            callee_fr.func = callee ∧
            callee_fr.stack_pop_action = .BackToCaller next_block unwind_block caller_ret.1.ptr.thin_pointer ∧
            callee_fr.next_block = callee.start ∧
            callee_fr.next_stmt = 0 ∧
            callee_fr.extra = () ∧
            List.Perm callee_fr.locals.entries ((callee.ret, ret_ptr) :: callee.args.zip arg_ptrs) ∧
            List.Pairwise (fun p q => compare p.1 q.1 = .lt) callee_fr.locals.entries⌝ ∗
          frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗
          frame_args_pts T env callee_fr callee.args arg_ptrs arguments) }} := by
  iintro Hvals
  unfold Thread.evalCallLang
  dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hcf := iwp_createFrameLang hwide SpawnOblig NoErrPost tid
    env callee (.BackToCaller next_block unwind_block caller_ret.1.ptr.thin_pointer)
    caller_conv caller_ret.2 arguments callee_ret_ty hwf_fn hvalid_sz hconv hret_ty
    hret_compat hlen hargs_compat $$ Hvals
  iapply wpi_wand $$ Hcf
  iintro %callee_fr ⟨%ret_ptr, %arg_ptrs, %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm, hpw⟩, Hret, Hargs⟩
  unfold Thread.mutateCurStack SpecList.push
  dsimp only [Bind.bind, Pure.pure, Specr.ITree.bind, Specr.ITree.pure, ExceptT.bind, ExceptT.pure,
    ExceptT.bindCont, ExceptT.run, ExceptT.mk]
  rw [embedLangStep_ret_ok]
  iapply wpi_pure
  iexists callee_fr, ret_ptr, arg_ptrs
  isplitr [Hret Hargs]
  · ipureintro; exact ⟨rfl, hlen_ap, hf, hspa, hnb, hns, hex, hperm, hpw⟩
  isplitl [Hret]; · iexact Hret
  iexact Hargs

/-- Complete composed `Terminator.Call` WP combining `iwp_evalTerminator_call`,
    `iwp_evalArgumentsLang`, and `iwp_evalCallLang` / `iwp_createFrameLang`. -/
theorem iwp_evalTerminator_call_complete {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (next_block unwind_block : Option BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        iprop(place_pts_uninit T env ret_place (.own 1) ret_ty ∗
          (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
            WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
              langH T SpawnOblig NoErrPost; ⊤
              {{ fun ((callee_val, _), th2) => iprop(∃ callee_fn : Function,
                ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
                evalArgsWP SpawnOblig tid env arguments th2
                  (fun (evalArgs, th3) => iprop(∃ callee_ret_ty : Ty,
                    ⌜callee_fn.Wf T env.prog ∧
                      callee_fn.localsValidSize T = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = evalArgs.length ∧
                      (∀ (loc : LocalName) (cval : Value (BasicProvenance Unit)) (cty : Ty),
                        (loc, (cval, cty)) ∈ callee_fn.args.zip evalArgs →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                    (∀ callee_fr ret_ptr arg_ptrs,
                      ⌜arg_ptrs.length = evalArgs.length ∧
                        callee_fr.func = callee_fn ∧
                        callee_fr.stack_pop_action =
                          .BackToCaller next_block unwind_block ret_place.ptr.thin_pointer ∧
                        callee_fr.next_block = callee_fn.start ∧
                        callee_fr.next_stmt = 0 ∧
                        callee_fr.extra = () ∧
                        List.Perm callee_fr.locals.entries ((callee_fn.ret, ret_ptr) :: callee_fn.args.zip arg_ptrs)⌝ -∗
                      frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
                      frame_args_pts T env callee_fr callee_fn.args arg_ptrs evalArgs -∗
                      Φ { th3 with stack := th3.stack ++ [callee_fr] })))) }})) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Call callee_expr caller_conv arguments ret_expr next_block unwind_block)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_call SpawnOblig TermPost tid self env callee_expr caller_conv arguments
    ret_expr next_block unwind_block Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iintro ⟨Huninit, Hwand⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'
  ihave H2 := Hwand $$ Huninit'
  iapply wpi_wand $$ H2
  iintro %res2
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iintro ⟨%callee_fn, %hfn, Hargs⟩
  iexists callee_fn
  isplitr; · ipureintro; exact hfn
  iapply (iwp_evalArgumentsLang SpawnOblig NoErrPost tid env arguments th2)
  iapply (evalArgsWP_mono SpawnOblig tid env arguments th2
    (fun (evalArgs, th3) => iprop(∃ callee_ret_ty,
      ⌜Function.Wf T callee_fn env.prog ∧
        Function.localsValidSize T callee_fn = true ∧
        caller_conv = callee_fn.calling_convention ∧
        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
        callee_fn.args.length = evalArgs.length ∧
        ∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
          ∃ aty, callee_fn.locals.get loc = some aty ∧
            checkAbiCompatibility cty aty = .ret true ∧
            cty.Wf T env.prog⌝ ∗
      listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
      (∀ callee_fr ret_ptr arg_ptrs,
        ⌜arg_ptrs.length = evalArgs.length ∧
          callee_fr.func = callee_fn ∧
          callee_fr.stack_pop_action =
            .BackToCaller next_block unwind_block ret_place.ptr.thin_pointer ∧
          callee_fr.next_block = callee_fn.start ∧
          callee_fr.next_stmt = 0 ∧
          callee_fr.extra = () ∧
          List.Perm callee_fr.locals.entries ((callee_fn.ret, ret_ptr) :: callee_fn.args.zip arg_ptrs)⌝ -∗
        frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
        frame_args_pts T env callee_fr callee_fn.args arg_ptrs evalArgs -∗
        Φ { th3 with stack := th3.stack ++ [callee_fr] })))
    (fun (evalArgs, th3) =>
      WPi (embedLangStep tid
        (th3.evalCallLang env callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }}))
  isplitr [Hargs]
  · iintro %res
    rcases res with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat⟩, Hvals, Hcont⟩
    ihave Hcall := iwp_evalCallLang hwide SpawnOblig TermPost tid
      th3 env callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block
      callee_ret_ty hwf_fn hvsz hconv hret_ty hret_compat hlen hargs_compat $$ Hvals
    iapply wpi_wand $$ Hcall
    iintro %th' ⟨%callee_fr, %ret_ptr, %arg_ptrs, %⟨hth, hlen_ap, hf, hspa, hnb, hns, hex, hperm, _⟩, Hret, Hargs⟩
    subst hth
    iapply Hcont $$ %callee_fr %ret_ptr %arg_ptrs [] Hret Hargs
    ipureintro; exact ⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm⟩
  · iexact Hargs

/-- Complete composed `Terminator.Return` WP pairing `iwp_evalTerminator_return_backToCaller`
    with general `iwp_teardownLocalsLang`. -/
theorem iwp_evalTerminator_return_complete {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : Value (BasicProvenance Unit))
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : callee_ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
      place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (local_slot_res T env fr.func) (pref ++ suff) ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [caller_fr, fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun th => iprop(⌜th = { stack := callers ++ [caller_fr.jumpToBlock nb], state := st, unwind_payloads := up }⌝ ∗
          D ∗ place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty) }} := by
  iintro ⟨HD, ⟨%ret_id, %ret_sz, %ret_al, %⟨hr_prov, hlay_opt⟩, HretInfo, HretAlive⟩, Hret_pts, Hother_locals, Hdst_uninit⟩
  ihave ⟨%hal_src, Hret_pts⟩ := (show place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ⊢@{IProp GF}
      iprop(⌜ret_al.isAligned ret_local_ptr.addr = true⌝ ∗
        place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty) from by
      unfold place_pts place_pts_raw
      iintro ⟨%bs, %hdec, ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al', ⟨%h1, %h2, %h3, %hl', %h5, %hal', %h7⟩, Hi, Hs⟩, Hv⟩
      have hszal : sz' = ret_sz ∧ al' = ret_al := by
        have : some (LayoutStrategy.Sized sz' al') = some (LayoutStrategy.Sized ret_sz ret_al) := hl'.symm.trans hlay_opt
        exact LayoutStrategy.Sized.inj (Option.some.inj this)
      rcases hszal with ⟨rfl, rfl⟩
      isplitr
      · ipureintro; simpa [ThinPointer.widen] using hal'
      iexists bs; isplitr; · ipureintro; exact hdec
      isplitl [Hi Hs]
      · iexists id', k', ba', asz', aal', off', sz', al'
        isplitr; · ipureintro; exact ⟨h1, h2, h3, hl', h5, hal', h7⟩
        isplitl [Hi]; · iexact Hi
        iexact Hs
      iexact Hv) $$ Hret_pts
  ihave ⟨%hal_dst, Hdst_uninit⟩ := (show place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ⊢@{IProp GF}
      iprop(⌜ret_al.isAligned caller_ret_ptr.addr = true⌝ ∗
        place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨%bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al', ⟨%h1, %h2, %h3, %hl', %h5, %hal', %h7⟩, Hi, Hs⟩
      have hszal : sz' = ret_sz ∧ al' = ret_al := by
        have : some (LayoutStrategy.Sized sz' al') = some (LayoutStrategy.Sized ret_sz ret_al) := hl'.symm.trans hlay_opt
        exact LayoutStrategy.Sized.inj (Option.some.inj this)
      rcases hszal with ⟨rfl, rfl⟩
      isplitr
      · ipureintro; simpa [ThinPointer.widen] using hal'
      iexists bs, id', k', ba', asz', aal', off', sz', al'
      isplitr; · ipureintro; exact ⟨h1, h2, h3, hl', h5, hal', h7⟩
      isplitl [Hi]; · iexact Hi
      iexact Hs) $$ Hdst_uninit
  have hlay_ret : callee_ty.layout T = .ret (.Sized ret_sz ret_al) :=
    Ty.layout_eq_ret_of_layout? T callee_ty (.Sized ret_sz ret_al) hlay_opt
  have hjmp := Thread.jumpToBlock_append_singleton callers caller_fr st up nb
  let R : IProp GF := iprop(D ∗
    alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
    alloc_alive (T := T) ret_id .Stack ret_sz (.own 1) ∗
    listSep (local_slot_res T env fr.func) (pref ++ suff))
  iapply (iwp_evalTerminator_return_backToCaller hwide SpawnOblig TermPost tid
    caller_fr fr callers st up env nb ub caller_ret_ptr ret_local_ptr callee_ty (.Sized ret_sz ret_al)
    ret_al (.own 1) ret_val _ R D hpop hret hlay_ret rfl hloc hal_src hal_dst hwf hjmp)
  · iintro ⟨⟨HD', Hinfo', Halive', Hothers'⟩, Hret_pts'⟩
    ihave Hret_uninit := place_pts_to_uninit_callwp env _ (.own 1) ret_val callee_ty $$ Hret_pts'
    ihave Hlocs := (show alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        alloc_alive (T := T) ret_id .Stack ret_sz (.own 1) ∗
        place_pts_uninit T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
        listSep (local_slot_res T env fr.func) (pref ++ suff) ⊢@{IProp GF}
        listSep (local_slot_res T env fr.func) fr.locals.entries from by
      iintro ⟨Hinfo', Halive', Hret_uninit, Hothers'⟩
      rw [hentries]
      iapply (listSep_split_at (local_slot_res T env fr.func) pref suff (fr.func.ret, ret_local_ptr)).2
      isplitr [Hothers']
      · unfold local_slot_res
        iexists ret_id, ret_sz, ret_al, callee_ty
        isplitr [Hinfo' Halive' Hret_uninit]
        · ipureintro; exact ⟨hret, hlay_opt, hr_prov⟩
        isplitl [Hinfo']; · iexact Hinfo'
        isplitl [Halive']; · iexact Halive'
        iexact Hret_uninit
      · iexact Hothers') $$ [Hinfo' Halive' Hret_uninit Hothers']
    · isplitl [Hinfo']; · iexact Hinfo'
      isplitl [Halive']; · iexact Halive'
      isplitl [Hret_uninit]; · iexact Hret_uninit
      iexact Hothers'
    ihave Htd := iwp_teardownLocalsLang SpawnOblig NoErrPost tid (Ms := ⊤) env fr $$ Hlocs
    iapply wpi_wand $$ Htd
    iintro %u _; cases u; iexact HD'
  · iintro ⟨HD', Hinfo', Halive', Hothers'⟩
    ihave Hdf := hDeref $$ HD'
    iapply wpi_wand $$ Hdf
    iintro %u HD''; cases u
    isplitl [HD'']; · iexact HD''
    isplitl [Hinfo']; · iexact Hinfo'
    isplitl [Halive']; · iexact Halive'
    iexact Hothers'
  · isplitl [HD HretInfo HretAlive Hother_locals]
    · isplitl [HD]; · iexact HD
      isplitl [HretInfo]; · iexact HretInfo
      isplitl [HretAlive]; · iexact HretAlive
      iexact Hother_locals
    isplitl [Hret_pts]; · iexact Hret_pts
    iexact Hdst_uninit

end FrameLifecycleWP

section FunctionSpecsAndLoeb

/-- Entry bundling a MiniRust `Function` with its Iris pre- and postconditions. -/
structure FnSpecEntry (GF : BundledGFunctors) where
  func : Function
  Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF
  Post : Value (BasicProvenance Unit) → IProp GF

/-- Stack- and thread-polymorphic weakest precondition for executing a MiniRust function frame
    on top of an arbitrary caller frame `caller_fr` and call stack `callers` on thread `tid`,
    directly over unified `threadWP`. -/
def fn_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ callee_fr ret_ptr arg_ptrs args callee_ret_ty,
    ⌜st = .Enabled ∧
      func.locals.get func.ret = some callee_ret_ty ∧
      callee_fr.func = func ∧
      callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      callee_fr.next_block = func.start ∧
      callee_fr.next_stmt = 0 ∧
      callee_fr.extra = () ∧
      List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
      func.args.length = args.length ∧
      arg_ptrs.length = args.length⌝ -∗
    Pre args -∗
    frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
    frame_args_pts T env callee_fr func.args arg_ptrs args -∗
    place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
      threadWP env TermPost tid caller_th') -∗
    threadWP env TermPost tid
      { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up })

/-- Persistent, stack- and thread-polymorphic specification for a MiniRust function over `threadWP`. -/
def fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr nb ub caller_ret_ptr st up,
    fn_wp env TermPost func Pre Post
      tid callers caller_fr nb ub caller_ret_ptr st up)

instance fn_spec_persistent {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) :
    Persistent (fn_spec env TermPost func Pre Post) := by
  unfold fn_spec; infer_instance

/-- Löb induction principle for a single (possibly recursive) function specification. -/
theorem fn_spec_loeb {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) :
    □ (▷ fn_spec env TermPost func Pre Post -∗
      ∀ tid callers caller_fr nb ub caller_ret_ptr st up,
        fn_wp env TermPost func Pre Post
          tid callers caller_fr nb ub caller_ret_ptr st up) ⊢
      fn_spec env TermPost func Pre Post := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := fn_spec env TermPost func Pre Post))
  imodintro
  iintro #Hlater
  unfold fn_spec
  imodintro
  iapply Hbody $$ Hlater

/-- Mutual Löb induction for verifying an arbitrary family of (mutually recursive) functions. -/
theorem prog_fn_specs_sound {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {ι : Type} (specs : ι → FnSpecEntry GF) :
    □ (▷ (∀ i, fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post) -∗
      ∀ i tid callers caller_fr nb ub caller_ret_ptr st up,
        fn_wp env TermPost (specs i).func (specs i).Pre (specs i).Post
          tid callers caller_fr nb ub caller_ret_ptr st up) ⊢
      ∀ i, fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := iprop(∀ i, fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post)))
  imodintro
  iintro #Hlater %i
  unfold fn_spec
  imodintro
  ihave Hall := Hbody $$ Hlater
  iapply (Iris.BI.forall_elim (PROP := IProp GF) i) $$ Hall

/-- Step-and-call rule for `threadWP`: consumes one `▷` via `threadWP_step` (so Löb-inductive
    `▷ fn_spec` assumptions in the caller context are stripped before evaluating the call),
    executes a `Terminator.Call` in `caller_fr` on top of `callers`, and invokes the callee `fn_spec`. -/
theorem threadWP_call_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  threadWP env TermPost tid caller_th')))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply threadWP_step
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers caller_fr .Enabled up env blk hbb hlen_stmts)
  rw [hterm]
  iapply (iwp_evalTerminator_call_complete hwide (threadWP env TermPost) TermPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    env callee_expr caller_conv arguments ret_expr (some nb) ub _ P ?_) $$ HP
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iintro ⟨Huninit, Hwand⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'
  ihave H2 := Hwand $$ Huninit'
  iapply wpi_wand $$ H2
  iintro %res2
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iintro ⟨%hfn, Hargs⟩
  iexists callee_fn
  isplitr; · ipureintro; exact hfn
  iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments th2
    (fun (evalArgs, th3) =>
      iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
        ⌜Function.Wf T callee_fn env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          caller_conv = callee_fn.calling_convention ∧
          callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
          checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
          callee_fn.args.length = evalArgs.length ∧
          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T env.prog) ∧
          th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
          ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
        listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
        fn_spec env TermPost callee_fn Pre Post ∗
        Pre evalArgs ∗
        place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ ret_val caller_th',
          ⌜Thread.jumpToBlock (M := BasicMem T)
            { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
            nb = .ret caller_th'⌝ -∗
          Post ret_val -∗
          place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP env TermPost tid caller_th'))) _)
  isplitr [Hargs]
  · iintro %res; rcases res with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
      %⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat, hth3, hret_eq⟩,
      Hvals, #Hspec, Hpre, Hdst, Hret_cont⟩
    iexists callee_ret_ty
    isplitr [Hvals Hpre Hdst Hret_cont]
    · ipureintro; exact ⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat⟩
    isplitl [Hvals]; · iexact Hvals
    iintro %callee_fr %ret_ptr %arg_ptrs %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm⟩ Hret Hargs
    subst hth3 hret_eq
    dsimp only
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    ieval (unfold fn_spec fn_wp) at Hspec
    iapply Hspec $$ %tid %callers' %caller_fr' %nb %ub %caller_ret_ptr %ThreadState.Enabled %up'
      %callee_fr %ret_ptr %arg_ptrs %evalArgs %callee_ret_ty [] Hpre Hret Hargs Hdst Hret_cont
    ipureintro
    exact ⟨rfl, hret_ty, hf, hspa, hnb, hns, hex, hperm, hlen, hlen_ap⟩
  · iexact Hargs

/-- Alias for `fn_wp` preserving multi-threaded naming compatibility. -/
abbrev par_fn_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  fn_wp env TermPost func Pre Post tid callers caller_fr nb ub caller_ret_ptr st up

/-- Alias for `fn_spec` preserving multi-threaded naming compatibility. -/
abbrev par_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) : IProp GF :=
  fn_spec env TermPost func Pre Post

/-- Alias for `fn_spec_loeb` preserving multi-threaded naming compatibility. -/
theorem par_fn_spec_loeb {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) :
    □ (▷ par_fn_spec env TermPost func Pre Post -∗
      ∀ tid callers caller_fr nb ub caller_ret_ptr st up,
        par_fn_wp env TermPost func Pre Post
          tid callers caller_fr nb ub caller_ret_ptr st up) ⊢
      par_fn_spec env TermPost func Pre Post :=
  fn_spec_loeb env TermPost func Pre Post

/-- Alias for `prog_fn_specs_sound` preserving multi-threaded naming compatibility. -/
theorem par_prog_fn_specs_sound {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {ι : Type} (specs : ι → FnSpecEntry GF) :
    □ (▷ (∀ i, par_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post) -∗
      ∀ i tid callers caller_fr nb ub caller_ret_ptr st up,
        par_fn_wp env TermPost (specs i).func (specs i).Pre (specs i).Post
          tid callers caller_fr nb ub caller_ret_ptr st up) ⊢
      ∀ i, par_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post :=
  prog_fn_specs_sound env TermPost specs

/-- Alias for `threadWP_call_spec` preserving multi-threaded naming compatibility. -/
theorem par_thread_steps_call_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                par_fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  threadWP env TermPost tid caller_th')))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  threadWP_call_spec hwide env TermPost tid callers caller_fr up blk callee_expr caller_conv
    arguments ret_expr nb ub callee_fn Pre Post P hbb hlen_stmts hterm hstep

/-- Alias for `threadWP_call_spec` preserving sequential naming compatibility. -/
theorem iwp_thread_steps_call_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  threadWP env TermPost tid caller_th')))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  threadWP_call_spec hwide env TermPost tid callers caller_fr up blk callee_expr caller_conv
    arguments ret_expr nb ub callee_fn Pre Post P hbb hlen_stmts hterm hstep

end FunctionSpecsAndLoeb

end MiniRust.Iris
