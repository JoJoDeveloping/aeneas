import MiniRust.Iris.BasicMemLogic
import MiniRust.Iris.LangWP
import MiniRust.Iris.Adequacy

/-! # Generic MiniRust Machine Initialization (`iwp_machine_new`) & Closed Adequacy Wrappers

Proves a concurrency-generic weakest precondition for `Machine.new (BasicMem T) prog () stdout stderr`
under a single decidable precondition `prog.InitOk T = true`, plus closed adequacy wrappers
(`minirust_iris_verify_*`) for `seqNoLockConc` and `seqConc`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section InitSpecMapHelpers

private theorem ord_then_eq (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private instance : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

private instance : Std.LawfulEqOrd Name where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance : Std.OrientedOrd GlobalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

private instance : Std.LawfulEqOrd GlobalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance : Std.OrientedOrd FnName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

private instance : Std.LawfulEqOrd FnName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance : Std.OrientedOrd VTableName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

private instance : Std.LawfulEqOrd VTableName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private theorem specMap_insertOnly_nil {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v).entries = [(k, v)] := rfl

private theorem specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek
  · rfl
  · rfl
  · dsimp only

private theorem specMap_get_insertOnly_self {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    (m.insertOnly k v).get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil, List.find?, Std.ReflCmp.compare_self, beq_self_eq_true]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons]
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

private theorem specMap_get_insertOnly_ne {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') (v : V) :
    (m.insertOnly k v).get k' = m.get k' := by
  cases m with | mk entries =>
  have hncmp : (compare k k' == .eq) = false := by
    cases h : compare k k' <;> simp
    exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
  induction entries with
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil, List.find?, hncmp]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, hncmp]
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq; simp [List.find?, hncmp]
    | gt =>
      simp only [SpecMap.get, List.find?] at ih ⊢
      cases compare ek k' <;> simp [ih]

private theorem specMap_mem_insertOnly_entries {K V : Type} [Ord K]
    (m : SpecMap K V) (k : K) (v : V) (a : K) (b : V)
    (h : (a, b) ∈ (m.insertOnly k v).entries) :
    (a = k ∧ b = v) ∨ (a, b) ∈ m.entries := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    rw [specMap_insertOnly_nil] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_insertOnly_cons] at h
    cases hcmp : compare k ek with
    | lt =>
      rw [hcmp] at h
      simp only [List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h
    | eq =>
      rw [hcmp] at h
      simp only [List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | gt =>
      rw [hcmp] at h
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases ih h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

end InitSpecMapHelpers

section InitPreconditions

/-- Check that no two entries in a `SpecMap` backing list have equal keys (`compare k k' == .eq`). -/
def mapEntriesUnique {K V : Type} [Ord K] : List (K × V) → Bool
  | [] => true
  | (k, _) :: rest => rest.all (fun (k', _) => compare k k' != .eq) && mapEntriesUnique rest

/-- Decidable initialization precondition bundling everything `iwp_machine_new` needs to step
    `Machine.new (BasicMem T) prog () stdout stderr` without panic or allocation failure. -/
def _root_.MiniRust.Program.InitOk (T : Type) [Target T] (prog : Program) : Bool :=
  (prog.checkWf T).isOk &&
  !(Target.ptrSize T).isZero &&
  Target.validSize T Size.ZERO &&
  prog.globals.entries.all (fun (_, g) => Target.validSize T ⟨g.bytes.length⟩) &&
  mapEntriesUnique prog.globals.entries &&
  mapEntriesUnique prog.functions.entries &&
  mapEntriesUnique prog.vtables.entries &&
  match prog.functions.get prog.start with
  | some fn =>
    match fn.locals.get fn.ret with
    | some ret_ty => runPanic (checkAbiCompatibility unitTy ret_ty) == .ok true
    | none => false
  | none => false

/-- Pure specification of the initial byte list written into a global allocation by `Machine.new`. -/
def initGlobalBytes (T : Type) [Target T]
    (global_ptrs : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (g : Global) : PanicM (SpecList (AbstractByte (BasicProvenance Unit))) := do
  let mut bytes : SpecList (AbstractByte (BasicProvenance Unit)) := g.bytes.map fun b =>
    match b with
    | some x => .Init x none
    | none => .Uninit
  for (i, relocation) in g.relocations do
    let base ← global_ptrs.indexAtM relocation.name
    let ptr := base.wrappingOffset T relocation.offset.bytes
    let encoded_ptr ← encodePtr T ptr
    bytes ← SpecList.writeSubsliceAtIndexM bytes i.bytes encoded_ptr
  return bytes

theorem initOk_checkWf {T : Type} [Target T] {prog : Program}
    (h : prog.InitOk T = true) : prog.checkWf T = .ok () := by
  simp only [Program.InitOk, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hwf, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  cases hcf : prog.checkWf T with
  | ok u => cases u; rfl
  | error e => simp [hcf, Except.toBool] at hwf

theorem initOk_ptrSize_pos {T : Type} [Target T] {prog : Program}
    (h : prog.InitOk T = true) : 0 < (Target.ptrSize T).bytes := by
  simp only [Program.InitOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, hnz⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  cases hps : Target.ptrSize T with
  | mk raw =>
    rw [hps] at hnz
    simp only [Size.isZero] at hnz
    simp only [Size.bytes]
    have hne : raw ≠ 0 := by
      intro hr; subst hr; simp at hnz
    cases raw with
    | zero => exact absurd rfl hne
    | succ n => exact Int.ofNat_succ_pos n

theorem initOk_validSize_zero {T : Type} [Target T] {prog : Program}
    (h : prog.InitOk T = true) : Target.validSize T Size.ZERO = true := by
  simp only [Program.InitOk, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem initOk_globals_validSize {T : Type} [Target T] {prog : Program}
    (h : prog.InitOk T = true) :
    ∀ p ∈ prog.globals.entries, Target.validSize T ⟨p.2.bytes.length⟩ = true := by
  simp only [Program.InitOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.2

theorem initOk_unique {T : Type} [Target T] {prog : Program}
    (h : prog.InitOk T = true) :
    mapEntriesUnique prog.globals.entries = true ∧
    mapEntriesUnique prog.functions.entries = true ∧
    mapEntriesUnique prog.vtables.entries = true := by
  simp only [Program.InitOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem initOk_start_fn {T : Type} [Target T] {prog : Program}
    (h : prog.InitOk T = true) :
    ∃ fn ret_ty,
      prog.functions.get prog.start = some fn ∧
      fn.locals.get fn.ret = some ret_ty ∧
      checkAbiCompatibility unitTy ret_ty = .ret true := by
  simp only [Program.InitOk, Bool.and_eq_true] at h
  have hmatch := h.2
  cases hfn : prog.functions.get prog.start with
  | none => simp [hfn] at hmatch
  | some fn =>
    simp only [hfn] at hmatch
    cases hret : fn.locals.get fn.ret with
    | none => simp [hret] at hmatch
    | some ret_ty =>
      simp only [hret] at hmatch
      refine ⟨fn, ret_ty, rfl, hret, ?_⟩
      unfold runPanic at hmatch
      cases hc : checkAbiCompatibility unitTy ret_ty with
      | ret b => simp [hc] at hmatch; subst hmatch; rfl
      | vis q _ => cases q; simp [hc] at hmatch

end InitPreconditions

section InitPostAndResources

/-- Separating conjunction over a list of elements. -/
def listSep {GF : BundledGFunctors} {α : Type} (P : α → IProp GF) : List α → IProp GF
  | [] => emp
  | x :: xs => iprop(P x ∗ listSep P xs)

theorem listSep_app {GF : BundledGFunctors} {α : Type} (P : α → IProp GF) (xs ys : List α) :
    listSep P (xs ++ ys) ⊣⊢ iprop(listSep P xs ∗ listSep P ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, listSep]
    exact (BI.emp_sep (PROP := IProp GF) (P := listSep P ys)).symm
  | cons x xs ih =>
    simp only [List.cons_append, listSep]
    apply antisymm
    · iintro ⟨Hx, Hrest⟩
      ihave ⟨Hxs, Hys⟩ := ih.1 $$ Hrest
      isplitl [Hx Hxs]
      · isplitl [Hx]; iexact Hx; iexact Hxs
      · iexact Hys
    · iintro ⟨⟨Hx, Hxs⟩, Hys⟩
      isplitl [Hx]; iexact Hx
      iapply ih.2
      isplitl [Hxs]; iexact Hxs; iexact Hys

theorem listSep_split_mem {GF : BundledGFunctors} {α : Type} (P : α → IProp GF) {x : α} {xs : List α}
    (hx : x ∈ xs) :
    listSep P xs ⊢ iprop(P x ∗ (P x -∗ listSep P xs)) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    dsimp only [listSep]
    rcases hx with rfl | hx
    · iintro ⟨Hx, Hys⟩
      isplitl [Hx]; iexact Hx
      iintro Hx'
      isplitl [Hx']; iexact Hx'; iexact Hys
    · iintro ⟨Hy, Hys⟩
      ihave ⟨Hx, Hback⟩ := ih hx $$ Hys
      isplitl [Hx]; iexact Hx
      iintro Hx'
      isplitl [Hy]; iexact Hy
      iapply Hback; iexact Hx'

/-- Post-state invariants guaranteed after `Machine.new (BasicMem T) prog () stdout stderr`. -/
structure MachineNewPost (T : Type) [Target T] (prog : Program) (stdout stderr : DynWrite)
    (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit))
    (retId : AllocId) : Prop where
  active_accesses_empty : m₀.mem.active_accesses = []
  prog_eq : m₀.prog = prog
  stdout_eq : m₀.stdout = stdout
  stderr_eq : m₀.stderr = stderr
  intptrcast_eq : m₀.intptrcast = IntPtrCast.new
  locks_eq : m₀.locks = []
  active_thread_eq : m₀.active_thread = 0
  pending_eq : m₀.pending = [none]
  threads_eq : m₀.threads = [t₀]
  start_fn_eq : prog.functions.get prog.start = some start_fn
  ret_ty_eq : start_fn.locals.get start_fn.ret = some ret_ty
  ret_layout_eq : ret_ty.layout? T = some (.Sized Size.ZERO Align.ONE)
  start_args_empty : start_fn.args = []
  t0_state_eq : t₀.state = .Enabled
  t0_stack_eq : t₀.stack = [{
    func := start_fn
    locals := SpecMap.empty.insertOnly start_fn.ret retPtr
    stack_pop_action := .BottomOfStack
    next_block := start_fn.start
    next_stmt := 0
    extra := ()
  }]
  t0_unwind_eq : t₀.unwind_payloads = []
  retPtr_prov : retPtr.provenance = some (retId, ())
  retPtr_addr_pos : 0 < retPtr.addr
  global_ptrs_corr : ∀ name g, prog.globals.get name = some g → ∃ ptr, m₀.global_ptrs.get name = some ptr
  fn_ptrs_corr : ∀ name f, prog.functions.get name = some f → ∃ ptr, m₀.fn_ptrs.get name = some ptr
  fn_ptrs_dom : ∀ name ptr, (name, ptr) ∈ m₀.fn_ptrs.entries →
    m₀.fn_ptrs.get name = some ptr ∧ ∃ f, prog.functions.get name = some f
  vtable_ptrs_corr : ∀ name v, prog.vtables.get name = some v → ∃ ptr, m₀.vtable_ptrs.get name = some ptr

/-- Initial Iris heap ownership for one allocated and relocated global entry. -/
def global_init_res (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (entry : GlobalName × Global) : IProp GF :=
  iprop(∃ ptr id bs,
    ⌜env.global_ptrs.get entry.1 = some ptr ∧
      ptr.provenance = some (id, ()) ∧
      0 < ptr.addr ∧
      entry.2.align.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + entry.2.bytes.length) .Unsigned (Target.ptrSize T) = true ∧
      initGlobalBytes T env.global_ptrs entry.2 = .ret bs⌝ ∗
    alloc_info (T := T) id .Global ptr.addr ⟨entry.2.bytes.length⟩ entry.2.align ∗
    alloc_alive (T := T) id .Global ⟨entry.2.bytes.length⟩ (.own 1) ∗
    alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs)

/-- Initial Iris heap ownership for one function pointer allocation. -/
def fn_init_res (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (entry : FnName × Function) : IProp GF :=
  iprop(∃ ptr id,
    ⌜env.fn_ptrs.get entry.1 = some ptr ∧ ptr.provenance = some (id, ()) ∧ 0 < ptr.addr⌝ ∗
    alloc_info (T := T) id .Function ptr.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := T) id .Function Size.ZERO (.own 1))

/-- Initial Iris heap ownership for one vtable pointer allocation. -/
def vtable_init_res (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (entry : VTableName × VTable) : IProp GF :=
  iprop(∃ ptr id,
    ⌜env.vtable_ptrs.get entry.1 = some ptr ∧ ptr.provenance = some (id, ()) ∧ 0 < ptr.addr⌝ ∗
    alloc_info (T := T) id .VTable ptr.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := T) id .VTable Size.ZERO (.own 1))

/-- Full initial Iris heap ownership handed to callers of `iwp_machine_new`: the return local slot
    plus every global, function, and vtable allocation. -/
def prog_init_resources (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ret_ty : Ty)
    (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId) : IProp GF :=
  iprop(alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
    place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
    listSep (global_init_res T env) env.prog.globals.entries ∗
    listSep (fn_init_res T env) env.prog.functions.entries ∗
    listSep (vtable_init_res T env) env.prog.vtables.entries)

end InitPostAndResources

section InitLoopHelpers

theorem mapEntriesUnique_append {K V : Type} [Ord K] [Std.OrientedOrd K]
    {pref suff : List (K × V)} {k : K} {v : V}
    (h : mapEntriesUnique (pref ++ (k, v) :: suff) = true) :
    (∀ p ∈ pref, compare p.1 k != .eq) ∧
    (∀ q ∈ suff, compare k q.1 != .eq) ∧
    mapEntriesUnique (pref ++ suff) = true := by
  induction pref with
  | nil =>
    simp only [List.nil_append, mapEntriesUnique, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨by simp, h.1, h.2⟩
  | cons x xs ih =>
    simp only [List.cons_append, mapEntriesUnique, Bool.and_eq_true, List.all_eq_true] at h
    have hmem : ∀ p ∈ xs ++ (k, v) :: suff, compare x.1 p.1 != .eq := h.1
    have ih' := ih h.2
    refine ⟨?_, ih'.2.1, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hmem (k, v) (by simp)
      · exact ih'.1 p hp
    · simp only [List.cons_append, mapEntriesUnique, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun q hq => hmem q (by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)), ih'.2.2⟩

theorem mapEntriesUnique_head_ne {K V : Type} [Ord K] [Std.OrientedOrd K]
    {pref suff : List (K × V)} {k : K} {v : V}
    (h : mapEntriesUnique (pref ++ (k, v) :: suff) = true) :
    ∀ p ∈ pref, compare p.1 k ≠ .eq := by
  intro p hp heq
  have h1 := (mapEntriesUnique_append h).1 p hp
  simp [heq] at h1

theorem specMap_get_of_mem_unique {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {entries : List (K × V)} (huniq : mapEntriesUnique entries = true)
    {k : K} {v : V} (hmem : (k, v) ∈ entries) :
    (SpecMap.mk entries).get k = some v := by
  induction entries with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [mapEntriesUnique, Bool.and_eq_true, List.all_eq_true] at huniq
    simp only [SpecMap.get, List.find?]
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases heq with ⟨rfl, rfl⟩
      simp [Std.ReflCmp.compare_self]
    · cases hcmp : compare k' k with
      | eq =>
        have hk := Std.LawfulEqOrd.eq_of_compare hcmp
        subst hk
        have hall := huniq.1 (k', v) htl
        simp [Std.ReflCmp.compare_self] at hall
      | lt => exact ih huniq.2 htl
      | gt => exact ih huniq.2 htl

theorem listSep_mono_mem {GF : BundledGFunctors} {α : Type} (P Q : α → IProp GF) (xs : List α)
    (h : ∀ x ∈ xs, P x ⊢ Q x) :
    listSep P xs ⊢ listSep Q xs := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    dsimp only [listSep]
    iintro ⟨Hx, Hxs⟩
    isplitl [Hx]
    · iapply (h x (by simp)); iexact Hx
    · iapply (ih (fun y hy => h y (by simp [hy]))); iexact Hxs

private theorem itree_bind_assoc {E : EffectSig} {α β γ : Type}
    (t : ITree E α) (f : α → ITree E β) (g : β → ITree E γ) :
    ITree.bind (ITree.bind t f) g = ITree.bind t (fun a => ITree.bind (f a) g) := by
  induction t with
  | ret a => rfl
  | vis q k ih =>
    simp only [ITree.bind]
    congr 1; funext r; exact ih r

private theorem exceptT_bind_pure_yield {Sig : EffectSig} {σ : Type}
    (t : ExceptT TerminationInfo (ITree Sig) σ)
    (k : σ → ExceptT TerminationInfo (ITree Sig) σ) :
    (ExceptT.bind (ExceptT.bind t (fun s' => ExceptT.pure (ForInStep.yield s')))
      (fun r => match r with | .done b => ExceptT.pure b | .yield b => k b)).run =
      (ExceptT.bind t k).run := by
  change ITree.bind (ITree.bind t.run (ExceptT.bindCont (fun s' => .ret (.ok (ForInStep.yield s')))))
    (ExceptT.bindCont (fun r => match r with | .done b => .ret (.ok b) | .yield b => k b)) =
    ITree.bind t.run (ExceptT.bindCont k)
  rw [itree_bind_assoc]
  congr 1; funext res
  cases res with
  | error e => rfl
  | ok a => rfl

theorem iwp_forIn_list_step {Sig : EffectSig} {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {α σ : Type} (H : iHandler Sig GF) (TermPost : TerminationInfo → IProp GF)
    (body : α → σ → ExceptT TerminationInfo (ITree Sig) (ForInStep σ))
    (orig : List α) (Inv : List α → σ → IProp GF)
    (hstep : ∀ pref x (suff : List α) s, pref ++ x :: suff = orig →
      Inv pref s ⊢ iwp_itree H TermPost (body x s).run
        (fun r => match r with | .yield s' => Inv (pref ++ [x]) s' | .done _ => iprop(False)))
    (xs : List α) (pref : List α) (horig : pref ++ xs = orig) (s₀ : σ)
    (Φ : σ → IProp GF)
    (hdone : ∀ s, Inv orig s ⊢ Φ s) :
    Inv pref s₀ ⊢
      iwp_itree H TermPost (forIn xs s₀ body).run Φ := by
  induction xs generalizing pref s₀ with
  | nil =>
    change Inv pref s₀ ⊢ iwp_itree H TermPost (ITree.ret (.ok s₀)) Φ
    dsimp only [iwp_itree]
    iintro Hinv
    imodintro
    rw [List.append_nil] at horig
    subst horig
    iapply (hdone s₀)
    iexact Hinv
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hstep pref x xs s₀ horig).trans
      ((iwp_itree_mono H TermPost (body x s₀).run ?_).trans
        (iwp_itree_bind H TermPost (body x s₀) _ Φ))
    intro r
    cases r with
    | done _ => iintro %Hf; exfalso; exact Hf
    | yield s₁ => exact ih (pref ++ [x]) (by simpa [List.append_assoc] using horig) s₁

end InitLoopHelpers

section MachineNewWP

private def ITreeRetSat {E : EffectSig} {α : Type} (P : α → Prop) :
    ITree E (Except TerminationInfo α) → Prop
  | .ret (.ok a) => P a
  | .ret (.error _) => True
  | .vis _ k => ∀ r, ITreeRetSat P (k r)

private theorem iwp_itree_ret_sat {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (P : α → Prop) (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF)
    (hsat : ITreeRetSat P t) :
    iwp_itree H TermPost t Φ ⊢ iwp_itree H TermPost t (fun a => iprop(⌜P a⌝ ∗ Φ a)) := by
  induction t with
  | ret res =>
    cases res with
    | ok a =>
      dsimp only [iwp_itree, ITreeRetSat] at hsat ⊢
      iintro >Hφ; imodintro
      isplitr
      · ipureintro; exact hsat
      · iexact Hφ
    | error _ => exact .rfl
  | vis q k ih =>
    dsimp only [iwp_itree, ITreeRetSat] at hsat ⊢
    iintro >Hq; imodintro
    iapply H.mono $$ [] Hq
    iintro %r Hr
    iapply (ih r (hsat r)); iexact Hr

private theorem itreeRetSat_bind {E : EffectSig} {α β : Type} (P : β → Prop)
    (t : ITree E (Except TerminationInfo α)) (f : α → ITree E (Except TerminationInfo β))
    (hf : ∀ a, ITreeRetSat P (f a)) :
    ITreeRetSat P (ITree.bind t (ExceptT.bindCont (fun a => ExceptT.mk (f a)))) := by
  induction t with
  | ret res => cases res with | ok a => exact hf a | error _ => trivial
  | vis q k ih => intro r; exact ih r

private theorem concurrentMemory_allocate_retSat_accesses (T : Type) [Target T]
    (mem : ConcurrentMemory (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align) :
    ITreeRetSat (fun res => res.2.active_accesses = mem.active_accesses) (mem.allocate kind size align).run := by
  unfold ConcurrentMemory.allocate
  dsimp only [ExceptT.run, bind, ExceptT.bind]
  apply itreeRetSat_bind
  intro (ptr, mem')
  rfl

private theorem concurrentMemory_store_unwrap_retSat_active (T : Type) [Target T]
    (mem : ConcurrentMemory (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity) :
    ITreeRetSat (fun mem' => mem'.active_accesses = mem.active_accesses)
      (liftM (ResultPanicM.unwrapM (mem.store ptr bytes align atomicity)) :
        NdResultM (BasicProvenance Unit) (ConcurrentMemory (BasicMem T))).run := by
  have aux : ∀ (t : ResultPanicM (ConcurrentMemory (BasicMem T))),
      ITreeRetSat (fun m' => m'.active_accesses = mem.active_accesses) t.run →
      ITreeRetSat (fun m' => m'.active_accesses = mem.active_accesses)
        (liftM (ResultPanicM.unwrapM t) : NdResultM (BasicProvenance Unit) (ConcurrentMemory (BasicMem T))).run := by
    intro t ht
    change ITreeRetSat _ (ITree.liftPanic (ITree.bind (ITree.bind t.run _) (ITree.pure ∘ Except.ok)))
    cases htr : t.run with
    | ret res =>
      rw [htr] at ht
      cases res with
      | ok m' => exact ht
      | error _ => intro e; exact Empty.elim e
    | vis q _ => cases q; intro e; exact Empty.elim e
  refine aux (mem.store ptr bytes align atomicity) ?_
  unfold ConcurrentMemory.store ConcurrentMemory.atomicStore
  split
  · dsimp only [ExceptT.run, bind, ExceptT.bind]
    apply itreeRetSat_bind; intro _
    apply itreeRetSat_bind; intro _
    split
    · rfl
    · split
      · trivial
      · rfl
  · dsimp only [ExceptT.run, bind, ExceptT.bind]
    apply itreeRetSat_bind; intro _
    apply itreeRetSat_bind; intro _
    split
    · rfl
    · intro e; exact Empty.elim e

private theorem iwp_basicMem_allocate_init_accesses (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (shared : SharedMem (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align)
    (TermPost : TerminationInfo → IProp GF) (hsz : Target.validSize T size = true) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost (shared.mem.allocate kind size align).run
        (fun (ptr, mem') =>
          let id : AllocId := ⟨shared.mem.memory.allocations.length⟩
          iprop(basicMemInterp T { shared with mem := mem' } ∗
            ⌜mem'.active_accesses = shared.mem.active_accesses ∧ ptr.provenance = some (id, ()) ∧
              0 < ptr.addr ∧ align.isAligned ptr.addr = true ∧
              SpecInt.inBounds (ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            alloc_info (T := T) id kind ptr.addr size align ∗
            alloc_alive (T := T) id kind size (.own 1) ∗
            alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit))) := by
  iintro Hmem
  ihave Halloc := iwp_basicMem_allocate_init T shared kind size align TermPost hsz $$ Hmem
  ihave Hsat := iwp_itree_ret_sat (base_iHandler (BasicProvenance Unit)) TermPost
    (fun res : ThinPointer (BasicProvenance Unit) × ConcurrentMemory (BasicMem T) =>
      res.2.active_accesses = shared.mem.active_accesses)
    (shared.mem.allocate kind size align).run _ (concurrentMemory_allocate_retSat_accesses T shared.mem kind size align) $$ Halloc
  iapply iwp_itree_mono $$ Hsat
  intro (ptr, mem')
  iintro ⟨%hacc, Hmem', ⟨%hp1, %hp2, %hp3, %hp4⟩, Hinfo, Halive, Hslice⟩
  isplitl [Hmem']; · iexact Hmem'
  isplitr; · ipureintro; exact ⟨hacc, hp1, hp2, hp3, hp4⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

private theorem size_fromBytes_ofNat (n : Nat) :
    Size.fromBytes (Int.ofNat n) = some ⟨n⟩ := by
  simp [Size.fromBytes]

private theorem specInt_inBounds_bringInBounds_unsigned (x : Int) (size : Size)
    (hpos : 0 < size.bytes) :
    SpecInt.inBounds (SpecInt.bringInBounds x .Unsigned size) .Unsigned size = true := by
  have hnz : size.isZero = false := by
    cases size with | mk r =>
    cases r with
    | zero => simp [Size.bytes] at hpos
    | succ n => simp [Size.isZero]
  simp only [SpecInt.inBounds, SpecInt.bringInBounds, hnz, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and, beq_iff_eq]
  exact (Int.emod_emod _ _).symm

private theorem encodePtr_eq_ret (T : Type) [Target T] {Prov : Type} (ptr : ThinPointer Prov)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ∃ bs : SpecList (AbstractByte Prov),
      encodePtr T ptr = .ret bs ∧ bs.length = (Target.ptrSize T).raw := by
  unfold encodePtr
  simp only [Endianness.encode, hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  cases Target.endianness T <;> simp [SpecList.mapWithIdx]

private theorem writeSubsliceAtIndexM_eq_ret {α : Type} (l src : SpecList α) (start : Size)
    (hle : start.raw + src.length ≤ l.length) :
    ∃ l' : SpecList α,
      SpecList.writeSubsliceAtIndexM l start.bytes src = .ret l' ∧ l'.length = l.length := by
  unfold SpecList.writeSubsliceAtIndexM
  have h0 : start.bytes ≥ 0 := by
    cases start with | mk r => simp [Size.bytes]
  have hto : start.bytes.toNat = start.raw := by
    cases start with | mk r => simp [Size.bytes]
  have he : start.bytes.toNat + src.length ≤ l.length := by simpa [hto] using hle
  simp only [Specr.assertM, h0, decide_true, ↓reduceIte, he]
  refine ⟨_, rfl, ?_⟩
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem forIn_except_unit_ok {α : Type} (xs : List α)
    (g : α → WfM Unit)
    (h : forIn xs PUnit.unit (fun x () => Except.bind (g x) (fun () => Except.pure (ForInStep.yield PUnit.unit))) = .ok ()) :
    ∀ x ∈ xs, g x = .ok () := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    rw [List.forIn_cons] at h
    cases hy : g y with
    | error msg => simp [hy, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hy, bind, Except.bind, Except.pure] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact ih h x hx

private theorem except_bind_ok {ε α β : Type} (x : Except ε α) (k : α → Except ε β) {b : β}
    (h : Except.bind x k = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => simp [Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ensureWfPure_ok (b : Bool) (msg : String)
    (h : ensureWfPure b msg = .ok ()) : b = true := by
  cases b <;> simp [ensureWfPure] at h ⊢

private theorem forIn_except_unit2_ok {α : Type} (xs : List α)
    (g1 g2 : α → WfM Unit)
    (h : forIn xs PUnit.unit (fun x () => Except.bind (g1 x) (fun () => Except.bind (g2 x) (fun () => Except.pure (ForInStep.yield PUnit.unit)))) = .ok ()) :
    ∀ x ∈ xs, g1 x = .ok () ∧ g2 x = .ok () := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    rw [List.forIn_cons] at h
    cases hy1 : g1 y with
    | error msg => simp [hy1, bind, Except.bind] at h
    | ok u1 =>
      cases u1
      cases hy2 : g2 y with
      | error msg => simp [hy1, hy2, bind, Except.bind] at h
      | ok u2 =>
        cases u2
        simp only [hy1, hy2, bind, Except.bind, Except.pure] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hy1, hy2⟩
        · exact ih h x hx

private theorem layout_eq_sized_zero_one {lay : LayoutStrategy}
    (h : (lay == LayoutStrategy.Sized Size.ZERO Align.ONE) = true) :
    lay = LayoutStrategy.Sized Size.ZERO Align.ONE := by
  cases lay with
  | Sized s a =>
    cases s with | mk r => cases a with | mk l =>
    have h' : (r == 0 && l == 0) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1, h'.2]; rfl
  | Slice _ _ => exact False.elim (Bool.false_ne_true h)
  | TraitObject _ => exact False.elim (Bool.false_ne_true h)
  | Tuple _ _ => exact False.elim (Bool.false_ne_true h)

private theorem checkWf_extract {T : Type} [Target T] {prog : Program}
    (hwf : prog.checkWf T = .ok ()) :
    ∃ start_fn ret_ty,
      prog.functions.get prog.start = some start_fn ∧
      start_fn.calling_convention = .C ∧
      start_fn.locals.get start_fn.ret = some ret_ty ∧
      ret_ty.layout? T = some (.Sized Size.ZERO Align.ONE) ∧
      start_fn.args = [] ∧
      (∀ gn g, (gn, g) ∈ prog.globals.entries →
        ∀ p ∈ g.relocations,
          p.1 + Target.ptrSize T ≤ ⟨g.bytes.length⟩ ∧
          ∃ tg, prog.globals.get p.2.name = some tg) := by
  unfold Program.checkWf at hwf
  simp only [bind, Pure.pure] at hwf
  rcases except_bind_ok _ _ hwf with ⟨_, _, hwf⟩
  rcases except_bind_ok _ _ hwf with ⟨_, _, hwf⟩
  cases hst : prog.functions.get prog.start with
  | none => simp [hst, throwWf] at hwf
  | some start_fn =>
    simp only [hst] at hwf
    rcases except_bind_ok _ _ hwf with ⟨_, hcc, hwf⟩
    cases hret : start_fn.locals.get start_fn.ret with
    | none => simp [hret, throwWf] at hwf
    | some ret_ty =>
      simp only [hret] at hwf
      cases hlay : ret_ty.layout? T with
      | none => simp [hlay, throwWf] at hwf
      | some lay =>
        simp only [hlay] at hwf
        rcases except_bind_ok _ _ hwf with ⟨_, hlay_eq, hwf⟩
        rcases except_bind_ok _ _ hwf with ⟨_, hargs, hwf⟩
        rcases except_bind_ok _ _ hwf with ⟨_, hglobals, _⟩
        refine ⟨start_fn, ret_ty, rfl, ?_, hret, ?_, ?_, ?_⟩
        · have hcc' := ensureWfPure_ok _ _ hcc
          cases hconv : start_fn.calling_convention
          · exact absurd (by simpa [hconv] using hcc') (by decide)
          · rfl
        · have heq := layout_eq_sized_zero_one (ensureWfPure_ok _ _ hlay_eq)
          subst heq; exact hlay
        · exact List.isEmpty_iff.mp (ensureWfPure_ok _ _ hargs)
        · intro gn g hg p hp
          have hg_ok := forIn_except_unit_ok prog.globals.entries _ hglobals (gn, g) hg
          dsimp only at hg_ok
          have hrel := forIn_except_unit2_ok g.relocations _ _ hg_ok p hp
          refine ⟨of_decide_eq_true (ensureWfPure_ok _ _ hrel.1), ?_⟩
          have hrel_ok := hrel.2
          unfold Relocation.checkWf at hrel_ok
          cases hget : prog.globals.get p.2.name with
          | none => simp [hget, throwWf] at hrel_ok
          | some tg => exact ⟨tg, rfl⟩

private theorem specMap_mem_of_get {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k : K} {v : V} (h : m.get k = some v) : (k, v) ∈ m.entries := by
  unfold SpecMap.get at h
  cases hfind : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | none => simp [hfind] at h
  | some p =>
    simp only [hfind] at h
    injection h with hpv
    have hmem := List.mem_of_find?_eq_some hfind
    have hcmp := List.find?_some hfind
    simp only [beq_iff_eq] at hcmp
    have heq := Std.LawfulEqOrd.eq_of_compare hcmp
    rcases p with ⟨ek, ev⟩
    dsimp only at hpv heq; subst heq hpv
    exact hmem

private theorem initGlobalBytes_loop_eq_ret (T : Type) [Target T]
    (hptr : 0 < (Target.ptrSize T).bytes)
    (gmap : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (totLen : Nat) (relocs : List (Offset × Relocation))
    (hrel : ∀ p ∈ relocs, p.1.raw + (Target.ptrSize T).raw ≤ totLen ∧ ∃ ptr, gmap.get p.2.name = some ptr)
    (bs₀ : SpecList (AbstractByte (BasicProvenance Unit))) (hlen : bs₀.length = totLen) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      forIn (m := PanicM) relocs bs₀ (fun (p : Offset × Relocation) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) => do
        let base ← gmap.indexAtM p.2.name
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← encodePtr T ptr
        let bytes' ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
        Pure.pure (ForInStep.yield bytes')) = ITree.ret bs ∧
      bs.length = totLen := by
  induction relocs generalizing bs₀ with
  | nil => exact ⟨bs₀, rfl, hlen⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, relocation⟩
    have hhd := hrel (i, relocation) (by simp)
    rcases hhd with ⟨hle, base, hget⟩
    have hidx : gmap.indexAtM relocation.name = ITree.ret base := by
      simp [SpecMap.indexAtM, hget, Option.unwrapM]
      rfl
    have hinb : SpecInt.inBounds (base.wrappingOffset T relocation.offset.bytes).addr .Unsigned (Target.ptrSize T) = true :=
      specInt_inBounds_bringInBounds_unsigned _ _ hptr
    rcases encodePtr_eq_ret T (base.wrappingOffset T relocation.offset.bytes) hinb with ⟨enc, henc, henclen⟩
    have hle' : i.raw + enc.length ≤ bs₀.length := by rw [henclen, hlen]; exact hle
    rcases writeSubsliceAtIndexM_eq_ret bs₀ enc i hle' with ⟨bs₁, hbs1, hlen1⟩
    have hstep :
        (forIn (m := PanicM) ((i, relocation) :: tl) bs₀ (fun (p : Offset × Relocation) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) => do
          let base ← gmap.indexAtM p.2.name
          let ptr := base.wrappingOffset T p.2.offset.bytes
          let encoded_ptr ← encodePtr T ptr
          let bytes' ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
          Pure.pure (ForInStep.yield bytes'))) =
        forIn (m := PanicM) tl bs₁ (fun (p : Offset × Relocation) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) => do
          let base ← gmap.indexAtM p.2.name
          let ptr := base.wrappingOffset T p.2.offset.bytes
          let encoded_ptr ← encodePtr T ptr
          let bytes' ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
          Pure.pure (ForInStep.yield bytes')) := by
      rw [List.forIn_cons]
      dsimp only [bind, ITree.bind, Pure.pure, ITree.pure]
      rw [hidx]; dsimp only [ITree.bind]
      rw [henc]; dsimp only [ITree.bind]
      rw [hbs1]; rfl
    rw [hstep]
    exact ih (fun p hp => hrel p (by simp [hp])) bs₁ (hlen1.trans hlen)

private theorem initGlobalBytes_eq_ret_of_complete (T : Type) [Target T]
    (hptr : 0 < (Target.ptrSize T).bytes)
    (gmap : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (g : Global)
    (hrel : ∀ p ∈ g.relocations, p.1 + Target.ptrSize T ≤ ⟨g.bytes.length⟩ ∧ ∃ ptr, gmap.get p.2.name = some ptr) :
    ∃ bs, initGlobalBytes T gmap g = ITree.ret bs ∧ bs.length = g.bytes.length := by
  unfold initGlobalBytes
  have hrel' : ∀ p ∈ g.relocations, p.1.raw + (Target.ptrSize T).raw ≤ g.bytes.length ∧ ∃ ptr, gmap.get p.2.name = some ptr := by
    intro p hp
    have h := hrel p hp
    exact ⟨h.1, h.2⟩
  let bs₀ : SpecList (AbstractByte (BasicProvenance Unit)) := g.bytes.map fun b =>
    match b with | some x => .Init x none | none => .Uninit
  have hlen0 : bs₀.length = g.bytes.length := by simp [bs₀]
  rcases initGlobalBytes_loop_eq_ret T hptr gmap g.bytes.length g.relocations hrel' bs₀ hlen0 with ⟨bs, hbs, hlen⟩
  refine ⟨bs, ?_, hlen⟩
  dsimp only [bind, ITree.bind, Pure.pure, ITree.pure]
  have hbody :
      forIn g.relocations bs₀ (fun x __s =>
        (gmap.indexAtM x.snd.name).bind fun base =>
          ITree.bind (encodePtr T (ThinPointer.wrappingOffset T base (Size.bytes x.snd.offset))) fun encoded_ptr =>
            (__s.writeSubsliceAtIndexM (Size.bytes x.fst) encoded_ptr).bind fun __x =>
              ITree.ret (ForInStep.yield __x)) = ITree.ret bs := hbs
  change ITree.bind (forIn g.relocations bs₀ _) _ = ITree.ret bs
  rw [hbody]; rfl

private theorem listSep_pure_all {GF : BundledGFunctors} {α : Type}
    (P : α → IProp GF) (Q : α → Prop) (xs : List α)
    (h : ∀ x ∈ xs, P x ⊢ iprop(⌜Q x⌝ ∗ P x)) :
    listSep P xs ⊢ iprop(⌜∀ x ∈ xs, Q x⌝ ∗ listSep P xs) := by
  induction xs with
  | nil =>
    dsimp only [listSep]
    iintro Hemp
    isplitr
    · ipureintro; intro x hx; simp at hx
    · iexact Hemp
  | cons y ys ih =>
    dsimp only [listSep]
    iintro ⟨Hy, Hys⟩
    ihave ⟨%hqy, Hy'⟩ := h y (by simp) $$ Hy
    ihave ⟨%hqys, Hys'⟩ := ih (fun z hz => h z (by simp [hz])) $$ Hys
    isplitr
    · ipureintro; intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hqy
      · exact hqys z hz
    · isplitl [Hy']; iexact Hy'; iexact Hys'

private def globalAllocStub (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (gmap : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (entry : GlobalName × Global) : IProp GF :=
  iprop(∃ ptr id,
    ⌜gmap.get entry.1 = some ptr ∧
      ptr.provenance = some (id, ()) ∧
      0 < ptr.addr ∧
      entry.2.align.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + entry.2.bytes.length) .Unsigned (Target.ptrSize T) = true⌝ ∗
    alloc_info (T := T) id .Global ptr.addr ⟨entry.2.bytes.length⟩ entry.2.align ∗
    alloc_alive (T := T) id .Global ⟨entry.2.bytes.length⟩ (.own 1) ∗
    alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate entry.2.bytes.length .Uninit))

private theorem globalAllocStub_insert_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (gmap : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    {gn : GlobalName} (alloc : ThinPointer (BasicProvenance Unit))
    {entry : GlobalName × Global} (hne : entry.1 ≠ gn) :
    globalAllocStub T (GF := GF) gmap entry ⊢
      globalAllocStub T (GF := GF) (gmap.insertOnly gn alloc) entry := by
  unfold globalAllocStub
  iintro ⟨%ptr, %id, ⟨%hget, %hp⟩, Hinfo, Halive, Hslice⟩
  iexists ptr; iexists id
  isplitr
  · ipureintro
    refine ⟨?_, hp⟩
    rw [specMap_get_insertOnly_ne gmap hne.symm alloc]
    exact hget
  · isplitl [Hinfo]; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hslice

private theorem iwp_alloc_globals (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (prog : Program) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ∀ p ∈ prog.globals.entries, Target.validSize T ⟨p.2.bytes.length⟩ = true)
    (huniq : mapEntriesUnique prog.globals.entries = true) :
    basicMemInterp T ⟨ConcurrentMemory.new (), IntPtrCast.new⟩ ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (forIn prog.globals.entries (ConcurrentMemory.new (), (SpecMap.empty : SpecMap GlobalName (ThinPointer (BasicProvenance Unit))))
          (fun (x : GlobalName × Global) (s : ConcurrentMemory (BasicMem T) × SpecMap GlobalName (ThinPointer (BasicProvenance Unit))) => do
            let size ← liftM ((Size.fromBytes (SpecList.len x.2.bytes)).unwrapM
              "Machine.new: negative global bytes length")
            let (alloc, mem') ← s.1.allocate .Global size x.2.align
            Pure.pure (ForInStep.yield (mem', s.2.insertOnly x.1 alloc)))).run
        (fun (mem1, global_ptrs) =>
          iprop(basicMemInterp T ⟨mem1, IntPtrCast.new⟩ ∗ ⌜mem1.active_accesses = []⌝ ∗
            listSep (globalAllocStub T global_ptrs) prog.globals.entries)) := by
  let stepFn : GlobalName × Global →
      ConcurrentMemory (BasicMem T) × SpecMap GlobalName (ThinPointer (BasicProvenance Unit)) →
      NdResultM (BasicProvenance Unit) (ForInStep (ConcurrentMemory (BasicMem T) × SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))) :=
    fun x s => do
      let size ← liftM ((Size.fromBytes (SpecList.len x.2.bytes)).unwrapM
        "Machine.new: negative global bytes length")
      let (alloc, mem') ← s.1.allocate .Global size x.2.align
      Pure.pure (ForInStep.yield (mem', s.2.insertOnly x.1 alloc))
  let Inv : List (GlobalName × Global) → ConcurrentMemory (BasicMem T) × SpecMap GlobalName (ThinPointer (BasicProvenance Unit)) → IProp GF :=
    fun pref (mem, gmap) =>
      iprop(basicMemInterp T ⟨mem, IntPtrCast.new⟩ ∗ ⌜mem.active_accesses = []⌝ ∗
        listSep (globalAllocStub T gmap) pref)
  iintro Hmem
  iapply (iwp_forIn_list_step (hlc := hlc) (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost stepFn
    prog.globals.entries Inv ?_ prog.globals.entries [] rfl
    (ConcurrentMemory.new (), SpecMap.empty)
    (fun s => iprop(basicMemInterp T ⟨s.1, IntPtrCast.new⟩ ∗ ⌜s.1.active_accesses = []⌝ ∗
      listSep (globalAllocStub T s.2) prog.globals.entries))
    (fun s => .rfl))
  · intro pref ⟨gn, g⟩ suff ⟨mem, gmap⟩ horig
    dsimp only [Inv, stepFn]
    have hsz : Target.validSize T ⟨g.bytes.length⟩ = true :=
      hvalid (gn, g) (horig ▸ by simp)
    have hlen : SpecList.len g.bytes = Int.ofNat g.bytes.length := rfl
    have hfrom : (liftM ((Size.fromBytes (SpecList.len g.bytes)).unwrapM
        "Machine.new: negative global bytes length") :
        NdResultM (BasicProvenance Unit) Size) = Pure.pure ⟨g.bytes.length⟩ := by
      rw [hlen, size_fromBytes_ofNat]; rfl
    have hstep_eq :
        (do
          let size ← liftM ((Size.fromBytes (SpecList.len g.bytes)).unwrapM
            "Machine.new: negative global bytes length")
          let (alloc, mem') ← mem.allocate .Global size g.align
          Pure.pure (ForInStep.yield (mem', gmap.insertOnly gn alloc)) :
          NdResultM (BasicProvenance Unit) (ForInStep (ConcurrentMemory (BasicMem T) × SpecMap GlobalName (ThinPointer (BasicProvenance Unit))))).run =
        (mem.allocate .Global ⟨g.bytes.length⟩ g.align >>= fun res =>
          Pure.pure (ForInStep.yield (res.2, gmap.insertOnly gn res.1))).run := by
      dsimp only [stepFn]; rw [hfrom]; rfl
    iintro ⟨Hmem', %hacc, Hpref⟩
    rw [hstep_eq]
    ihave Halloc := iwp_basicMem_allocate_init_accesses T ⟨mem, IntPtrCast.new⟩ .Global
      ⟨g.bytes.length⟩ g.align TermPost hsz $$ Hmem'
    iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (mem.allocate .Global ⟨g.bytes.length⟩ g.align))
    ihave Hw := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (mem.allocate .Global ⟨g.bytes.length⟩ g.align).run _ (listSep (globalAllocStub T gmap) pref) $$ Hpref Halloc
    iapply iwp_itree_mono $$ Hw
    intro (alloc, mem')
    iintro ⟨⟨Hmem'', %hacc', Hinfo, Halive, Hslice⟩, Hpref'⟩
    dsimp only [iwp_itree, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
    imodintro
    isplitl [Hmem'']; · iexact Hmem''
    isplitr; · ipureintro; exact hacc'.1.trans hacc
    iapply (listSep_app (globalAllocStub T (gmap.insertOnly gn alloc)) pref [(gn, g)]).2
    isplitl [Hpref']
    · iapply listSep_mono_mem
      · intro q hq
        have hcmp := mapEntriesUnique_head_ne (horig ▸ huniq) q hq
        have hne : q.1 ≠ gn := fun heq => hcmp (by rw [heq]; exact Std.ReflCmp.compare_self)
        exact globalAllocStub_insert_mono T gmap alloc hne
      · iexact Hpref'
    · dsimp only [listSep]
      isplitl [Hinfo Halive Hslice]
      · unfold globalAllocStub
        iexists alloc; iexists ⟨mem.memory.allocations.length⟩
        isplitr
        · ipureintro
          refine ⟨specMap_get_insertOnly_self gmap gn alloc, hacc'.2.1, hacc'.2.2.1, hacc'.2.2.2.1, ?_⟩
          simpa [Size.bytes] using hacc'.2.2.2.2
        · isplitl [Hinfo]; · iexact Hinfo
          isplitl [Halive]; · iexact Halive
          dsimp only [Size.bytesNat]; iexact Hslice
      · ipureintro; trivial
  · dsimp only [Inv, listSep]
    isplitl [Hmem]; · iexact Hmem
    isplitr; · ipureintro; rfl
    ipureintro; trivial

private theorem nd_initGlobalBytes_loop_eq_ret (T : Type) [Target T]
    (hptr : 0 < (Target.ptrSize T).bytes)
    (gmap : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (totLen : Nat) (relocs : List (Offset × Relocation))
    (hrel : ∀ p ∈ relocs, p.1.raw + (Target.ptrSize T).raw ≤ totLen ∧ ∃ ptr, gmap.get p.2.name = some ptr)
    (bs₀ : SpecList (AbstractByte (BasicProvenance Unit))) (hlen : bs₀.length = totLen) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      forIn (m := PanicM) relocs bs₀ (fun (p : Offset × Relocation) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) => do
        let base ← gmap.indexAtM p.2.name
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← encodePtr T ptr
        let bytes' ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
        Pure.pure (ForInStep.yield bytes')) = ITree.ret bs ∧
      forIn (m := NdResultM (BasicProvenance Unit)) relocs bs₀
        (fun (p : Offset × Relocation) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) => do
          let base ← liftM (gmap.indexAtM p.2.name)
          let ptr := base.wrappingOffset T p.2.offset.bytes
          let encoded_ptr ← liftM (encodePtr T ptr)
          let bytes' ← liftM (SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr)
          Pure.pure (ForInStep.yield bytes')) = Pure.pure bs ∧
      bs.length = totLen := by
  induction relocs generalizing bs₀ with
  | nil => exact ⟨bs₀, rfl, rfl, hlen⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, relocation⟩
    rcases hrel (i, relocation) (by simp) with ⟨hle, base, hget⟩
    have hidx : gmap.indexAtM relocation.name = ITree.ret base := by
      simp [SpecMap.indexAtM, hget, Option.unwrapM]; rfl
    have hidx_nd : (liftM (gmap.indexAtM relocation.name) : NdResultM (BasicProvenance Unit) _) = Pure.pure base := by
      rw [hidx]; rfl
    have hinb : SpecInt.inBounds (base.wrappingOffset T relocation.offset.bytes).addr .Unsigned (Target.ptrSize T) = true :=
      specInt_inBounds_bringInBounds_unsigned _ _ hptr
    rcases encodePtr_eq_ret T (base.wrappingOffset T relocation.offset.bytes) hinb with ⟨enc, henc, henclen⟩
    have henc_nd : (liftM (encodePtr T (base.wrappingOffset T relocation.offset.bytes)) : NdResultM (BasicProvenance Unit) _) = Pure.pure enc := by
      rw [henc]; rfl
    have hle' : i.raw + enc.length ≤ bs₀.length := by rw [henclen, hlen]; exact hle
    rcases writeSubsliceAtIndexM_eq_ret bs₀ enc i hle' with ⟨bs₁, hbs1, hlen1⟩
    have hbs1_nd : (liftM (SpecList.writeSubsliceAtIndexM bs₀ i.bytes enc) : NdResultM (BasicProvenance Unit) _) = Pure.pure bs₁ := by
      rw [hbs1]; rfl
    rcases ih (fun p hp => hrel p (by simp [hp])) bs₁ (hlen1.trans hlen) with ⟨bs, h1, h2, h3⟩
    refine ⟨bs, ?_, ?_, h3⟩
    · rw [List.forIn_cons]
      dsimp only [bind, ITree.bind, Pure.pure, ITree.pure]
      rw [hidx]; dsimp only [ITree.bind]
      rw [henc]; dsimp only [ITree.bind]
      rw [hbs1]; exact h1
    · rw [List.forIn_cons]
      dsimp only [bind, ExceptT.bind, Pure.pure, ExceptT.pure, ITree.pure, ExceptT.mk, ExceptT.run]
      rw [hidx_nd]
      dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure, ITree.pure, ITree.bind, ExceptT.mk]
      rw [henc_nd]
      dsimp only [ExceptT.bindCont, Pure.pure, ExceptT.pure, ITree.pure, ITree.bind, ExceptT.mk]
      rw [hbs1_nd]; exact h2

private theorem nd_initGlobalBytes_eq_ret (T : Type) [Target T]
    (hptr : 0 < (Target.ptrSize T).bytes)
    (gmap : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (g : Global)
    (hrel : ∀ p ∈ g.relocations, p.1 + Target.ptrSize T ≤ ⟨g.bytes.length⟩ ∧ ∃ ptr, gmap.get p.2.name = some ptr) :
    ∃ bs,
      initGlobalBytes T gmap g = ITree.ret bs ∧
      (let bytes₀ : SpecList (AbstractByte (BasicProvenance Unit)) := g.bytes.map fun b =>
         match b with | some x => .Init x none | none => .Uninit
       forIn (m := NdResultM (BasicProvenance Unit)) g.relocations bytes₀
         (fun (p : Offset × Relocation) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) => do
           let base ← liftM (gmap.indexAtM p.2.name)
           let ptr := base.wrappingOffset T p.2.offset.bytes
           let encoded_ptr ← liftM (encodePtr T ptr)
           let bytes' ← liftM (SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr)
           Pure.pure (ForInStep.yield bytes'))) = Pure.pure bs ∧
      bs.length = g.bytes.length := by
  have hrel' : ∀ p ∈ g.relocations, p.1.raw + (Target.ptrSize T).raw ≤ g.bytes.length ∧ ∃ ptr, gmap.get p.2.name = some ptr :=
    fun p hp => hrel p hp
  let bs₀ : SpecList (AbstractByte (BasicProvenance Unit)) := g.bytes.map fun b =>
    match b with | some x => .Init x none | none => .Uninit
  have hlen0 : bs₀.length = g.bytes.length := by simp [bs₀]
  rcases nd_initGlobalBytes_loop_eq_ret T hptr gmap g.bytes.length g.relocations hrel' bs₀ hlen0 with ⟨bs, h1, h2, h3⟩
  refine ⟨bs, ?_, h2, h3⟩
  unfold initGlobalBytes
  dsimp only [bind, ITree.bind, Pure.pure, ITree.pure]
  have hbody :
      forIn g.relocations bs₀ (fun x __s =>
        (gmap.indexAtM x.snd.name).bind fun base =>
          ITree.bind (encodePtr T (ThinPointer.wrappingOffset T base (Size.bytes x.snd.offset))) fun encoded_ptr =>
            (__s.writeSubsliceAtIndexM (Size.bytes x.fst) encoded_ptr).bind fun __x =>
              ITree.ret (ForInStep.yield __x)) = ITree.ret bs := h1
  change ITree.bind (forIn g.relocations bs₀ _) _ = ITree.ret bs
  rw [hbody]; rfl

private theorem global_init_res_congr_map (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {env₁ env₂ : GlobalEnv (BasicMem T)} (h : env₁.global_ptrs = env₂.global_ptrs) (entry : GlobalName × Global) :
    global_init_res T (GF := GF) env₁ entry = global_init_res T (GF := GF) env₂ entry := by
  simp only [global_init_res, h]

private theorem iwp_fill_globals (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (prog : Program) (stdout stderr : DynWrite) (TermPost : TerminationInfo → IProp GF)
    (hptr : 0 < (Target.ptrSize T).bytes)
    (hrelAll : ∀ gn g, (gn, g) ∈ prog.globals.entries →
      ∀ p ∈ g.relocations, p.1 + Target.ptrSize T ≤ ⟨g.bytes.length⟩ ∧ ∃ tg, prog.globals.get p.2.name = some tg)
    (global_ptrs : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (mem1 : ConcurrentMemory (BasicMem T)) :
    let env0 : GlobalEnv (BasicMem T) :=
      { prog := prog, global_ptrs := global_ptrs, fn_ptrs := SpecMap.empty,
        vtable_ptrs := SpecMap.empty, stdout := stdout, stderr := stderr }
    iprop(basicMemInterp T ⟨mem1, IntPtrCast.new⟩ ∗ ⌜mem1.active_accesses = []⌝ ∗
      listSep (globalAllocStub T global_ptrs) prog.globals.entries) ⊢
      iwp_itree (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
        (forIn (m := NdResultM (BasicProvenance Unit)) prog.globals.entries mem1
          (fun (x : GlobalName × Global) (mem : ConcurrentMemory (BasicMem T)) => do
            let bytes₀ : SpecList (AbstractByte (BasicProvenance Unit)) := x.2.bytes.map fun b =>
              match b with | some v => .Init v none | none => .Uninit
            let bytes ← forIn x.2.relocations bytes₀ (fun (p : Offset × Relocation) bytes => do
              let base ← liftM (global_ptrs.indexAtM p.2.name)
              let ptr := base.wrappingOffset T p.2.offset.bytes
              let encoded_ptr ← liftM (encodePtr T ptr)
              let bytes' ← liftM (SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr)
              Pure.pure (ForInStep.yield bytes'))
            let gptr ← liftM (global_ptrs.indexAtM x.1)
            let mem' ← liftM (ResultPanicM.unwrapM (mem.store gptr bytes x.2.align .None))
            Pure.pure (ForInStep.yield mem'))).run
        (fun mem2 => iprop(basicMemInterp T ⟨mem2, IntPtrCast.new⟩ ∗
          ⌜mem2.active_accesses = []⌝ ∗
          listSep (global_init_res T env0) prog.globals.entries)) := by
  intro env0
  iintro ⟨Hmem1, %hacc1, Hstubs⟩
  ihave ⟨%hgcomplete, Hstubs'⟩ := listSep_pure_all (globalAllocStub T global_ptrs)
    (fun p => ∃ ptr, global_ptrs.get p.1 = some ptr) prog.globals.entries
    (fun p _ => by
      unfold globalAllocStub
      iintro ⟨%ptr, %id, ⟨%hget, %hp⟩, Hrest⟩
      isplitr
      · ipureintro; exact ⟨ptr, hget⟩
      · iexists ptr; iexists id; isplitr; { ipureintro; exact ⟨hget, hp⟩ }; iexact Hrest) $$ Hstubs
  have hcomplete : ∀ gn g, (gn, g) ∈ prog.globals.entries → ∃ ptr, global_ptrs.get gn = some ptr :=
    fun gn g hg => hgcomplete (gn, g) hg
  have hrelGmap : ∀ gn g, (gn, g) ∈ prog.globals.entries →
      ∀ p ∈ g.relocations, p.1 + Target.ptrSize T ≤ ⟨g.bytes.length⟩ ∧ ∃ ptr, global_ptrs.get p.2.name = some ptr := by
    intro gn g hg p hp
    rcases hrelAll gn g hg p hp with ⟨hle, tg, htg⟩
    have htmem := specMap_mem_of_get prog.globals htg
    exact ⟨hle, hcomplete p.2.name tg htmem⟩
  let stepFn : GlobalName × Global → ConcurrentMemory (BasicMem T) →
      NdResultM (BasicProvenance Unit) (ForInStep (ConcurrentMemory (BasicMem T))) :=
    fun x mem => do
      let bytes₀ : SpecList (AbstractByte (BasicProvenance Unit)) := x.2.bytes.map fun b =>
        match b with | some v => .Init v none | none => .Uninit
      let bytes ← forIn x.2.relocations bytes₀ (fun (p : Offset × Relocation) bytes => do
        let base ← liftM (global_ptrs.indexAtM p.2.name)
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← liftM (encodePtr T ptr)
        let bytes' ← liftM (SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr)
        Pure.pure (ForInStep.yield bytes'))
      let gptr ← liftM (global_ptrs.indexAtM x.1)
      let mem' ← liftM (ResultPanicM.unwrapM (mem.store gptr bytes x.2.align .None))
      Pure.pure (ForInStep.yield mem')
  let Inv : List (GlobalName × Global) → ConcurrentMemory (BasicMem T) → IProp GF :=
    fun pref mem => iprop(∃ suff, ⌜pref ++ suff = prog.globals.entries⌝ ∗
      basicMemInterp T ⟨mem, IntPtrCast.new⟩ ∗ ⌜mem.active_accesses = []⌝ ∗
      listSep (global_init_res T env0) pref ∗ listSep (globalAllocStub T global_ptrs) suff)
  iapply (iwp_forIn_list_step (hlc := hlc) (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost stepFn
    prog.globals.entries Inv ?_ prog.globals.entries [] rfl mem1 _ (fun mem2 => by
      iintro ⟨%suff, _, Hmem2, %hacc2, Hres, _⟩
      isplitl [Hmem2]; · iexact Hmem2
      isplitr; · ipureintro; exact hacc2
      iexact Hres))
  · intro pref ⟨gn, g⟩ suff mem horig
    iintro ⟨%suff1, %hcat, Hmem, %hacc, Hpref, Hsuff⟩
    have hsuff_eq : suff1 = (gn, g) :: suff := List.append_cancel_left (hcat.trans horig.symm)
    subst hsuff_eq
    irevert Hsuff
    dsimp only [listSep, globalAllocStub]
    iintro ⟨⟨%gptr, %id, ⟨%hgget, %hprov, %hpos, %hal, %hinb⟩, #Hinfo, Halive, Hslice⟩, Hsuff'⟩
    rcases nd_initGlobalBytes_eq_ret T hptr global_ptrs g (hrelGmap gn g (horig ▸ by simp)) with
      ⟨bs, hbs_init, hbs_nd, hbs_len⟩
    have hidx_gptr : (liftM (global_ptrs.indexAtM gn) : NdResultM (BasicProvenance Unit) _) = Pure.pure gptr := by
      simp [SpecMap.indexAtM, hgget, Option.unwrapM]; rfl
    have hstep_eq : (stepFn (gn, g) mem).run =
        ((liftM (ResultPanicM.unwrapM (mem.store gptr bs g.align .None)) :
            NdResultM (BasicProvenance Unit) (ConcurrentMemory (BasicMem T))) >>= fun mem' =>
          Pure.pure (ForInStep.yield mem')).run := by
      dsimp only [stepFn]
      rw [hbs_nd]
      dsimp only [bind, ExceptT.bind, Pure.pure, ExceptT.pure]
      rw [hidx_gptr]; rfl
    rw [hstep_eq]
    iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (liftM (ResultPanicM.unwrapM (mem.store gptr bs g.align .None))))
    ihave Hstore0 := iwp_basicMem_storeUnwrap_init T ⟨mem, IntPtrCast.new⟩ gptr bs g.align .None
      TermPost (fun mem' => iprop(basicMemInterp T ⟨mem', IntPtrCast.new⟩ ∗
        (alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs))) $$ Hmem
    have hspec : iprop(alloc_info (T := T) (GF := GF) id .Global gptr.addr ⟨g.bytes.length⟩ g.align ∗
        alloc_slice_pts (T := T) (GF := GF) id ⟨0⟩ (.own 1) (List.replicate g.bytes.length .Uninit)) ⊢
        basicMem_store_spec T (GF := GF) gptr bs g.align (fun () => iprop(∀ mem',
          basicMemInterp (GF := GF) T ⟨mem', IntPtrCast.new⟩ -∗
          iprop(basicMemInterp (GF := GF) T ⟨mem', IntPtrCast.new⟩ ∗ alloc_slice_pts (T := T) (GF := GF) id ⟨0⟩ (.own 1) bs))) := by
      iintro ⟨#Hinfo0, Hsl⟩
      unfold basicMem_store_spec
      isplitr; · ipureintro; exact hal
      by_cases hbs : bs = []
      · ileft
        isplitr; · ipureintro; exact hbs
        have hlen0 : g.bytes.length = 0 := by rw [← hbs_len, hbs]; rfl
        have hsl_eq : List.replicate g.bytes.length (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit)) = bs := by
          rw [hlen0, hbs]; rfl
        rw [hsl_eq]
        iintro %mem' Hmem'
        isplitl [Hmem']; · iexact Hmem'
        iexact Hsl
      · iright
        isplitr; · ipureintro; exact hbs
        iexists id; iexists .Global; iexists gptr.addr; iexists ⟨g.bytes.length⟩
        iexists g.align; iexists ⟨0⟩; iexists (List.replicate g.bytes.length .Uninit)
        isplitr
        · ipureintro
          refine ⟨hprov, ?_, ?_⟩
          · simp [Size.bytes]
          · simp [hbs_len]
        · isplitr; · iexact Hinfo0
          isplitl [Hsl]; · iexact Hsl
          iintro Hsl' %mem' Hmem'
          isplitl [Hmem']; · iexact Hmem'
          iexact Hsl'
    ihave Hspec := hspec $$ [Hslice]
    · isplitr; · iexact Hinfo
      iexact Hslice
    ihave Hstore := Hstore0 $$ Hspec
    ihave HstoreSat := iwp_itree_ret_sat (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (fun mem' : ConcurrentMemory (BasicMem T) => mem'.active_accesses = mem.active_accesses)
      _ _ (concurrentMemory_store_unwrap_retSat_active T mem gptr bs g.align .None) $$ Hstore
    ihave Hfr := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (liftM (ResultPanicM.unwrapM (mem.store gptr bs g.align .None)) :
        NdResultM (BasicProvenance Unit) (ConcurrentMemory (BasicMem T))).run _
      (iprop(listSep (global_init_res T env0) pref ∗ listSep (globalAllocStub T global_ptrs) suff ∗
        alloc_info (T := T) id .Global gptr.addr ⟨g.bytes.length⟩ g.align ∗
        alloc_alive (T := T) id .Global ⟨g.bytes.length⟩ (.own 1))) $$ [Hpref Hsuff' Halive] HstoreSat
    · isplitl [Hpref]; · iexact Hpref
      isplitl [Hsuff']; · iexact Hsuff'
      isplitr; · iexact Hinfo
      iexact Halive
    iapply iwp_itree_mono $$ Hfr
    intro mem'
    iintro ⟨⟨%hacc', Hmem', Hsl'⟩, Hpref', Hsuff'', #Hinfo', Halive'⟩
    dsimp only [iwp_itree, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
    imodintro
    iexists suff
    isplitr; · ipureintro; simpa [List.append_assoc] using horig
    isplitl [Hmem']; · iexact Hmem'
    isplitr
    · ipureintro; exact hacc'.trans hacc
    · isplitl [Hpref' Halive' Hsl']
      · iapply (listSep_app (global_init_res T env0) pref [(gn, g)]).2
        isplitl [Hpref']; · iexact Hpref'
        dsimp only [listSep]
        isplitl [Halive' Hsl']
        · unfold global_init_res
          iexists gptr; iexists id; iexists bs
          isplitr
          · ipureintro; exact ⟨hgget, hprov, hpos, hal, hinb, hbs_init⟩
          · isplitr; · iexact Hinfo'
            isplitl [Halive']; · iexact Halive'
            iexact Hsl'
        · ipureintro; trivial
      · iexact Hsuff''
  · iexists prog.globals.entries
    isplitr; · ipureintro; rfl
    isplitl [Hmem1]; · iexact Hmem1
    isplitr; · ipureintro; exact hacc1
    dsimp only [listSep]
    isplitr; · ipureintro; trivial
    iexact Hstubs'

private def zeroAllocStub (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {K V : Type} [Ord K] (kind : AllocationKind) (kmap : SpecMap K (ThinPointer (BasicProvenance Unit)))
    (entry : K × V) : IProp GF :=
  iprop(∃ ptr id,
    ⌜kmap.get entry.1 = some ptr ∧ ptr.provenance = some (id, ()) ∧ 0 < ptr.addr⌝ ∗
    alloc_info (T := T) id kind ptr.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := T) id kind Size.ZERO (.own 1))

private theorem zeroAllocStub_insert_mono (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (kind : AllocationKind) (kmap : SpecMap K (ThinPointer (BasicProvenance Unit)))
    {k : K} (alloc : ThinPointer (BasicProvenance Unit)) {entry : K × V} (hne : entry.1 ≠ k) :
    zeroAllocStub T (GF := GF) kind kmap entry ⊢
      zeroAllocStub T (GF := GF) kind (kmap.insertOnly k alloc) entry := by
  unfold zeroAllocStub
  iintro ⟨%ptr, %id, ⟨%hget, %hp⟩, Hinfo, Halive⟩
  iexists ptr; iexists id
  isplitr
  · ipureintro; refine ⟨?_, hp⟩; rw [specMap_get_insertOnly_ne kmap hne.symm alloc]; exact hget
  · isplitl [Hinfo]; · iexact Hinfo
    iexact Halive

private theorem iwp_alloc_zero_map (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (kind : AllocationKind) (entries : List (K × V))
    (TermPost : TerminationInfo → IProp GF)
    (hsz0 : Target.validSize T Size.ZERO = true)
    (huniq : mapEntriesUnique entries = true)
    (mem₀ : ConcurrentMemory (BasicMem T)) :
    basicMemInterp T ⟨mem₀, IntPtrCast.new⟩ ⊢
      iwp_itree (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
        (forIn (m := NdResultM (BasicProvenance Unit)) entries
          (mem₀, (SpecMap.empty : SpecMap K (ThinPointer (BasicProvenance Unit))))
          (fun (x : K × V) (s : ConcurrentMemory (BasicMem T) × SpecMap K (ThinPointer (BasicProvenance Unit))) => do
            let (alloc, mem') ← s.1.allocate kind Size.ZERO Align.ONE
            Pure.pure (ForInStep.yield (mem', s.2.insertOnly x.1 alloc)))).run
        (fun (mem', kmap) => iprop(basicMemInterp T ⟨mem', IntPtrCast.new⟩ ∗
          ⌜mem'.active_accesses = mem₀.active_accesses ∧
            ∀ a b, (a, b) ∈ kmap.entries → kmap.get a = some b ∧ ∃ v0, (a, v0) ∈ entries⌝ ∗
          listSep (zeroAllocStub T kind kmap) entries)) := by
  let stepFn : K × V → ConcurrentMemory (BasicMem T) × SpecMap K (ThinPointer (BasicProvenance Unit)) →
      NdResultM (BasicProvenance Unit) (ForInStep (ConcurrentMemory (BasicMem T) × SpecMap K (ThinPointer (BasicProvenance Unit)))) :=
    fun x s => do
      let (alloc, mem') ← s.1.allocate kind Size.ZERO Align.ONE
      Pure.pure (ForInStep.yield (mem', s.2.insertOnly x.1 alloc))
  let Inv : List (K × V) → ConcurrentMemory (BasicMem T) × SpecMap K (ThinPointer (BasicProvenance Unit)) → IProp GF :=
    fun pref (mem, kmap) => iprop(basicMemInterp T ⟨mem, IntPtrCast.new⟩ ∗
      ⌜mem.active_accesses = mem₀.active_accesses ∧
        ∀ a b, (a, b) ∈ kmap.entries → kmap.get a = some b ∧ ∃ v0, (a, v0) ∈ pref⌝ ∗
      listSep (zeroAllocStub T kind kmap) pref)
  iintro Hmem0
  iapply (iwp_forIn_list_step (hlc := hlc) (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost stepFn
    entries Inv ?_ entries [] rfl (mem₀, SpecMap.empty) _ (fun s => .rfl))
  · intro pref ⟨k, v⟩ suff ⟨mem, kmap⟩ horig
    iintro ⟨Hmem, ⟨%hacc, %hdom⟩, Hpref⟩
    ihave Halloc := iwp_basicMem_allocate_init_accesses T ⟨mem, IntPtrCast.new⟩ kind
      Size.ZERO Align.ONE TermPost hsz0 $$ Hmem
    iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (mem.allocate kind Size.ZERO Align.ONE))
    ihave Hw := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
      (mem.allocate kind Size.ZERO Align.ONE).run _ (listSep (zeroAllocStub T kind kmap) pref) $$ Hpref Halloc
    iapply iwp_itree_mono $$ Hw
    intro (alloc, mem')
    iintro ⟨⟨Hmem', %hacc', Hinfo, Halive, _⟩, Hpref'⟩
    dsimp only [iwp_itree, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
    imodintro
    isplitl [Hmem']; · iexact Hmem'
    isplitr
    · ipureintro
      refine ⟨hacc'.1.trans hacc, fun a b hab => ?_⟩
      rcases specMap_mem_insertOnly_entries kmap k alloc a b hab with ⟨rfl, rfl⟩ | hprev
      · exact ⟨specMap_get_insertOnly_self kmap a b, v, by simp⟩
      · rcases hdom a b hprev with ⟨hget, v0, hv0⟩
        have hcmp := mapEntriesUnique_head_ne (horig ▸ huniq) (a, v0) hv0
        have hne : a ≠ k := fun heq => hcmp (by rw [heq]; exact Std.ReflCmp.compare_self)
        exact ⟨by rw [specMap_get_insertOnly_ne kmap hne.symm alloc]; exact hget, v0, by simp [hv0]⟩
    iapply (listSep_app (zeroAllocStub T kind (kmap.insertOnly k alloc)) pref [(k, v)]).2
    isplitl [Hpref']
    · iapply listSep_mono_mem
      · intro q hq
        have hcmp := mapEntriesUnique_head_ne (horig ▸ huniq) q hq
        have hne : q.1 ≠ k := fun heq => hcmp (by rw [heq]; exact Std.ReflCmp.compare_self)
        exact zeroAllocStub_insert_mono T kind kmap alloc hne
      · iexact Hpref'
    · dsimp only [listSep]
      isplitl [Hinfo Halive]
      · unfold zeroAllocStub
        iexists alloc; iexists ⟨mem.memory.allocations.length⟩
        isplitr; · ipureintro; exact ⟨specMap_get_insertOnly_self kmap k alloc, hacc'.2.1, hacc'.2.2.1⟩
        isplitl [Hinfo]; · iexact Hinfo
        iexact Halive
      · ipureintro; trivial
  · dsimp only [Inv, listSep]
    isplitl [Hmem0]; · iexact Hmem0
    isplitr; · ipureintro; exact ⟨rfl, fun a b h => nomatch h⟩
    ipureintro; trivial

private theorem iwp_newThread_start (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (m4 : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
    (TermPost : TerminationInfo → IProp GF)
    (hsz0 : Target.validSize T Size.ZERO = true)
    (hm4_threads : m4.threads = [])
    (hm4_pending : m4.pending = [])
    (hcc : start_fn.calling_convention = .C)
    (hret_loc : start_fn.locals.get start_fn.ret = some ret_ty)
    (hret_lay : ret_ty.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hargs : start_fn.args = [])
    (hcompat : checkAbiCompatibility unitTy ret_ty = .ret true) :
    basicMemInterp T ⟨m4.mem, IntPtrCast.new⟩ ⊢
      iwp_itree (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
        (m4.newThread start_fn []).run
        (fun (_, m₀) => iprop(∃ t₀ retPtr retId,
          ⌜m₀ = { m4 with mem := m₀.mem, threads := [t₀], pending := [none] } ∧
            m₀.mem.active_accesses = m4.mem.active_accesses ∧
            t₀ = {
              stack := [{
                func := start_fn
                locals := SpecMap.empty.insertOnly start_fn.ret retPtr
                stack_pop_action := .BottomOfStack
                next_block := start_fn.start
                next_stmt := 0
                extra := ()
              }]
              state := .Enabled
              unwind_payloads := []
            } ∧
            retPtr.provenance = some (retId, ()) ∧
            0 < retPtr.addr ∧
            Align.ONE.isAligned retPtr.addr = true⌝ ∗
          basicMemInterp T ⟨m₀.mem, IntPtrCast.new⟩ ∗
          alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
          place_pts_uninit T m₀.toGlobalEnv { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty)) := by
  let frame0 : StackFrame (BasicMem T) := {
    func := start_fn
    locals := SpecMap.empty
    stack_pop_action := .BottomOfStack
    next_block := start_fn.start
    next_stmt := 0
    extra := ()
  }
  have hidx : start_fn.locals.indexAtM start_fn.ret = ITree.ret ret_ty := by
    simp [SpecMap.indexAtM, hret_loc, Option.unwrapM]; rfl
  have hlay : Ty.layout T ret_ty = ITree.ret (.Sized Size.ZERO Align.ONE) :=
    Ty.layout_eq_ret_of_layout? T ret_ty _ hret_lay
  have hdead : frame0.storageDead m4.mem start_fn.ret = Pure.pure (frame0, m4.mem) := by
    unfold StackFrame.storageDead
    have hrem : (SpecMap.empty : SpecMap LocalName (ThinPointer (BasicProvenance Unit))).remove start_fn.ret =
        (none, SpecMap.empty) := rfl
    dsimp only [frame0, bind, ExceptT.bind, Pure.pure, ExceptT.pure, Memory.T]
    rw [show (liftM (start_fn.locals.indexAtM start_fn.ret) : ResultPanicM Ty) = Pure.pure ret_ty from by
      rw [hidx]; rfl]
    dsimp only [Pure.pure, ExceptT.pure, ExceptT.bindCont, ITree.pure, ITree.bind, ExceptT.mk]
    rw [show (liftM (Ty.layout T ret_ty) : ResultPanicM LayoutStrategy) = Pure.pure (.Sized Size.ZERO Align.ONE) from by
      rw [hlay]; rfl]
    dsimp only [Pure.pure, ExceptT.pure, ExceptT.bindCont, ITree.pure, ITree.bind, ExceptT.mk]
    rw [hrem]
    rfl
  have hslive : frame0.storageLive m4.mem start_fn.ret =
      (m4.mem.allocate .Stack Size.ZERO Align.ONE >>= fun (ptr, mem') =>
        Pure.pure ({ frame0 with locals := SpecMap.empty.insertOnly start_fn.ret ptr }, mem')) := by
    unfold StackFrame.storageLive
    dsimp only [bind, ExceptT.bind, Pure.pure, ExceptT.pure, Memory.T]
    rw [show (liftM (frame0.storageDead m4.mem start_fn.ret) : NdResultM _ _) = ITree.ret (.ok (frame0, m4.mem)) from by
      rw [hdead]; rfl]
    dsimp only [ExceptT.bindCont, ITree.pure, ITree.bind, ExceptT.mk, frame0]
    rw [show (liftM (start_fn.locals.indexAtM start_fn.ret) : NdResultM _ Ty) = ITree.ret (.ok ret_ty) from by
      rw [hidx]; rfl]
    dsimp only [ExceptT.bindCont, ITree.pure, ITree.bind, ExceptT.mk]
    rw [show (liftM (Ty.layout T ret_ty) : NdResultM _ LayoutStrategy) = ITree.ret (.ok (.Sized Size.ZERO Align.ONE)) from by
      rw [hlay]; rfl]
    rfl
  have exceptT_bind_assoc : ∀ {α β γ : Type}
      (t : NdResultM (BasicProvenance Unit) α)
      (f : α → NdResultM (BasicProvenance Unit) β)
      (g : β → NdResultM (BasicProvenance Unit) γ),
      (t >>= f) >>= g = t >>= fun a => f a >>= g := by
    intro α β γ t f g
    change ExceptT.mk (ITree.bind (ITree.bind t.run (ExceptT.bindCont f)) (ExceptT.bindCont g)) =
      ExceptT.mk (ITree.bind t.run (ExceptT.bindCont fun a => f a >>= g))
    congr 1; rw [itree_bind_assoc]; congr 1; funext r; cases r <;> rfl
  have hcreate_frame : m4.toGlobalEnv.createFrame m4.mem start_fn .BottomOfStack .C unitTy [] =
      (m4.mem.allocate .Stack Size.ZERO Align.ONE >>= fun (retPtr, mem1) =>
        Pure.pure ({ frame0 with locals := SpecMap.empty.insertOnly start_fn.ret retPtr }, mem1)) := by
    unfold GlobalEnv.createFrame
    have hneq : (CallingConvention.C != start_fn.calling_convention) = false := by rw [hcc]; decide
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, hargs]
    have hframe_eq : ({
        func := start_fn
        locals := SpecMap.empty
        stack_pop_action := .BottomOfStack
        next_block := start_fn.start
        next_stmt := 0
        extra := Memory.new_call
      } : StackFrame (BasicMem T)) = frame0 := rfl
    rw [hframe_eq]
    rw [hslive, exceptT_bind_assoc]
    congr 1; funext p
    rcases p with ⟨retPtr, mem1⟩
    dsimp only [bind, ExceptT.bind, Pure.pure, ExceptT.pure, ITree.pure, ExceptT.mk, ITree.bind, ExceptT.bindCont]
    rw [show (liftM (start_fn.locals.indexAtM start_fn.ret) : NdResultM _ Ty) = ITree.ret (.ok ret_ty) from by
      rw [hidx]; rfl]
    dsimp only [ITree.bind, ExceptT.bindCont]
    rw [show (liftM (checkAbiCompatibility unitTy ret_ty) : NdResultM _ Bool) = ITree.ret (.ok true) from by
      rw [hcompat]; rfl]
    dsimp only [ITree.bind, ExceptT.bindCont, SpecList.len]
    simp
    rfl
  have hnew_eq : (m4.newThread start_fn []).run =
      (m4.mem.allocate .Stack Size.ZERO Align.ONE >>= fun (retPtr, mem1) =>
        let frame1 : StackFrame (BasicMem T) := { frame0 with locals := SpecMap.empty.insertOnly start_fn.ret retPtr }
        let t₀ : Thread (BasicMem T) := { stack := [frame1], state := .Enabled, unwind_payloads := [] }
        Pure.pure (m4.threads.len, { m4 with mem := mem1, threads := m4.threads.push t₀, pending := m4.pending.push none })).run := by
    unfold Machine.newThread Machine.createFrame
    rw [hcreate_frame, exceptT_bind_assoc, exceptT_bind_assoc]
    dsimp only [ExceptT.run, bind, ExceptT.bind]
    refine congrArg (ITree.bind _) (congrArg ExceptT.bindCont (funext fun p => ?_))
    rcases p with ⟨retPtr, mem1⟩
    dsimp only [bind, ExceptT.bind, Pure.pure, ExceptT.pure, ITree.pure, ExceptT.mk, ITree.bind, ExceptT.bindCont]
  iintro Hmem
  rw [hnew_eq]
  ihave Halloc := iwp_basicMem_allocate_init_accesses T ⟨m4.mem, IntPtrCast.new⟩ .Stack
    Size.ZERO Align.ONE TermPost hsz0 $$ Hmem
  iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost
    (m4.mem.allocate .Stack Size.ZERO Align.ONE))
  iapply iwp_itree_mono $$ Halloc
  intro (retPtr, mem1)
  iintro ⟨Hmem1, %hacc, #Hinfo, Halive, Hslice⟩
  dsimp only [iwp_itree, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
  imodintro
  let t₀ : Thread (BasicMem T) := {
    stack := [{
      func := start_fn
      locals := SpecMap.empty.insertOnly start_fn.ret retPtr
      stack_pop_action := .BottomOfStack
      next_block := start_fn.start
      next_stmt := 0
      extra := ()
    }]
    state := .Enabled
    unwind_payloads := []
  }
  iexists t₀; iexists retPtr; iexists ⟨m4.mem.memory.allocations.length⟩
  isplitr
  · ipureintro
    refine ⟨?_, hacc.1, rfl, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
    simp [hm4_threads, hm4_pending, SpecList.push, frame0, t₀]
  · isplitl [Hmem1]; · iexact Hmem1
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_uninit place_pts_raw
    iexists (List.replicate Size.ZERO.bytesNat .Uninit)
    iexists ⟨m4.mem.memory.allocations.length⟩; iexists .Stack; iexists retPtr.addr
    iexists Size.ZERO; iexists Align.ONE; iexists ⟨0⟩; iexists Size.ZERO; iexists Align.ONE
    isplitr
    · ipureintro
      exact ⟨rfl, by simp [ThinPointer.widen, hacc.2.1], by simp [Size.bytes, ThinPointer.widen], hret_lay, hlay, hacc.2.2.2.1, List.length_replicate⟩
    · isplitr; · iexact Hinfo
      iexact Hslice

private theorem zeroAllocStub_extract_corr (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (kind : AllocationKind) (kmap : SpecMap K (ThinPointer (BasicProvenance Unit)))
    (entries : List (K × V)) :
    listSep (zeroAllocStub T (GF := GF) kind kmap) entries ⊢
      iprop(⌜∀ p ∈ entries, ∃ ptr, kmap.get p.1 = some ptr⌝ ∗
        listSep (zeroAllocStub T (GF := GF) kind kmap) entries) :=
  listSep_pure_all (zeroAllocStub T kind kmap) (fun p => ∃ ptr, kmap.get p.1 = some ptr) entries
    (fun p _ => by
      unfold zeroAllocStub
      iintro ⟨%ptr, %id, ⟨%hget, %hp⟩, Hrest⟩
      isplitr; · ipureintro; exact ⟨ptr, hget⟩
      iexists ptr; iexists id; isplitr; · ipureintro; exact ⟨hget, hp⟩
      iexact Hrest)

theorem iwp_machine_new (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemPreG GF] [OutputGS GF]
    (prog : Program) (stdout stderr : DynWrite)
    (TermPost : TerminationInfo → IProp GF)
    (hInit : prog.InitOk T = true)
    (Φ : ∀ [BasicMemGS T GF], Machine (BasicMem T) → IProp GF) :
    iprop(∀ (G : BasicMemGS T GF) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
       (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⌜MachineNewPost T prog stdout stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
      @basicMemInterp T _ GF G ⟨m₀.mem, m₀.intptrcast⟩ -∗
      @prog_init_resources T _ GF G m₀.toGlobalEnv ret_ty retPtr retId -∗
      @Φ G m₀) ⊢
      iprop(|={⊤}=> ∃ (G : BasicMemGS T GF),
        iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
          (Machine.new (BasicMem T) prog () stdout stderr).run (@Φ G)) := by
  have hcheck := initOk_checkWf hInit
  have hptr := initOk_ptrSize_pos hInit
  have hsz0 := initOk_validSize_zero hInit
  have hvalid := initOk_globals_validSize hInit
  have ⟨huniq_g, huniq_f, huniq_v⟩ := initOk_unique hInit
  rcases initOk_start_fn hInit with ⟨start_fn, ret_ty, hstart_get, hret_loc, hcompat⟩
  rcases checkWf_extract hcheck with ⟨start_fn', ret_ty', hstart', hcc, hloc', hret_lay, hargs, hrelAll⟩
  have hsf : start_fn' = start_fn := Option.some.inj (hstart'.symm.trans hstart_get)
  rw [hsf] at hcc hloc' hargs
  have hrty : ret_ty' = ret_ty := Option.some.inj (hloc'.symm.trans hret_loc)
  rw [hrty] at hret_lay
  have hstart_idx : prog.functions.indexAtM prog.start = ITree.ret start_fn := by
    simp [SpecMap.indexAtM, hstart_get, Option.unwrapM]; rfl
  istart
  iintro HΦ
  imod (basicMemInterp_init T (GF := GF)) with ⟨%G, Hmem0⟩
  imodintro
  iexists G
  unfold Machine.new
  simp only [Memory.T, hcheck]
  iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _)
  ihave Ha1 := iwp_alloc_globals T prog TermPost hvalid huniq_g $$ Hmem0
  ihave H1 := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _ _ _ $$ HΦ Ha1
  iapply iwp_itree_mono $$ H1
  intro ⟨mem1, global_ptrs⟩
  iintro ⟨⟨Hmem1, %hacc1, Hstubs⟩, HΦ⟩
  iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _)
  ihave Ha2 := iwp_fill_globals T prog stdout stderr TermPost hptr hrelAll global_ptrs mem1 $$ [Hmem1 Hstubs]
  · isplitl [Hmem1]; · iexact Hmem1
    isplitr; · ipureintro; exact hacc1
    iexact Hstubs
  ihave H2 := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _ _ _ $$ HΦ Ha2
  iapply iwp_itree_mono $$ H2
  intro mem2
  iintro ⟨⟨Hmem2, %hacc2, Hglobs⟩, HΦ⟩
  iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _)
  ihave Ha3 := iwp_alloc_zero_map T .Function prog.functions.entries TermPost hsz0 huniq_f mem2 $$ Hmem2
  ihave H3 := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _ _ iprop(_ ∗ _) $$ [HΦ Hglobs] Ha3
  · isplitl [HΦ]; · iexact HΦ
    iexact Hglobs
  iapply iwp_itree_mono $$ H3
  intro ⟨mem3, fn_ptrs⟩
  iintro ⟨⟨Hmem3, ⟨%hacc3, %hfdom⟩, Hfn⟩, HΦ, Hglobs⟩
  iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _)
  ihave Ha4 := iwp_alloc_zero_map T .VTable prog.vtables.entries TermPost hsz0 huniq_v mem3 $$ Hmem3
  ihave H4 := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _ _ iprop(_ ∗ _ ∗ _) $$ [HΦ Hglobs Hfn] Ha4
  · isplitl [HΦ]; · iexact HΦ
    isplitl [Hglobs]; · iexact Hglobs
    iexact Hfn
  iapply iwp_itree_mono $$ H4
  intro ⟨mem4, vtable_ptrs⟩
  iintro ⟨⟨Hmem4, ⟨%hacc4, _⟩, Hvt⟩, HΦ, Hglobs, Hfn⟩
  let m4 : Machine (BasicMem T) := {
    prog := prog, mem := mem4, intptrcast := IntPtrCast.new, threads := [], pending := [], active_thread := 0,
    locks := [], global_ptrs := global_ptrs,
    fn_ptrs := fn_ptrs, vtable_ptrs := vtable_ptrs, stdout := stdout, stderr := stderr }
  rw [hstart_idx, show (liftM (ITree.ret start_fn) : NdResultM (BasicProvenance Unit) Function) = Pure.pure start_fn from rfl]
  dsimp only [bind, ExceptT.bind, Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, ITree.bind, ExceptT.bindCont]
  have hm4 : ({
      prog := prog
      mem := mem4
      intptrcast := IntPtrCast.new
      threads := []
      pending := []
      active_thread := 0
      locks := []
      global_ptrs := global_ptrs
      fn_ptrs := fn_ptrs
      vtable_ptrs := vtable_ptrs
      stdout := stdout
      stderr := stderr
    } : Machine (BasicMem T)) = m4 := rfl
  rw [hm4, show ITree.bind (m4.newThread start_fn []) (ExceptT.bindCont fun __x => ITree.ret (Except.ok __x.snd)) =
      (m4.newThread start_fn [] >>= fun __x => Pure.pure __x.snd).run from rfl]
  iapply (iwp_itree_bind (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _)
  ihave Ha5 := iwp_newThread_start T m4 start_fn ret_ty TermPost hsz0 rfl rfl hcc hret_loc hret_lay hargs hcompat $$ Hmem4
  ihave H5 := iwp_itree_frame_r (base_iHandler (hlc := hlc) (BasicProvenance Unit)) TermPost _ _ iprop(_ ∗ _ ∗ _ ∗ _) $$ [HΦ Hglobs Hfn Hvt] Ha5
  · isplitl [HΦ]; · iexact HΦ
    isplitl [Hglobs]; · iexact Hglobs
    isplitl [Hfn]; · iexact Hfn
    iexact Hvt
  iapply iwp_itree_mono $$ H5
  intro ⟨_, m₀⟩
  iintro ⟨⟨%t₀, %retPtr, %retId, ⟨%hm0, %hacc0, %ht0, %hprov, %hpos, %_⟩, Hmem0', Hinfo, Halive, Hplace⟩, HΦ, Hglobs, Hfn, Hvt⟩
  dsimp only [iwp_itree, Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk]
  imodintro
  ihave ⟨%hg_corr, Hglobs'⟩ := listSep_pure_all (global_init_res T { prog := prog, global_ptrs := global_ptrs, fn_ptrs := SpecMap.empty, vtable_ptrs := SpecMap.empty, stdout := stdout, stderr := stderr })
    (fun p => ∃ ptr, global_ptrs.get p.1 = some ptr) prog.globals.entries
    (fun p _ => by
      unfold global_init_res; iintro ⟨%ptr, %id, %bs, ⟨%hget, %hp⟩, Hrest⟩
      isplitr; · ipureintro; exact ⟨ptr, hget⟩
      iexists ptr; iexists id; iexists bs
      isplitr
      · ipureintro; exact ⟨hget, hp⟩
      · iexact Hrest) $$ Hglobs
  ihave ⟨%hf_corr, Hfn'⟩ := zeroAllocStub_extract_corr T .Function fn_ptrs prog.functions.entries $$ Hfn
  ihave ⟨%hv_corr, Hvt'⟩ := zeroAllocStub_extract_corr T .VTable vtable_ptrs prog.vtables.entries $$ Hvt
  have hpost : MachineNewPost T prog stdout stderr m₀ start_fn ret_ty t₀ retPtr retId := {
    active_accesses_empty := by rw [hacc0, hacc4, hacc3]; exact hacc2
    prog_eq := by rw [hm0], stdout_eq := by rw [hm0], stderr_eq := by rw [hm0]
    intptrcast_eq := by rw [hm0], locks_eq := by rw [hm0], active_thread_eq := by rw [hm0]
    pending_eq := by rw [hm0], threads_eq := by rw [hm0]
    start_fn_eq := hstart_get, ret_ty_eq := hret_loc, ret_layout_eq := hret_lay, start_args_empty := hargs
    t0_state_eq := by rw [ht0], t0_stack_eq := by rw [ht0], t0_unwind_eq := by rw [ht0]
    retPtr_prov := hprov, retPtr_addr_pos := hpos
    global_ptrs_corr := fun name g hg => by rw [hm0]; exact hg_corr (name, g) (specMap_mem_of_get prog.globals hg)
    fn_ptrs_corr := fun name f hf => by rw [hm0]; exact hf_corr (name, f) (specMap_mem_of_get prog.functions hf)
    fn_ptrs_dom := fun name ptr hmem => by
      rw [hm0] at hmem ⊢
      rcases hfdom name ptr hmem with ⟨hget, f0, hf0⟩
      exact ⟨hget, f0, specMap_get_of_mem_unique huniq_f hf0⟩
    vtable_ptrs_corr := fun name v hv => by rw [hm0]; exact hv_corr (name, v) (specMap_mem_of_get prog.vtables hv) }
  iapply HΦ $$ [] [Hmem0']
  · ipureintro; exact hpost
  · rw [show m₀.intptrcast = IntPtrCast.new from by rw [hm0]]
    iexact Hmem0'
  · unfold prog_init_resources
    rw [show m₀.toGlobalEnv.prog = prog from by rw [hm0]; rfl,
      show global_init_res T (GF := GF) m₀.toGlobalEnv = global_init_res T (GF := GF)
          { prog := prog, global_ptrs := global_ptrs, fn_ptrs := SpecMap.empty,
            vtable_ptrs := SpecMap.empty, stdout := stdout, stderr := stderr } from
        funext fun p => global_init_res_congr_map T (by rw [hm0]; rfl) p,
      show fn_init_res T (GF := GF) m₀.toGlobalEnv = zeroAllocStub T .Function fn_ptrs from by
        funext e; simp only [fn_init_res, zeroAllocStub, show m₀.toGlobalEnv.fn_ptrs = fn_ptrs from by rw [hm0]; rfl]; rfl,
      show vtable_init_res T (GF := GF) m₀.toGlobalEnv = zeroAllocStub T .VTable vtable_ptrs from by
        funext e; simp only [vtable_init_res, zeroAllocStub, show m₀.toGlobalEnv.vtable_ptrs = vtable_ptrs from by rw [hm0]; rfl]; rfl]
    isplitl [Hinfo]; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    isplitl [Hplace]; · iexact Hplace
    isplitl [Hglobs']; · iexact Hglobs'
    isplitl [Hfn']; · iexact Hfn'
    iexact Hvt'

private theorem list_find_unique_key {K V : Type} [BEq V]
    (l : List (K × V)) (k : K) (v : V) (hmem : (k, v) ∈ l)
    (hbeq : ∀ x, (x == v) = true ↔ x = v)
    (huniq : ∀ a b, (a, b) ∈ l → b = v → a = k) :
    ∃ v', l.find? (fun p => p.2 == v) = some (k, v') := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.find?]
    by_cases hbv : (b == v) = true
    · have hbeq' : b = v := (hbeq b).mp hbv
      have hak := huniq a b (by simp) hbeq'
      subst hak; simp [hbv]
    · have hne : (k, v) ≠ (a, b) := fun heq => hbv ((hbeq b).mpr (by injection heq with _ hb; exact hb.symm))
      have hmem' : (k, v) ∈ tl := (List.mem_cons.mp hmem).resolve_left hne
      simp only [hbv]
      exact ih hmem' fun x y hxy => huniq x y (by simp [hxy])

theorem fnFromPtr_of_fn_ptrs_dom {M : Type} [Memory M] (env : GlobalEnv M)
    (fnName : FnName) (func : Function) (ptr : ThinPointer (Memory.Provenance M))
    (hfn : env.prog.functions.get fnName = some func)
    (hptr : env.fn_ptrs.get fnName = some ptr)
    (hbeq : ∀ p' : ThinPointer (Memory.Provenance M), (p' == ptr) = true ↔ p' = ptr)
    (hinj : ∀ name ptr', (name, ptr') ∈ env.fn_ptrs.entries → ptr' = ptr → name = fnName) :
    env.fnFromPtr (.Ptr (ptr.widen none)) = .ret (.ok func) := by
  unfold GlobalEnv.fnFromPtr
  have hmem := specMap_mem_of_get env.fn_ptrs hptr
  rcases list_find_unique_key env.fn_ptrs.entries fnName ptr hmem hbeq hinj with ⟨v', hfind⟩
  dsimp only [ThinPointer.widen, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  rw [hfind]
  simp only [SpecMap.indexAtM, hfn, Option.unwrapM]
  rfl

end MachineNewWP

section VerifyAdequacy

private theorem verify_nolock_init {T : Type} [Target T] (prog : Program)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemPreG GF] [OutputGS GF]
    (P0 : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (hInit : prog.InitOk T = true)
    (hBody : ∀ [BasicMemGS T GF] (m₀ : Machine (BasicMem T)) (start_fn : Function)
        (ret_ty : Ty) (t₀ : Thread (BasicMem T))
        (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        P0 ∗ prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀) :
    P0 ⊢ |={⊤}=> ∃ (_ : BasicMemGS T GF),
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
        (fun m₀ => iprop(∃ t₀,
          ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = ThreadState.Enabled ∧ m₀.active_thread = 0⌝ ∗
          basicMemInterp T ⟨m₀.mem, m₀.intptrcast⟩ ∗
          iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
            (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀)) := by
  iintro HP0
  iapply (iwp_machine_new T prog .Stdout .Stderr TermPost hInit
    (fun [G : BasicMemGS T GF] m₀ =>
      letI := G
      iprop(∃ t₀,
        ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = ThreadState.Enabled ∧ m₀.active_thread = 0⌝ ∗
        basicMemInterp T ⟨m₀.mem, m₀.intptrcast⟩ ∗
        iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak))
          TermPost m₀.toGlobalEnv t₀)))
  iintro %G %m₀ %start_fn %ret_ty %t₀ %retPtr %retId %hpost Hmem Hres
  iexists t₀
  isplitr; · ipureintro; exact ⟨hpost.threads_eq, hpost.pending_eq, hpost.t0_state_eq, hpost.active_thread_eq⟩
  isplitl [Hmem]; · iexact Hmem
  iapply (@hBody G m₀ start_fn ret_ty t₀ retPtr retId)
  isplitr; · ipureintro; exact hpost
  isplitl [HP0]; · iexact HP0
  iexact Hres

private theorem verify_locks_init {T : Type} [Target T] (prog : Program)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemPreG GF] [SeqLockPreG GF] [OutputGS GF]
    (P0 : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (hInit : prog.InitOk T = true)
    (hBody : ∀ [BasicMemGS T GF] [SeqLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        P0 ∗ prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀) :
    P0 ⊢ |={⊤}=> ∃ (_ : BasicMemGS T GF) (_ : SeqLockGS GF),
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
        (fun m₀ => iprop(∃ t₀,
          ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = ThreadState.Enabled ∧ m₀.active_thread = 0⌝ ∗
          seqConc_state_interp m₀.toSchedulerPool ∗
          basicMemInterp T ⟨m₀.mem, m₀.intptrcast⟩ ∗
          iwp_thread_steps (seqConc_iHandler (BasicMem T))
            (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀)) := by
  iintro HP0
  imod (@lockAuth_init GF _) with ⟨%SL, Hlock⟩
  ihave Hw := iwp_machine_new T prog .Stdout .Stderr TermPost hInit
    (fun [G : BasicMemGS T GF] m₀ =>
      letI := G; letI := SL
      iprop(∃ t₀,
        ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = ThreadState.Enabled ∧ m₀.active_thread = 0⌝ ∗
        seqConc_state_interp m₀.toSchedulerPool ∗
        basicMemInterp T ⟨m₀.mem, m₀.intptrcast⟩ ∗
        iwp_thread_steps (seqConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak))
          TermPost m₀.toGlobalEnv t₀)) $$ [HP0 Hlock]
  · iintro %G %m₀ %start_fn %ret_ty %t₀ %retPtr %retId %hpost Hmem Hres
    iexists t₀
    isplitr; · ipureintro; exact ⟨hpost.threads_eq, hpost.pending_eq, hpost.t0_state_eq, hpost.active_thread_eq⟩
    isplitl [Hlock]
    · unfold seqConc_state_interp
      isplitr; · ipureintro; exact ⟨t₀, none, hpost.threads_eq, hpost.pending_eq, hpost.t0_state_eq, hpost.active_thread_eq⟩
      rw [show m₀.toSchedulerPool.locks = [] from hpost.locks_eq]
      iexact Hlock
    isplitl [Hmem]; · iexact Hmem
    iapply (@hBody G SL m₀ start_fn ret_ty t₀ retPtr retId)
    isplitr; · ipureintro; exact hpost
    isplitl [HP0]; · iexact HP0
    iexact Hres
  · imod Hw with ⟨%G, Hitree⟩; imodintro; iexists G; iexists SL; iexact Hitree

/-- Open-functor adequacy wrapper for lock-free programs with stdout/stderr output postcondition
(generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_verify_io_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (TermPost : [InvGS_gen hlc GF] → [OutputGS GF] → TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hInit : prog.InitOk T = true)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF]
        (info : TerminationInfo) (out err : String),
      output_interp out err ∗ TermPost info ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hBody : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        output_is .Stdout "" ∗ output_is .Stderr "" ∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀) :
    SafeStepsIO (fun s => s.step.run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_io_step_gen (hlc := hlc) (GF := GF) prog TermPost TermOk hTerm
    (raceMem_handler_sound T TermPost)
    (fun H_conc _ t Φ => iwp_expandNonAtomic T H_conc (TermPost .MemoryLeak) TermPost t Φ)
    (fun {_ _} => verify_nolock_init prog _ TermPost hInit (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro ⟨%hpost, ⟨Hout, Herr⟩, Hres⟩
      iapply (hBody m₀ start_fn ret_ty t₀ retPtr retId)
      isplitr; · ipureintro; exact hpost
      isplitl [Hout]; · iexact Hout
      isplitl [Herr]; · iexact Herr
      iexact Hres))

/-- Closed adequacy wrapper for lock-free programs with stdout/stderr output postcondition. -/
theorem minirust_iris_verify_io_step {T : Type} [Target T] (prog : Program)
    (TermPost : [InvGS_gen .hasNoLC MiniRustFullGF] → [OutputGS MiniRustFullGF] → TerminationInfo → IProp MiniRustFullGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hInit : prog.InitOk T = true)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF]
        (info : TerminationInfo) (out err : String),
      output_interp out err ∗ TermPost info ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hBody : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF] [OutputGS MiniRustFullGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        output_is .Stdout "" ∗ output_is .Stderr "" ∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀) :
    SafeStepsIO (fun s => s.step.run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_verify_io_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog TermPost TermOk hInit hTerm hBody

/-- Open-functor adequacy wrapper for lock-free programs with `Machine.TermOkModLeak`
(generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_verify_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hInit : prog.InitOk T = true)
    (hBody : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        prog_init_resources (GF := GF) T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermOkModLeakPost TerminationInfo.MemoryLeak)) TermOkModLeakPost m₀.toGlobalEnv t₀) :
    SafeSteps (fun s => s.step.run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_step_gen (hlc := hlc) (GF := GF) prog
    (raceMem_handler_sound T TermOkModLeakPost)
    (fun H_conc _ t Φ => iwp_expandNonAtomic T H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)
    (fun {_ _} => by
      istart
      iapply (verify_nolock_init prog emp TermOkModLeakPost hInit (fun m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro ⟨%hpost, _, Hres⟩; iapply (hBody m₀ start_fn ret_ty t₀ retPtr retId)
        isplitr; · ipureintro; exact hpost
        iexact Hres))
      ipureintro; trivial)

/-- Closed adequacy wrapper for lock-free programs with `Machine.TermOkModLeak`. -/
theorem minirust_iris_verify_step {T : Type} [Target T] (prog : Program)
    (hInit : prog.InitOk T = true)
    (hBody : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF] [OutputGS MiniRustFullGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        prog_init_resources (GF := MiniRustFullGF) T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermOkModLeakPost TerminationInfo.MemoryLeak)) TermOkModLeakPost m₀.toGlobalEnv t₀) :
    SafeSteps (fun s => s.step.run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_verify_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF) prog hInit hBody

/-- Open-functor adequacy wrapper for lock-enabled programs with stdout/stderr output postcondition
(generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_verify_locks_io_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (TermPost : [InvGS_gen hlc GF] → [OutputGS GF] → TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hInit : prog.InitOk T = true)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF]
        (info : TerminationInfo) (out err : String),
      output_interp out err ∗ TermPost info ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hBody : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF] [SeqLockGS GF] [OutputGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        output_is .Stdout "" ∗ output_is .Stderr "" ∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀) :
    SafeStepsIO (fun s => s.step.run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_io_locks_step_gen (hlc := hlc) (GF := GF) prog TermPost TermOk hTerm
    (raceMem_handler_sound T TermPost)
    (fun H_conc _ t Φ => iwp_expandNonAtomic T H_conc (TermPost .MemoryLeak) TermPost t Φ)
    (fun {_ _} => verify_locks_init prog _ TermPost hInit (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro ⟨%hpost, ⟨Hout, Herr⟩, Hres⟩
      iapply (hBody m₀ start_fn ret_ty t₀ retPtr retId)
      isplitr; · ipureintro; exact hpost
      isplitl [Hout]; · iexact Hout
      isplitl [Herr]; · iexact Herr
      iexact Hres))

/-- Closed adequacy wrapper for lock-enabled programs with stdout/stderr output postcondition. -/
theorem minirust_iris_verify_locks_io_step {T : Type} [Target T] (prog : Program)
    (TermPost : [InvGS_gen .hasNoLC MiniRustFullGF] → [OutputGS MiniRustFullGF] → TerminationInfo → IProp MiniRustFullGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hInit : prog.InitOk T = true)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF]
        (info : TerminationInfo) (out err : String),
      output_interp out err ∗ TermPost info ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hBody : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF] [SeqLockGS MiniRustFullGF] [OutputGS MiniRustFullGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        output_is .Stdout "" ∗ output_is .Stderr "" ∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqConc_iHandler (BasicMem T))
          (basicMem_iHandler T (TermPost TerminationInfo.MemoryLeak)) TermPost m₀.toGlobalEnv t₀) :
    SafeStepsIO (fun s => s.step.run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_verify_locks_io_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog TermPost TermOk hInit hTerm hBody

/-- Open-functor adequacy wrapper for lock-enabled programs with `Machine.TermOkModLeak`
(generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_verify_locks_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hInit : prog.InitOk T = true)
    (hBody : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF] [SeqLockGS GF] [OutputGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        prog_init_resources (GF := GF) T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqConc_iHandler (GF := GF) (BasicMem T))
          (basicMem_iHandler T (TermOkModLeakPost TerminationInfo.MemoryLeak)) TermOkModLeakPost m₀.toGlobalEnv t₀) :
    SafeSteps (fun s => s.step.run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_locks_step_gen (hlc := hlc) (GF := GF) prog
    (raceMem_handler_sound T TermOkModLeakPost)
    (fun H_conc _ t Φ => iwp_expandNonAtomic T H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)
    (fun {_ _} => by
      istart
      iapply (verify_locks_init prog emp TermOkModLeakPost hInit (fun m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro ⟨%hpost, _, Hres⟩; iapply (hBody m₀ start_fn ret_ty t₀ retPtr retId)
        isplitr; · ipureintro; exact hpost
        iexact Hres))
      ipureintro; trivial)

/-- Closed adequacy wrapper for lock-enabled programs with `Machine.TermOkModLeak`. -/
theorem minirust_iris_verify_locks_step {T : Type} [Target T] (prog : Program)
    (hInit : prog.InitOk T = true)
    (hBody : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF] [SeqLockGS MiniRustFullGF] [OutputGS MiniRustFullGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        prog_init_resources (GF := MiniRustFullGF) T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        iwp_thread_steps (seqConc_iHandler (GF := MiniRustFullGF) (BasicMem T))
          (basicMem_iHandler T (TermOkModLeakPost TerminationInfo.MemoryLeak)) TermOkModLeakPost m₀.toGlobalEnv t₀) :
    SafeSteps (fun s => s.step.run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_verify_locks_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF) prog hInit hBody

end VerifyAdequacy
