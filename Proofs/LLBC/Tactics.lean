/-
  Ergonomic LLBC-Level Proof Tactics (`LLBC/Tactics.lean`).

  Core LLBC CFG / value / call / arithmetic / control-flow / safe-ref tactic layer over
  `LCfgWP` / `LStmtWP` / `LPlaceWP` / `LValWP` (companion modules handle advanced borrow-reorg,
  ADT/container, and atomic tactics):

  - Section 1: `LLBCLocals` (`specMapSorted`-preserving local-map tracker), 0–3 arg + contextual
    function-entry combinators (`lfn_wp_enter_cfg{,_ctx,_0arg,_1arg,_2arg,_3arg}`), ABI/WF/layout
    lemmas (`Bool`, `unitTy`, arbitrary `IntType`, thin pointers), and `intWithOverflow` helpers.
  - Section 2: One-step `LCfgWP`, `LValWP`, and `LArgListWP` combinators
    (`StorageLive`/`StorageDead` tracked & raw incl. reuse & `none`, `Validate` noSafePtrs &
    safe-ref, `Assign`, `Goto`, `Switch` on arbitrary `ValueExpr`, `Assume`, `PrintStdout`,
    `Call` direct & `LAllFnSpecs`, `Return` noSafePtrs & general, and `Loop`).
  - Section 3: Ergonomic `llbc_*` tactics (`llbc_enter{,_named,_cfg_ctx,_0arg,_1arg,_2arg,_3arg}`,
    `llbc_stmt`, `llbc_goto`, `llbc_storage_live`, `llbc_storage_live_{raw,reuse}`,
    `llbc_storage_dead{,_raw,_none}`, `llbc_validate`, `llbc_assign`, `llbc_eval_val`,
    `llbc_eval_args`, `llbc_switch_bool`, `llbc_assume`, `llbc_unreachable`, `llbc_abort`,
    `llbc_print_u64`, `llbc_call{,_spec}`, `llbc_return`, `llbc_loop`, and `llbc_steps`).
  - Section 4: `section TacticsSmokeTest` verifying Charon-shaped `add_one`, `sum_to`, `call_add_one`,
    2-arg `gcd` + 0-arg `main` (`.ByValue (.Constant ...)`, `.InPlace (.Local ...)`, `LAllFnSpecs`,
    direct field `Switch`, symbolic `Assume`, live temp at `Return`), 3-arg `i32`/`Bool`/`u32`,
    and tracked `llbc_storage_live`/`llbc_storage_dead` + reuse + safe-ref `Validate`.
-/
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.LiveTactics

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 1: `LLBCLocals`, Function-Entry Combinators, & Type/Arithmetic Helpers -/

section LLBCLocalsHelpers

def llbcLocalEq (a b : LocalName) : Bool := a.raw.raw == b.raw.raw

theorem llbcLocalEq_iff (a b : LocalName) : llbcLocalEq a b = true ↔ a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  simp only [llbcLocalEq, beq_iff_eq, LocalName.mk.injEq, Name.mk.injEq]

/-- Decidable lookup for association lists keyed by `LocalName` (reducible by `rfl`/`decide`). -/
def llbcHasLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) : Bool :=
  match l with
  | [] => false
  | (k, _) :: tl => if llbcLocalEq k loc then true else llbcHasLocal loc tl

/-- Decidable duplicate-key check for `LocalName`-keyed lists (reducible by `rfl`/`decide`). -/
def llbcKeysNodup {α : Type} (l : List (LocalName × α)) : Bool :=
  match l with
  | [] => true
  | (k, _) :: tl => !llbcHasLocal k tl && llbcKeysNodup tl

/-- Remove all entries matching `loc` from a `LocalName`-keyed list (reducible by `rfl`). -/
def llbcRemoveLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) : List (LocalName × α) :=
  match l with
  | [] => []
  | (k, v) :: tl => if llbcLocalEq k loc then llbcRemoveLocal loc tl else (k, v) :: llbcRemoveLocal loc tl

theorem llbcHasLocal_nil {α : Type} (loc : LocalName) :
    llbcHasLocal (α := α) loc [] = false := rfl

theorem llbcHasLocal_cons_ne {α : Type} (loc k : LocalName) (v : α) (tl : List (LocalName × α))
    (hne : llbcLocalEq k loc = false) (htl : llbcHasLocal loc tl = false) :
    llbcHasLocal loc ((k, v) :: tl) = false := by
  change (if llbcLocalEq k loc then true else llbcHasLocal loc tl) = false
  rw [hne]; exact htl

private theorem llbcHasLocal_eq_false_iff {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    llbcHasLocal loc l = false ↔ loc ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [llbcHasLocal]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [llbcHasLocal, List.map_cons, List.mem_cons, not_or]
    cases heq : llbcLocalEq k loc
    · have hne : loc ≠ k := fun h => by
        subst h; exact Bool.noConfusion ((llbcLocalEq_iff loc loc).mpr rfl ▸ heq)
      simpa [hne] using ih
    · have hkl : loc = k := ((llbcLocalEq_iff k loc).mp heq).symm
      simp [hkl]

private theorem llbcKeysNodup_eq_true_iff {α : Type} (l : List (LocalName × α)) :
    llbcKeysNodup l = true ↔ (l.map Prod.fst).Nodup := by
  induction l with
  | nil => simp [llbcKeysNodup]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [llbcKeysNodup, Bool.and_eq_true, Bool.not_eq_true', List.map_cons, List.nodup_cons,
      llbcHasLocal_eq_false_iff, ih]

private theorem llbcRemoveLocal_eq_filter {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    llbcRemoveLocal loc l = l.filter (fun p => decide (p.1 ≠ loc)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [llbcRemoveLocal, List.filter_cons]
    cases heq : llbcLocalEq k loc
    · have hne : decide (k ≠ loc) = true := decide_eq_true fun h => by
        subst h; exact Bool.noConfusion ((llbcLocalEq_iff k k).mpr rfl ▸ heq)
      simp [hne, ih]
    · have hkl : k = loc := (llbcLocalEq_iff k loc).mp heq
      subst hkl; simp [ih]

private theorem perm_cons_filter_ne_tactics {α β : Type} [DecidableEq α]
    (l : List (α × β)) (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    List.Perm ((k, v) :: l.filter (fun p => decide (p.1 ≠ k))) l := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hflt : tl.filter (fun p => decide (p.1 ≠ k)) = tl := by
        apply List.filter_eq_self.mpr
        intro q hq; simp only [decide_eq_true_eq, ne_eq]
        intro heq; exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [hflt]
    · have hne : hd.1 ≠ k := by
        intro heq; subst heq
        exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(hd.1, v), hmem', rfl⟩)
      have hih := ih (List.nodup_cons.mp hnd).2 hmem'
      have hd1 : decide (hd.1 ≠ k) = true := decide_eq_true hne
      simp only [List.filter_cons, hd1, ↓reduceIte]; exact (List.Perm.swap hd (k, v) _).trans (hih.cons hd)

private theorem map_fst_filter_ne_tactics {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) :
    (l.filter (fun p => decide (p.1 ≠ k))).map Prod.fst =
      (l.map Prod.fst).filter (fun x => decide (x ≠ k)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h : hd.1 ≠ k
    · have ht : decide (hd.1 ≠ k) = true := decide_eq_true h
      simp only [List.filter_cons, List.map_cons, ht, ↓reduceIte, ih]
    · have hf : decide (hd.1 ≠ k) = false := decide_eq_false h
      simp only [List.filter_cons, List.map_cons, hf, Bool.false_eq_true, ↓reduceIte, ih]

/-- Bound-free invariant tracking sorted `frame.locals` (`LLBC.IrisExt.specMapSorted m`)
    against a concrete association list `live` of currently live locals.
    Enables O(1) `get`/`get_none`/`insert_fresh`/`remove`/`insert_reuse`/`perm_ret`
    without unfolding symbolic `SpecMap` entries. -/
structure LLBCLocals
    (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (live : List (LocalName × ThinPointer (BasicProvenance Unit))) : Prop where
  sorted : LLBC.IrisExt.specMapSorted m
  perm   : List.Perm m.entries live
  nodup  : (live.map Prod.fst).Nodup
  gets   : ∀ p ∈ live, m.get p.1 = some p.2

theorem LLBCLocals.of_perm_sorted
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))} (hsorted : LLBC.IrisExt.specMapSorted m)
    (hperm : List.Perm m.entries live) :
    LLBCLocals m live :=
  ⟨hsorted, hperm, (hperm.map Prod.fst).nodup_iff.mp (specMap_nodup_keys_of_sorted hsorted),
    fun _p hp => specMap_get_of_perm_sorted hsorted hperm hp⟩

theorem LLBCLocals.get
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LLBCLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) : m.get loc = some ptr :=
  h.gets (loc, ptr) hmem

theorem LLBCLocals.get_none
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LLBCLocals m live) {loc : LocalName} (hnotin : llbcHasLocal loc live = false) :
    m.get loc = none := by
  have hnotin' := (llbcHasLocal_eq_false_iff loc live).mp hnotin
  exact specMap_get_none_of_perm_not_mem h.sorted h.perm fun v hv =>
    hnotin' (List.mem_map.mpr ⟨(loc, v), hv, rfl⟩)

theorem LLBCLocals.insert_fresh
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LLBCLocals m live) {loc : LocalName} (ptr : ThinPointer (BasicProvenance Unit))
    (hnotin : llbcHasLocal loc live = false) :
    m.remove loc = (none, m) ∧ LLBCLocals (m.insertOnly loc ptr) ((loc, ptr) :: live) := by
  have hnotin' := (llbcHasLocal_eq_false_iff loc live).mp hnotin
  have hnone := h.get_none hnotin
  refine ⟨specMap_remove_none_of_get_none m loc hnone, ?_⟩
  refine ⟨LLBC.IrisExt.specMapSorted_insertOnly m loc ptr h.sorted,
    (specMap_perm_insertOnly_of_get_none m loc ptr hnone).trans (h.perm.cons (loc, ptr)),
    List.nodup_cons.mpr ⟨hnotin', h.nodup⟩, ?_⟩
  intro p hp; simp only [List.mem_cons] at hp
  rcases hp with rfl | hp'
  · exact LLBC.IrisExt.specMap_get_insertOnly_self m loc ptr
  · have hne : loc ≠ p.1 := fun heq => hnotin' (heq ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
    rw [LLBC.IrisExt.specMap_get_insertOnly_ne m hne ptr]; exact h.gets p hp'

theorem LLBCLocals.remove
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LLBCLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)} (hmem : (loc, ptr) ∈ live) :
    ∃ locals', m.remove loc = (some ptr, locals') ∧
      LLBCLocals locals' (llbcRemoveLocal loc live) := by
  rw [llbcRemoveLocal_eq_filter]
  obtain ⟨locals', hrem, hs', _, hgets'⟩ :=
    specMap_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
  have hperm' : List.Perm m.entries ((loc, ptr) :: locals'.entries) := by
    have hp := specMap_perm_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
    rwa [hrem] at hp
  have hperm_flt := perm_cons_filter_ne_tactics live h.nodup hmem
  have hperm_out : List.Perm locals'.entries (live.filter (fun p => decide (p.1 ≠ loc))) :=
    ((hperm'.symm.trans h.perm).trans hperm_flt.symm).cons_inv
  have hnodup_out : ((live.filter (fun p => decide (p.1 ≠ loc))).map Prod.fst).Nodup := by
    rw [map_fst_filter_ne_tactics]; exact h.nodup.filter _
  refine ⟨locals', hrem, hs', hperm_out, hnodup_out, ?_⟩
  intro p hp; simp only [List.mem_filter, decide_eq_true_eq] at hp; rw [hgets' p.1 hp.2]; exact h.gets p hp.1

theorem LLBCLocals.insert_reuse
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))} (h : LLBCLocals m live) {loc : LocalName}
    {old_ptr : ThinPointer (BasicProvenance Unit)} (new_ptr : ThinPointer (BasicProvenance Unit))
    (hmem : (loc, old_ptr) ∈ live) :
    (m.remove loc).2.insertOnly loc new_ptr = m.insertOnly loc new_ptr ∧
      LLBCLocals (m.insertOnly loc new_ptr) ((loc, new_ptr) :: llbcRemoveLocal loc live) := by
  obtain ⟨locals', hrem, hlive'⟩ := h.remove hmem
  have hnotin : llbcHasLocal loc (llbcRemoveLocal loc live) = false := by
    rw [llbcHasLocal_eq_false_iff, llbcRemoveLocal_eq_filter, map_fst_filter_ne_tactics]
    simp
  have hrem_eq : (m.remove loc).2 = locals' := by rw [hrem]
  have hins := (hlive'.insert_fresh new_ptr hnotin).2
  have heq_map : (m.remove loc).2.insertOnly loc new_ptr = m.insertOnly loc new_ptr :=
    LLBC.IrisExt.specMap_remove_insertOnly_eq_insert_of_sorted m loc new_ptr h.sorted
  have heq_locals : locals'.insertOnly loc new_ptr = m.insertOnly loc new_ptr := by rw [← hrem_eq, heq_map]
  rw [heq_locals] at hins; exact ⟨heq_map, hins⟩

theorem LLBCLocals.perm_ret
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LLBCLocals m live) {ret : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hmem : (ret, ptr) ∈ live) (hrem : llbcRemoveLocal ret live = rest) :
    List.Perm m.entries ((ret, ptr) :: rest) := by
  subst hrem; rw [llbcRemoveLocal_eq_filter]
  exact h.perm.trans (perm_cons_filter_ne_tactics live h.nodup hmem).symm

theorem llbcRemoveLocal_step_eq {α : Type} (loc k : LocalName) (v : α)
    (tl rest : List (LocalName × α)) (heq : llbcLocalEq k loc = true) (hrec : llbcRemoveLocal loc tl = rest) :
    llbcRemoveLocal loc ((k, v) :: tl) = rest := by
  change (if llbcLocalEq k loc then llbcRemoveLocal loc tl else _) = rest
  rw [heq]; exact hrec

theorem llbcRemoveLocal_step_ne {α : Type} (loc k : LocalName) (v : α)
    (tl rest : List (LocalName × α)) (hne : llbcLocalEq k loc = false) (hrec : llbcRemoveLocal loc tl = rest) :
    llbcRemoveLocal loc ((k, v) :: tl) = (k, v) :: rest := by
  change (if llbcLocalEq k loc then _ else (k, v) :: llbcRemoveLocal loc tl) = (k, v) :: rest
  rw [hne, hrec]; rfl

theorem llbcRemoveLocal_nil {α : Type} (loc : LocalName) :
    llbcRemoveLocal (α := α) loc [] = [] := rfl

syntax "llbc_remove_step" : tactic
macro_rules
  | `(tactic| llbc_remove_step) => `(tactic|
    (first
      | exact llbcRemoveLocal_nil _
      | (apply llbcRemoveLocal_step_eq (heq := rfl); llbc_remove_step)
      | (apply llbcRemoveLocal_step_ne (hne := rfl); llbc_remove_step)))

end LLBCLocalsHelpers

section EntryAndTypeHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Contextual function-entry combinator for `lfn_wp`, normalizing `callee_fr` into an explicit
    record and rewriting the stack so `LCfgWP_stmt` and `llbc_*` apply directly. -/
theorem lfn_wp_enter_cfg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit))) (args : SpecList (MrValue × Ty))
      (callee_ret_ty : Ty) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      func.locals.get func.ret = some callee_ret_ty → List.Perm fr_locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) →
      func.args.length = args.length → arg_ptrs.length = args.length → LLBC.IrisExt.specMapSorted fr_locals →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      P ∗ spec.Pre γt args ∗ live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty ∗
        live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  refine lfn_wp_of_LCfgWP_ctx κ TermPost func spec P ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro HP %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩ Hpre Hret Hargs Hdst Hcont
  subst hst; rcases callee_fr with ⟨f', f_locs, f_pop, f_nb, f_ns, f_ex⟩
  dsimp only at hfn hpop hnb hns hex hperm hsorted; cases hfn; subst f_pop f_nb f_ns f_ex
  let fr0 : StackFrame (BasicMem T) :=
    { func := func, locals := f_locs, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := func.start, next_stmt := 0, extra := () }
  have hstack_eq : callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] := by simp [List.append_assoc]
  rw [hstack_eq]
  iapply (hbody γt γf F tid callers caller_fr f_locs nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret_ty hperm hlen1 hlen2 hsorted)
  iframe HP Hpre Hret Hargs Hdst Hcont

/-- Function-entry combinator for `lfn_wp` with no external context `P`. -/
theorem lfn_wp_enter_cfg {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit))) (args : SpecList (MrValue × Ty))
      (callee_ret_ty : Ty) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      func.locals.get func.ret = some callee_ret_ty → List.Perm fr_locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) →
      func.args.length = args.length → arg_ptrs.length = args.length → LLBC.IrisExt.specMapSorted fr_locals →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      spec.Pre γt args ∗ live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty ∗
        live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_ctx κ TermPost func spec iprop(True))
  · intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret hperm hlen1 hlen2 hsort
    iintro ⟨_, Hpre, Hret, Hargs, Hdst, Hcont⟩
    iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret hperm hlen1 hlen2 hsort)
    iframe Hpre Hret Hargs Hdst Hcont
  · itrivial

/-- Zero-argument contextual specialization of `lfn_wp_enter_cfg_ctx`. -/
theorem lfn_wp_enter_cfg_0arg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) (P : IProp GF)
    (ret_ty : Ty) (ret_sz : Size) (ret_al : Align)
    (hargs_def : func.args = []) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_id : AllocId)
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr)] → ret_ptr.provenance = some (ret_id, ()) →
      0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      P ∗ spec.Pre γt [] ∗ stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_ctx κ TermPost func spec P)
  intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret_ty hperm hlen1 hlen2 hsorted
  rw [hret_ty_fn] at hret_ty; cases hret_ty; rw [hargs_def] at hperm hlen1
  rcases args with _ | ⟨_, _⟩ <;> try (simp at hlen1)
  rcases arg_ptrs with _ | ⟨_, _⟩ <;> try (simp at hlen2)
  have hlive := LLBCLocals.of_perm_sorted hsorted hperm
  rw [hargs_def]; iintro ⟨HP, Hpre, Hret, _, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack pc.env _ ret_ptr ret_ty ret_sz ret_al hret_lay $$ Hret with
    ⟨%ret_id, %⟨_, hprov_ret, hpos_ret, hal_ret, hinb_ret⟩, Htok_ret, Hret_un⟩
  iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr ret_id up hlive hprov_ret hpos_ret hal_ret hinb_ret)
  iframe HP Hpre Htok_ret Hret_un Hdst Hcont

/-- Zero-argument specialization of `lfn_wp_enter_cfg`. -/
theorem lfn_wp_enter_cfg_0arg {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (ret_ty : Ty) (ret_sz : Size) (ret_al : Align)
    (hargs_def : func.args = []) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_id : AllocId)
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr)] → ret_ptr.provenance = some (ret_id, ()) →
      0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      spec.Pre γt [] ∗ stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_0arg_ctx κ TermPost func spec iprop(True) ret_ty ret_sz ret_al hargs_def hret_ty_fn hret_lay)
  · intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr ret_id up hlive hprov_ret hpos_ret hal_ret hinb_ret
    iintro ⟨_, Hpre, Htok_ret, Hret_un, Hdst, Hcont⟩
    iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr ret_id up hlive hprov_ret hpos_ret hal_ret hinb_ret)
    iframe Hpre Htok_ret Hret_un Hdst Hcont
  · itrivial

/-- One-argument contextual specialization of `lfn_wp_enter_cfg_ctx` unpacking return/argument slots,
    preserving `ret_ptr` and `arg_ptr` bounds, and constructing `LLBCLocals`. -/
theorem lfn_wp_enter_cfg_1arg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) (P : IProp GF)
    (arg_name : LocalName) (ret_ty arg_ty : Ty) (ret_sz arg_sz : Size) (ret_al arg_al : Align)
    (hargs_def : func.args = [arg_name]) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (harg_ty_fn : func.locals.get arg_name = some arg_ty) (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (harg_lay : arg_ty.layout? T = some (.Sized arg_sz arg_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr arg_ptr : ThinPointer (BasicProvenance Unit))
      (arg_val : MrValue) (arg_vty : Ty) (ret_id arg_id : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr), (arg_name, arg_ptr)] → ret_ptr.provenance = some (ret_id, ()) →
      0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      arg_ptr.provenance = some (arg_id, ()) → 0 < arg_ptr.addr → arg_al.isAligned arg_ptr.addr = true →
      SpecInt.inBounds (arg_ptr.addr + arg_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      checkAbiCompatibility arg_vty arg_ty = .ret true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      P ∗ spec.Pre γt [(arg_val, arg_vty)] ∗ stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T arg_id .Stack arg_ptr.addr arg_sz arg_al ∗
        live_place_pts T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) arg_val arg_vty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_ctx κ TermPost func spec P)
  intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret_ty hperm hlen1 hlen2 hsorted
  rw [hret_ty_fn] at hret_ty; cases hret_ty; rw [hargs_def] at hperm hlen1
  rcases args with _ | ⟨⟨arg_val, arg_vty⟩, _ | ⟨_, _⟩⟩ <;> try (simp at hlen1)
  rcases arg_ptrs with _ | ⟨arg_ptr, _ | ⟨_, _⟩⟩ <;> try (simp at hlen2)
  have hlive := LLBCLocals.of_perm_sorted hsorted hperm
  rw [hargs_def]; iintro ⟨HP, Hpre, Hret, Hargs, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack pc.env _ ret_ptr ret_ty ret_sz ret_al hret_lay $$ Hret with
    ⟨%ret_id, %⟨_, hprov_ret, hpos_ret, hal_ret, hinb_ret⟩, Htok_ret, Hret_un⟩
  icases live_frame_args_pts_cons pc.env _ [arg_name] arg_name [] rfl arg_ptr [] (arg_val, arg_vty) [] $$ Hargs with ⟨Harg, _⟩
  icases live_frame_arg_pts_unpack pc.env _ arg_name arg_ptr arg_val arg_vty arg_ty arg_sz arg_al harg_ty_fn harg_lay $$ Harg with
    ⟨%arg_id, %⟨_, hcompat_arg, hprov_arg, hpos_arg, hal_arg, hinb_arg⟩, Htok_arg, Harg_pts⟩
  iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptr arg_val arg_vty ret_id arg_id up
    hlive hprov_ret hpos_ret hal_ret hinb_ret hprov_arg hpos_arg hal_arg hinb_arg hcompat_arg)
  iframe HP Hpre Htok_ret Hret_un Htok_arg Harg_pts Hdst Hcont

/-- One-argument specialization of `lfn_wp_enter_cfg` unpacking return/argument slots and
    constructing `LLBCLocals fr_locals [(func.ret, ret_ptr), (arg_name, arg_ptr)]`. -/
theorem lfn_wp_enter_cfg_1arg {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (arg_name : LocalName) (ret_ty arg_ty : Ty) (ret_sz arg_sz : Size) (ret_al arg_al : Align)
    (hargs_def : func.args = [arg_name]) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (harg_ty_fn : func.locals.get arg_name = some arg_ty) (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (harg_lay : arg_ty.layout? T = some (.Sized arg_sz arg_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr arg_ptr : ThinPointer (BasicProvenance Unit))
      (arg_val : MrValue) (arg_vty : Ty) (ret_id arg_id : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr), (arg_name, arg_ptr)] → ret_ptr.provenance = some (ret_id, ()) →
      0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      arg_ptr.provenance = some (arg_id, ()) → 0 < arg_ptr.addr → arg_al.isAligned arg_ptr.addr = true →
      SpecInt.inBounds (arg_ptr.addr + arg_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      checkAbiCompatibility arg_vty arg_ty = .ret true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      spec.Pre γt [(arg_val, arg_vty)] ∗ stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T arg_id .Stack arg_ptr.addr arg_sz arg_al ∗
        live_place_pts T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) arg_val arg_vty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_1arg_ctx κ TermPost func spec iprop(True) arg_name ret_ty arg_ty ret_sz arg_sz ret_al arg_al hargs_def hret_ty_fn harg_ty_fn hret_lay harg_lay)
  · intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptr arg_val arg_vty ret_id arg_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov_arg hpos_arg hal_arg hinb_arg hcompat_arg
    iintro ⟨_, Hpre, Htok_ret, Hret_un, Htok_arg, Harg_pts, Hdst, Hcont⟩
    iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptr arg_val arg_vty ret_id arg_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov_arg hpos_arg hal_arg hinb_arg hcompat_arg)
    iframe Hpre Htok_ret Hret_un Htok_arg Harg_pts Hdst Hcont
  · itrivial

/-- Two-argument contextual specialization of `lfn_wp_enter_cfg_ctx`. -/
theorem lfn_wp_enter_cfg_2arg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) (P : IProp GF)
    (arg1_name arg2_name : LocalName) (ret_ty arg1_ty arg2_ty : Ty) (ret_sz arg1_sz arg2_sz : Size) (ret_al arg1_al arg2_al : Align)
    (hargs_def : func.args = [arg1_name, arg2_name]) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (harg1_ty_fn : func.locals.get arg1_name = some arg1_ty) (harg2_ty_fn : func.locals.get arg2_name = some arg2_ty)
    (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (harg1_lay : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al)) (harg2_lay : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr arg1_ptr arg2_ptr : ThinPointer (BasicProvenance Unit))
      (arg1_val arg2_val : MrValue) (arg1_vty arg2_vty : Ty) (ret_id arg1_id arg2_id : AllocId)
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr), (arg1_name, arg1_ptr), (arg2_name, arg2_ptr)] →
      ret_ptr.provenance = some (ret_id, ()) → 0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      arg1_ptr.provenance = some (arg1_id, ()) → 0 < arg1_ptr.addr → arg1_al.isAligned arg1_ptr.addr = true →
      SpecInt.inBounds (arg1_ptr.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg1_vty arg1_ty = .ret true →
      arg2_ptr.provenance = some (arg2_id, ()) → 0 < arg2_ptr.addr → arg2_al.isAligned arg2_ptr.addr = true →
      SpecInt.inBounds (arg2_ptr.addr + arg2_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg2_vty arg2_ty = .ret true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      P ∗ spec.Pre γt [(arg1_val, arg1_vty), (arg2_val, arg2_vty)] ∗
        stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) arg1_val arg1_vty ∗
        stackSlotTok T arg2_id .Stack arg2_ptr.addr arg2_sz arg2_al ∗
        live_place_pts T pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) arg2_val arg2_vty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_ctx κ TermPost func spec P)
  intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret_ty hperm hlen1 hlen2 hsorted
  rw [hret_ty_fn] at hret_ty; cases hret_ty; rw [hargs_def] at hperm hlen1
  rcases args with _ | ⟨⟨arg1_val, arg1_vty⟩, _ | ⟨⟨arg2_val, arg2_vty⟩, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hlen1)
  rcases arg_ptrs with _ | ⟨arg1_ptr, _ | ⟨arg2_ptr, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hlen2)
  have hlive := LLBCLocals.of_perm_sorted hsorted hperm
  rw [hargs_def]; iintro ⟨HP, Hpre, Hret, Hargs, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack pc.env _ ret_ptr ret_ty ret_sz ret_al hret_lay $$ Hret with
    ⟨%ret_id, %⟨_, hprov_ret, hpos_ret, hal_ret, hinb_ret⟩, Htok_ret, Hret_un⟩
  icases live_frame_args_pts_cons pc.env _ [arg1_name, arg2_name] arg1_name [arg2_name] rfl arg1_ptr [arg2_ptr] (arg1_val, arg1_vty) [(arg2_val, arg2_vty)] $$ Hargs with ⟨Harg1, Hargs'⟩
  icases live_frame_args_pts_cons pc.env _ [arg2_name] arg2_name [] rfl arg2_ptr [] (arg2_val, arg2_vty) [] $$ Hargs' with ⟨Harg2, _⟩
  icases live_frame_arg_pts_unpack pc.env _ arg1_name arg1_ptr arg1_val arg1_vty arg1_ty arg1_sz arg1_al harg1_ty_fn harg1_lay $$ Harg1 with
    ⟨%arg1_id, %⟨_, hcompat1, hprov1, hpos1, hal1, hinb1⟩, Htok1, Harg1_pts⟩
  icases live_frame_arg_pts_unpack pc.env _ arg2_name arg2_ptr arg2_val arg2_vty arg2_ty arg2_sz arg2_al harg2_ty_fn harg2_lay $$ Harg2 with
    ⟨%arg2_id, %⟨_, hcompat2, hprov2, hpos2, hal2, hinb2⟩, Htok2, Harg2_pts⟩
  iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg1_ptr arg2_ptr
    arg1_val arg2_val arg1_vty arg2_vty ret_id arg1_id arg2_id up hlive
    hprov_ret hpos_ret hal_ret hinb_ret hprov1 hpos1 hal1 hinb1 hcompat1 hprov2 hpos2 hal2 hinb2 hcompat2)
  iframe HP Hpre Htok_ret Hret_un Htok1 Harg1_pts Htok2 Harg2_pts Hdst Hcont

/-- Two-argument specialization of `lfn_wp_enter_cfg`. -/
theorem lfn_wp_enter_cfg_2arg {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (arg1_name arg2_name : LocalName) (ret_ty arg1_ty arg2_ty : Ty) (ret_sz arg1_sz arg2_sz : Size) (ret_al arg1_al arg2_al : Align)
    (hargs_def : func.args = [arg1_name, arg2_name]) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (harg1_ty_fn : func.locals.get arg1_name = some arg1_ty) (harg2_ty_fn : func.locals.get arg2_name = some arg2_ty)
    (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (harg1_lay : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al)) (harg2_lay : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr arg1_ptr arg2_ptr : ThinPointer (BasicProvenance Unit))
      (arg1_val arg2_val : MrValue) (arg1_vty arg2_vty : Ty) (ret_id arg1_id arg2_id : AllocId)
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr), (arg1_name, arg1_ptr), (arg2_name, arg2_ptr)] →
      ret_ptr.provenance = some (ret_id, ()) → 0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      arg1_ptr.provenance = some (arg1_id, ()) → 0 < arg1_ptr.addr → arg1_al.isAligned arg1_ptr.addr = true →
      SpecInt.inBounds (arg1_ptr.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg1_vty arg1_ty = .ret true →
      arg2_ptr.provenance = some (arg2_id, ()) → 0 < arg2_ptr.addr → arg2_al.isAligned arg2_ptr.addr = true →
      SpecInt.inBounds (arg2_ptr.addr + arg2_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg2_vty arg2_ty = .ret true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      spec.Pre γt [(arg1_val, arg1_vty), (arg2_val, arg2_vty)] ∗
        stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) arg1_val arg1_vty ∗
        stackSlotTok T arg2_id .Stack arg2_ptr.addr arg2_sz arg2_al ∗
        live_place_pts T pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) arg2_val arg2_vty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_2arg_ctx κ TermPost func spec iprop(True) arg1_name arg2_name ret_ty arg1_ty arg2_ty ret_sz arg1_sz arg2_sz ret_al arg1_al arg2_al hargs_def hret_ty_fn harg1_ty_fn harg2_ty_fn hret_lay harg1_lay harg2_lay)
  · intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg1_val arg2_val arg1_vty arg2_vty ret_id arg1_id arg2_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov1 hpos1 hal1 hinb1 hcompat1 hprov2 hpos2 hal2 hinb2 hcompat2
    iintro ⟨_, Hpre, Htok_ret, Hret_un, Htok1, Harg1, Htok2, Harg2, Hdst, Hcont⟩
    iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg1_val arg2_val arg1_vty arg2_vty ret_id arg1_id arg2_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov1 hpos1 hal1 hinb1 hcompat1 hprov2 hpos2 hal2 hinb2 hcompat2)
    iframe Hpre Htok_ret Hret_un Htok1 Harg1 Htok2 Harg2 Hdst Hcont
  · itrivial

/-- Three-argument contextual specialization of `lfn_wp_enter_cfg_ctx`. -/
theorem lfn_wp_enter_cfg_3arg_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) (P : IProp GF)
    (arg1_name arg2_name arg3_name : LocalName) (ret_ty arg1_ty arg2_ty arg3_ty : Ty)
    (ret_sz arg1_sz arg2_sz arg3_sz : Size) (ret_al arg1_al arg2_al arg3_al : Align)
    (hargs_def : func.args = [arg1_name, arg2_name, arg3_name]) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (harg1_ty_fn : func.locals.get arg1_name = some arg1_ty) (harg2_ty_fn : func.locals.get arg2_name = some arg2_ty)
    (harg3_ty_fn : func.locals.get arg3_name = some arg3_ty) (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (harg1_lay : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al)) (harg2_lay : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (harg3_lay : arg3_ty.layout? T = some (.Sized arg3_sz arg3_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg3_ptr : ThinPointer (BasicProvenance Unit))
      (arg1_val arg2_val arg3_val : MrValue) (arg1_vty arg2_vty arg3_vty : Ty)
      (ret_id arg1_id arg2_id arg3_id : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr), (arg1_name, arg1_ptr), (arg2_name, arg2_ptr), (arg3_name, arg3_ptr)] →
      ret_ptr.provenance = some (ret_id, ()) → 0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      arg1_ptr.provenance = some (arg1_id, ()) → 0 < arg1_ptr.addr → arg1_al.isAligned arg1_ptr.addr = true →
      SpecInt.inBounds (arg1_ptr.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg1_vty arg1_ty = .ret true →
      arg2_ptr.provenance = some (arg2_id, ()) → 0 < arg2_ptr.addr → arg2_al.isAligned arg2_ptr.addr = true →
      SpecInt.inBounds (arg2_ptr.addr + arg2_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg2_vty arg2_ty = .ret true →
      arg3_ptr.provenance = some (arg3_id, ()) → 0 < arg3_ptr.addr → arg3_al.isAligned arg3_ptr.addr = true →
      SpecInt.inBounds (arg3_ptr.addr + arg3_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg3_vty arg3_ty = .ret true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      P ∗ spec.Pre γt [(arg1_val, arg1_vty), (arg2_val, arg2_vty), (arg3_val, arg3_vty)] ∗
        stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) arg1_val arg1_vty ∗
        stackSlotTok T arg2_id .Stack arg2_ptr.addr arg2_sz arg2_al ∗
        live_place_pts T pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) arg2_val arg2_vty ∗
        stackSlotTok T arg3_id .Stack arg3_ptr.addr arg3_sz arg3_al ∗
        live_place_pts T pc.env { ptr := arg3_ptr.widen none, aligned := true } (.own 1) arg3_val arg3_vty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_ctx κ TermPost func spec P)
  intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty up hret_ty hperm hlen1 hlen2 hsorted
  rw [hret_ty_fn] at hret_ty; cases hret_ty; rw [hargs_def] at hperm hlen1
  rcases args with _ | ⟨⟨arg1_val, arg1_vty⟩, _ | ⟨⟨arg2_val, arg2_vty⟩, _ | ⟨⟨arg3_val, arg3_vty⟩, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hlen1)
  rcases arg_ptrs with _ | ⟨arg1_ptr, _ | ⟨arg2_ptr, _ | ⟨arg3_ptr, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hlen2)
  have hlive := LLBCLocals.of_perm_sorted hsorted hperm
  rw [hargs_def]; iintro ⟨HP, Hpre, Hret, Hargs, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack pc.env _ ret_ptr ret_ty ret_sz ret_al hret_lay $$ Hret with
    ⟨%ret_id, %⟨_, hprov_ret, hpos_ret, hal_ret, hinb_ret⟩, Htok_ret, Hret_un⟩
  icases live_frame_args_pts_cons pc.env _ [arg1_name, arg2_name, arg3_name] arg1_name [arg2_name, arg3_name] rfl arg1_ptr [arg2_ptr, arg3_ptr] (arg1_val, arg1_vty) [(arg2_val, arg2_vty), (arg3_val, arg3_vty)] $$ Hargs with ⟨Harg1, Hargs1⟩
  icases live_frame_args_pts_cons pc.env _ [arg2_name, arg3_name] arg2_name [arg3_name] rfl arg2_ptr [arg3_ptr] (arg2_val, arg2_vty) [(arg3_val, arg3_vty)] $$ Hargs1 with ⟨Harg2, Hargs2⟩
  icases live_frame_args_pts_cons pc.env _ [arg3_name] arg3_name [] rfl arg3_ptr [] (arg3_val, arg3_vty) [] $$ Hargs2 with ⟨Harg3, _⟩
  icases live_frame_arg_pts_unpack pc.env _ arg1_name arg1_ptr arg1_val arg1_vty arg1_ty arg1_sz arg1_al harg1_ty_fn harg1_lay $$ Harg1 with
    ⟨%arg1_id, %⟨_, hcompat1, hprov1, hpos1, hal1, hinb1⟩, Htok1, Harg1_pts⟩
  icases live_frame_arg_pts_unpack pc.env _ arg2_name arg2_ptr arg2_val arg2_vty arg2_ty arg2_sz arg2_al harg2_ty_fn harg2_lay $$ Harg2 with
    ⟨%arg2_id, %⟨_, hcompat2, hprov2, hpos2, hal2, hinb2⟩, Htok2, Harg2_pts⟩
  icases live_frame_arg_pts_unpack pc.env _ arg3_name arg3_ptr arg3_val arg3_vty arg3_ty arg3_sz arg3_al harg3_ty_fn harg3_lay $$ Harg3 with
    ⟨%arg3_id, %⟨_, hcompat3, hprov3, hpos3, hal3, hinb3⟩, Htok3, Harg3_pts⟩
  iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg3_ptr arg1_val arg2_val arg3_val arg1_vty arg2_vty arg3_vty ret_id arg1_id arg2_id arg3_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov1 hpos1 hal1 hinb1 hcompat1 hprov2 hpos2 hal2 hinb2 hcompat2 hprov3 hpos3 hal3 hinb3 hcompat3)
  iframe HP Hpre Htok_ret Hret_un Htok1 Harg1_pts Htok2 Harg2_pts Htok3 Harg3_pts Hdst Hcont

/-- Three-argument specialization of `lfn_wp_enter_cfg`. -/
theorem lfn_wp_enter_cfg_3arg {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (arg1_name arg2_name arg3_name : LocalName) (ret_ty arg1_ty arg2_ty arg3_ty : Ty)
    (ret_sz arg1_sz arg2_sz arg3_sz : Size) (ret_al arg1_al arg2_al arg3_al : Align)
    (hargs_def : func.args = [arg1_name, arg2_name, arg3_name]) (hret_ty_fn : func.locals.get func.ret = some ret_ty)
    (harg1_ty_fn : func.locals.get arg1_name = some arg1_ty) (harg2_ty_fn : func.locals.get arg2_name = some arg2_ty)
    (harg3_ty_fn : func.locals.get arg3_name = some arg3_ty) (hret_lay : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (harg1_lay : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al)) (harg2_lay : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (harg3_lay : arg3_ty.layout? T = some (.Sized arg3_sz arg3_al))
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg3_ptr : ThinPointer (BasicProvenance Unit))
      (arg1_val arg2_val arg3_val : MrValue) (arg1_vty arg2_vty arg3_vty : Ty)
      (ret_id arg1_id arg2_id arg3_id : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      LLBCLocals fr_locals [(func.ret, ret_ptr), (arg1_name, arg1_ptr), (arg2_name, arg2_ptr), (arg3_name, arg3_ptr)] →
      ret_ptr.provenance = some (ret_id, ()) → 0 < ret_ptr.addr → ret_al.isAligned ret_ptr.addr = true →
      SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      arg1_ptr.provenance = some (arg1_id, ()) → 0 < arg1_ptr.addr → arg1_al.isAligned arg1_ptr.addr = true →
      SpecInt.inBounds (arg1_ptr.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg1_vty arg1_ty = .ret true →
      arg2_ptr.provenance = some (arg2_id, ()) → 0 < arg2_ptr.addr → arg2_al.isAligned arg2_ptr.addr = true →
      SpecInt.inBounds (arg2_ptr.addr + arg2_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg2_vty arg2_ty = .ret true →
      arg3_ptr.provenance = some (arg3_id, ()) → 0 < arg3_ptr.addr → arg3_al.isAligned arg3_ptr.addr = true →
      SpecInt.inBounds (arg3_ptr.addr + arg3_sz.bytes) .Unsigned (Target.ptrSize T) = true → checkAbiCompatibility arg3_vty arg3_ty = .ret true →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      spec.Pre γt [(arg1_val, arg1_vty), (arg2_val, arg2_vty), (arg3_val, arg3_vty)] ∗
        stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := arg1_ptr.widen none, aligned := true } (.own 1) arg1_val arg1_vty ∗
        stackSlotTok T arg2_id .Stack arg2_ptr.addr arg2_sz arg2_al ∗
        live_place_pts T pc.env { ptr := arg2_ptr.widen none, aligned := true } (.own 1) arg2_val arg2_vty ∗
        stackSlotTok T arg3_id .Stack arg3_ptr.addr arg3_sz arg3_al ∗
        live_place_pts T pc.env { ptr := arg3_ptr.widen none, aligned := true } (.own 1) arg3_val arg3_vty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_enter_cfg_3arg_ctx κ TermPost func spec iprop(True) arg1_name arg2_name arg3_name ret_ty arg1_ty arg2_ty arg3_ty ret_sz arg1_sz arg2_sz arg3_sz ret_al arg1_al arg2_al arg3_al hargs_def hret_ty_fn harg1_ty_fn harg2_ty_fn harg3_ty_fn hret_lay harg1_lay harg2_lay harg3_lay)
  · intro γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg3_ptr arg1_val arg2_val arg3_val arg1_vty arg2_vty arg3_vty ret_id arg1_id arg2_id arg3_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov1 hpos1 hal1 hinb1 hcompat1 hprov2 hpos2 hal2 hinb2 hcompat2 hprov3 hpos3 hal3 hinb3 hcompat3
    iintro ⟨_, Hpre, Htok_ret, Hret_un, Htok1, Harg1, Htok2, Harg2, Htok3, Harg3, Hdst, Hcont⟩
    iapply (hbody γt γf F tid callers caller_fr fr_locals nb ub caller_ret_ptr ret_ptr arg1_ptr arg2_ptr arg3_ptr arg1_val arg2_val arg3_val arg1_vty arg2_vty arg3_vty ret_id arg1_id arg2_id arg3_id up hlive hprov_ret hpos_ret hal_ret hinb_ret hprov1 hpos1 hal1 hinb1 hcompat1 hprov2 hpos2 hal2 hinb2 hcompat2 hprov3 hpos3 hal3 hinb3 hcompat3)
    iframe Hpre Htok_ret Hret_un Htok1 Harg1 Htok2 Harg2 Htok3 Harg3 Hdst Hcont
  · itrivial

/-- Standard integer type descriptors (`u16`, `u32`, `i8`, `i16`, `i32`, `i64`, `usize`, `isize`). -/
abbrev u16IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 2 }
abbrev u32IntTy : IntType := IntType.U32
abbrev i8IntTy  : IntType := IntType.I8
abbrev i16IntTy : IntType := { signed := .Signed, size := Size.fromBytesConst 2 }
abbrev i32IntTy : IntType := IntType.I32
abbrev i64IntTy : IntType := { signed := .Signed, size := Size.fromBytesConst 8 }
abbrev isizeIntTy (T : Type) [Target T] : IntType := { signed := .Signed, size := Target.ptrSize T }

abbrev u16Ty : Ty := .Int u16IntTy
abbrev u32Ty : Ty := .Int u32IntTy
abbrev i8Ty  : Ty := .Int i8IntTy
abbrev i16Ty : Ty := .Int i16IntTy
abbrev i32Ty : Ty := .Int i32IntTy
abbrev i64Ty : Ty := .Int i64IntTy
abbrev usizeTy (T : Type) [Target T] : Ty := .Int (IntType.usizeTy T)
abbrev isizeTy (T : Type) [Target T] : Ty := .Int (isizeIntTy T)

theorem ty_wf_u16_X86_64 (prog : Program) : u16Ty.Wf X86_64 prog := by
  unfold Ty.Wf u16Ty u16IntTy Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_u32_X86_64 (prog : Program) : u32Ty.Wf X86_64 prog := by
  unfold Ty.Wf u32Ty u32IntTy IntType.U32 Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_i8_X86_64 (prog : Program) : i8Ty.Wf X86_64 prog := by
  unfold Ty.Wf i8Ty i8IntTy IntType.I8 Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_i16_X86_64 (prog : Program) : i16Ty.Wf X86_64 prog := by
  unfold Ty.Wf i16Ty i16IntTy Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_i32_X86_64 (prog : Program) : i32Ty.Wf X86_64 prog := by
  unfold Ty.Wf i32Ty i32IntTy IntType.I32 Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_i64_X86_64 (prog : Program) : i64Ty.Wf X86_64 prog := by
  unfold Ty.Wf i64Ty i64IntTy Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_usize_X86_64 (prog : Program) : (usizeTy X86_64).Wf X86_64 prog :=
  ty_wf_u64_X86_64 prog

theorem ty_wf_isize_X86_64 (prog : Program) : (isizeTy X86_64).Wf X86_64 prog :=
  ty_wf_i64_X86_64 prog

theorem ty_layout_u16_X86_64 : u16Ty.layout? X86_64 = some (.Sized ⟨2⟩ ⟨1⟩) := rfl
theorem ty_layout_u32_X86_64 : u32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := rfl
theorem ty_layout_i8_X86_64  : i8Ty.layout? X86_64 = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
theorem ty_layout_i16_X86_64 : i16Ty.layout? X86_64 = some (.Sized ⟨2⟩ ⟨1⟩) := rfl
theorem ty_layout_i32_X86_64 : i32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := rfl
theorem ty_layout_i64_X86_64 : i64Ty.layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
theorem ty_layout_usize_X86_64 : (usizeTy X86_64).layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
theorem ty_layout_isize_X86_64 : (isizeTy X86_64).layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := rfl

theorem ty_hasNoSafePtrs_int (it : IntType) : (Ty.Int it).hasNoSafePtrs = true := by
  simp [Ty.hasNoSafePtrs]

theorem ty_layout_int_of_align (it : IntType) (al : Align) (hal : it.align? T = some al) :
    (Ty.Int it).layout? T = some (.Sized it.size al) := by
  simp [Ty.layout?, hal]

theorem checkAbiCompatibility_bool_refl : checkAbiCompatibility .Bool .Bool = .ret true := by
  unfold checkAbiCompatibility; rfl

theorem checkAbiCompatibility_unit_refl : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true :=
  checkAbiCompatibility_unit

theorem checkAbiCompatibility_int_refl (it : IntType) :
    checkAbiCompatibility (.Int it) (.Int it) = .ret true := by
  unfold checkAbiCompatibility
  change Specr.ITree.ret (it == it) = Specr.ITree.ret true
  have h : (it == it) = true := by
    rcases it with ⟨s, ⟨n⟩⟩
    cases s <;> exact show (true && (n == n)) = true from by simp
  rw [h]

theorem checkAbiCompatibility_u8_refl    : checkAbiCompatibility u8Ty u8Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_u16_refl   : checkAbiCompatibility u16Ty u16Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_u32_refl   : checkAbiCompatibility u32Ty u32Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_u64_refl   : checkAbiCompatibility u64Ty u64Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_usize_refl : checkAbiCompatibility (usizeTy T) (usizeTy T) = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_i8_refl    : checkAbiCompatibility i8Ty i8Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_i16_refl   : checkAbiCompatibility i16Ty i16Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_i32_refl   : checkAbiCompatibility i32Ty i32Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_i64_refl   : checkAbiCompatibility i64Ty i64Ty = .ret true := checkAbiCompatibility_int_refl _
theorem checkAbiCompatibility_isize_refl : checkAbiCompatibility (isizeTy T) (isizeTy T) = .ret true := checkAbiCompatibility_int_refl _

theorem ty_layout_thin_ptr_X86_64 (pt : PtrType) (hnone : pt.metaKind = .None) :
    Ty.layout? X86_64 (.Ptr pt) = some (.Sized ⟨8⟩ ⟨3⟩) := by
  simp [Ty.layout?, hnone, Target.ptrSize, Target.ptrAlign]; exact ⟨rfl, rfl⟩

abbrev u64Pointee : PointeeInfo := ⟨.Sized ⟨8⟩ ⟨3⟩, true, .Sized [], true, true⟩
abbrev u64ShrRefTy : Ty := .Ptr (.Ref .Immutable u64Pointee)

theorem ty_wf_u64ShrRef_X86_64 (prog : Program) : u64ShrRefTy.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf PtrType.checkWf u64Pointee PointeeInfo.checkWf
    LayoutStrategy.checkWf UnsafeCellStrategy.checkWf Target.validSize
  rfl

theorem checkAbiCompatibility_thin_ptr_refl (pt : PtrType) (hnone : pt.metaKind = .None) :
    checkAbiCompatibility (.Ptr pt) (.Ptr pt) = .ret true := by
  unfold checkAbiCompatibility
  change Specr.ITree.ret (pt.metaKind == pt.metaKind) = Specr.ITree.ret true
  rw [hnone]; rfl

theorem unsigned_canRepresent_iff (sz : Size) (hpos : 0 < sz.raw) (x : Int) :
    (IntType.mk .Unsigned sz).canRepresent x = true ↔
      0 ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8)) :=
  specInt_inBounds_unsigned_iff hpos

theorem signed_canRepresent_iff (sz : Size) (hpos : 0 < sz.raw) (x : Int) :
    (IntType.mk .Signed sz).canRepresent x = true ↔
      -(Int.ofNat (2 ^ (sz.raw * 8 - 1))) ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
  have hnz : sz.isZero = false := by simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]; omega
  have hbits : sz.raw * 8 = (sz.raw * 8 - 1) + 1 := by omega
  have hpow_nat : 2 ^ (sz.raw * 8) = 2 * 2 ^ (sz.raw * 8 - 1) := by
    conv => lhs; rw [hbits]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : Int.ofNat (2 ^ (sz.raw * 8)) = 2 * Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
    rw [hpow_nat, Nat.two_mul]
    change Int.ofNat (2 ^ (sz.raw * 8 - 1) + 2 ^ (sz.raw * 8 - 1)) = _
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
  have hm_pos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro heq
    rw [heq]
    have hrem0 : 0 ≤ x.emod (Int.ofNat (2 ^ (sz.raw * 8))) := Int.emod_nonneg x (by omega)
    have hrem_lt : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) < Int.ofNat (2 ^ (sz.raw * 8)) :=
      Int.emod_lt_of_pos x hm_pos
    split <;> omega
  · rintro ⟨hlo, hhi⟩
    by_cases hnonneg : 0 ≤ x
    · have hlt_m : x < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hrem : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x := Int.emod_eq_of_lt hnonneg hlt_m
      have hge_false : ¬ (x.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1))) := by
        rw [hrem]; omega
      simp only [hge_false, ↓reduceIte]; exact hrem.symm
    · have hneg : x < 0 := Int.not_le.mp hnonneg
      have hxm_nn : 0 ≤ x + Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hxm_lt : x + Int.ofNat (2 ^ (sz.raw * 8)) < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hrem : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x + Int.ofNat (2 ^ (sz.raw * 8)) := by
        change x % Int.ofNat (2 ^ (sz.raw * 8)) = x + Int.ofNat (2 ^ (sz.raw * 8))
        have hadd : (x + Int.ofNat (2 ^ (sz.raw * 8))) % Int.ofNat (2 ^ (sz.raw * 8)) =
            x % Int.ofNat (2 ^ (sz.raw * 8)) := by simp
        rw [← hadd]; exact Int.emod_eq_of_lt hxm_nn hxm_lt
      rw [hrem]
      simp only [show x + Int.ofNat (2 ^ (sz.raw * 8)) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) from by omega, ↓reduceIte]
      omega

theorem u16_canRepresent_iff (x : Int) : u16IntTy.canRepresent x = true ↔ 0 ≤ x ∧ x < 2 ^ 16 := by
  simpa [u16IntTy, Size.fromBytesConst] using unsigned_canRepresent_iff ⟨2⟩ (by decide) x

theorem u32_canRepresent_iff (x : Int) : u32IntTy.canRepresent x = true ↔ 0 ≤ x ∧ x < 2 ^ 32 := by
  simpa [u32IntTy, IntType.U32, Size.fromBytesConst] using unsigned_canRepresent_iff ⟨4⟩ (by decide) x

theorem i8_canRepresent_iff (x : Int) : i8IntTy.canRepresent x = true ↔ -(2 ^ 7) ≤ x ∧ x < 2 ^ 7 := by
  simpa [i8IntTy, IntType.I8, Size.fromBytesConst] using signed_canRepresent_iff ⟨1⟩ (by decide) x

theorem i16_canRepresent_iff (x : Int) : i16IntTy.canRepresent x = true ↔ -(2 ^ 15) ≤ x ∧ x < 2 ^ 15 := by
  simpa [i16IntTy, Size.fromBytesConst] using signed_canRepresent_iff ⟨2⟩ (by decide) x

theorem i32_canRepresent_iff (x : Int) : i32IntTy.canRepresent x = true ↔ -(2 ^ 31) ≤ x ∧ x < 2 ^ 31 := by
  simpa [i32IntTy, IntType.I32, Size.fromBytesConst] using signed_canRepresent_iff ⟨4⟩ (by decide) x

theorem i64_canRepresent_iff (x : Int) : i64IntTy.canRepresent x = true ↔ -(2 ^ 63) ≤ x ∧ x < 2 ^ 63 := by
  simpa [i64IntTy, Size.fromBytesConst] using signed_canRepresent_iff ⟨8⟩ (by decide) x

theorem isize_canRepresent_iff_X86_64 (x : Int) :
    (isizeIntTy X86_64).canRepresent x = true ↔ -(2 ^ 63) ≤ x ∧ x < 2 ^ 63 := by
  simpa [isizeIntTy, Target.ptrSize, Target.PTR_SIZE, Size.fromBytesConst] using
    signed_canRepresent_iff ⟨8⟩ (by decide) x

/-- Canonical MiniRust tuple type `(it, bool)` emitted by `it.withOverflow T`. -/
abbrev intWithOverflowTy (it : IntType) (totSz : Size) (al : Align) : Ty :=
  .Tuple [(Size.ZERO, .Int it), (it.size, .Bool)] ⟨totSz, al, none⟩ none

/-- Canonical MiniRust tuple type `(u64, bool)` emitted by `u64IntTy.withOverflow X86_64`. -/
abbrev u64WithOverflowTy : Ty :=
  intWithOverflowTy u64IntTy (Size.fromBytesConst 16) ⟨3⟩

abbrev u32WithOverflowTy : Ty :=
  intWithOverflowTy u32IntTy (Size.fromBytesConst 8) ⟨2⟩

abbrev i32WithOverflowTy : Ty :=
  intWithOverflowTy i32IntTy (Size.fromBytesConst 8) ⟨2⟩

abbrev i64WithOverflowTy : Ty :=
  intWithOverflowTy i64IntTy (Size.fromBytesConst 16) ⟨3⟩

theorem u64IntTy_withOverflow_X86_64 : u64IntTy.withOverflow X86_64 = .ret u64WithOverflowTy := by
  unfold IntType.withOverflow u64IntTy u64WithOverflowTy intWithOverflowTy; rfl

theorem u32IntTy_withOverflow_X86_64 : u32IntTy.withOverflow X86_64 = .ret u32WithOverflowTy := by
  unfold IntType.withOverflow u32IntTy IntType.U32 u32WithOverflowTy intWithOverflowTy; rfl

theorem i32IntTy_withOverflow_X86_64 : i32IntTy.withOverflow X86_64 = .ret i32WithOverflowTy := by
  unfold IntType.withOverflow i32IntTy IntType.I32 i32WithOverflowTy intWithOverflowTy; rfl

theorem i64IntTy_withOverflow_X86_64 : i64IntTy.withOverflow X86_64 = .ret i64WithOverflowTy := by
  unfold IntType.withOverflow i64IntTy i64WithOverflowTy intWithOverflowTy; rfl

theorem ty_wf_u64WithOverflow_X86_64 (prog : Program) : u64WithOverflowTy.Wf X86_64 prog := by
  unfold Ty.Wf u64WithOverflowTy intWithOverflowTy; rfl

theorem ty_wf_u32WithOverflow_X86_64 (prog : Program) : u32WithOverflowTy.Wf X86_64 prog := by
  unfold Ty.Wf u32WithOverflowTy intWithOverflowTy; rfl

theorem ty_wf_i32WithOverflow_X86_64 (prog : Program) : i32WithOverflowTy.Wf X86_64 prog := by
  unfold Ty.Wf i32WithOverflowTy intWithOverflowTy; rfl

theorem ty_wf_i64WithOverflow_X86_64 (prog : Program) : i64WithOverflowTy.Wf X86_64 prog := by
  unfold Ty.Wf i64WithOverflowTy intWithOverflowTy; rfl

theorem ty_layout_intWithOverflow (it : IntType) (totSz : Size) (al : Align)
    (hsz_al : totSz.alignTo al = totSz) :
    (intWithOverflowTy it totSz al).layout? T = some (.Sized totSz al) := by
  simp [Ty.layout?, TupleHeadLayout.headSizeAndAlign, hsz_al]

theorem ty_layout_u64WithOverflow_X86_64 :
    u64WithOverflowTy.layout? X86_64 = some (.Sized (Size.fromBytesConst 16) ⟨3⟩) := rfl

theorem ty_layout_u32WithOverflow_X86_64 :
    u32WithOverflowTy.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) ⟨2⟩) := rfl

theorem ty_layout_i32WithOverflow_X86_64 :
    i32WithOverflowTy.layout? X86_64 = some (.Sized (Size.fromBytesConst 8) ⟨2⟩) := rfl

theorem ty_layout_i64WithOverflow_X86_64 :
    i64WithOverflowTy.layout? X86_64 = some (.Sized (Size.fromBytesConst 16) ⟨3⟩) := rfl

theorem ty_hasNoSafePtrs_intWithOverflow (it : IntType) (totSz : Size) (al : Align) :
    (intWithOverflowTy it totSz al).hasNoSafePtrs = true := by
  simp [intWithOverflowTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]

theorem ty_hasNoSafePtrs_u64WithOverflow : u64WithOverflowTy.hasNoSafePtrs = true :=
  ty_hasNoSafePtrs_intWithOverflow _ _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem val_valid_int_bringInBounds (env : GlobalEnv (BasicMem T))
    (res : Int) (it : IntType) (hpos : 0 < it.size.raw) :
    ⊢@{IProp GF} val_valid T env (.Int (it.bringInBounds res)) (.Int it) := by
  unfold val_valid IntType.canRepresent; dsimp only; ipureintro
  exact specInt_inBounds_bringInBounds res it.signed it.size hpos

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem val_valid_int_of_canRepresent (env : GlobalEnv (BasicMem T))
    (x : Int) (it : IntType) (h : it.canRepresent x = true) :
    ⊢@{IProp GF} val_valid T env (.Int x) (.Int it) := by
  unfold val_valid; dsimp only; ipureintro; exact h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem val_valid_bool (env : GlobalEnv (BasicMem T)) (b : Bool) :
    ⊢@{IProp GF} val_valid T env (.Bool b) .Bool := by
  unfold val_valid; ipureintro; trivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem val_valid_unit' (env : GlobalEnv (BasicMem T)) :
    ⊢@{IProp GF} val_valid T env unitValue MiniRust.unitTy := by
  unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem val_valid_intWithOverflow (env : GlobalEnv (BasicMem T)) (it : IntType)
    (totSz : Size) (al : Align) (res : Int) (ovf : Bool) (hpos : 0 < it.size.raw) :
    ⊢@{IProp GF}
      val_valid T env (.Tuple [.Int (it.bringInBounds res), .Bool ovf]) (intWithOverflowTy it totSz al) := by
  unfold val_valid tuple_fields_valid; dsimp only [intWithOverflowTy]
  isplitr; · ipureintro; rfl
  isplitr; · iapply (val_valid_int_bringInBounds env res it hpos)
  unfold tuple_fields_valid val_valid
  isplitr; · ipureintro; trivial
  unfold tuple_fields_valid; ipureintro; trivial

end EntryAndTypeHelpers

theorem val_valid_u64WithOverflow_X86_64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] (env : GlobalEnv (BasicMem X86_64)) (res : Int) (ovf : Bool) :
    ⊢@{IProp GF}
      val_valid X86_64 env (.Tuple [.Int (u64IntTy.bringInBounds res), .Bool ovf]) u64WithOverflowTy :=
  val_valid_intWithOverflow env u64IntTy (Size.fromBytesConst 16) ⟨3⟩ res ovf (by decide)

/-! ## Section 2: One-Step `LCfgWP`, `LValWP`, & `LArgListWP` Combinators -/

section LLBCCombinators

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### 2.1 Loop, StorageLive, StorageDead (Tracked & Raw with `specMapSorted`), Validate -/

/-- Helper computing `Thread.curBlock?` on a singleton-top stack without unfolding symbolic `callers`. -/
theorem curBlock?_append_singleton {T : Type} [Target T]
    (init : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (b : BbName) (hnb : fr.next_block = b) :
    ({ stack := init ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curBlock? = some b := by
  unfold Thread.curBlock?
  have hf : (init ++ [fr]).last = some fr := by
    induction init with
    | nil => rfl
    | cons _ tl ih =>
      cases htl : tl with
      | nil => rfl
      | cons hd' tl' => simpa [SpecList.last, htl] using ih
  rw [hf]; exact congrArg some hnb

private theorem evalPlace_local_wp (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (hfty : fr.func.locals.get loc = some ty)
    (hget : fr.locals.get loc = some ptr) (Φ : MrPlace → Ty → IProp GF) :
    Φ { ptr := ptr.widen none, aligned := true } ty ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Local loc) Φ := by
  iintro HΦ; unfold LPlaceWP; iintro Hf Hp
  ihave Hpl := iwp_evalPlace_local SpawnOblig TermPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env loc fr ty ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget $$ []; · itrivial
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; isplitr; · (ipureintro; rfl)
  iframe Hf Hp; iexact HΦ

/-- Package `LCfgWP_loop` with initial block check and `Inv th0` (analogous to `live_wp_loop_inv`). -/
theorem lcfg_loop_inv (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (header : BbName) (Inv : Thread (BasicMem T) → IProp GF) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th0 : Thread (BasicMem T)) (hcur : th0.curBlock? = some header) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗ LCfgWP κ γt γf TermPost tid F exits th') -∗
        LCfgWP κ γt γf TermPost tid F exits th) ∗ Inv th0 ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th0 := by
  iintro ⟨#Hstep, Hinv⟩; iapply (LCfgWP_loop κ γt γf TermPost tid F header Inv exits)
  · iexact Hstep
  · ipureintro; exact hcur
  · iexact Hinv

/-- One-step `LCfgWP` combinator for **tracked** fresh `Statement.StorageLive ⟨mkName x⟩`
    with `LLBCLocals` (and `specMapSorted`) threading. -/
theorem lcfg_storageLive_fresh_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (pty : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive ⟨mkName x⟩))
    (hlive : LLBCLocals fr.locals live) (hnotin : llbcHasLocal ⟨mkName x⟩ live = false)
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog) (hfty : fr.func.locals.get ⟨mkName x⟩ = some rty.ty) :
    ▷ iprop(∀ (id : AllocId) (ba : Address),
        let ptr : ThinPointer (BasicProvenance Unit) := { addr := ba, provenance := some (id, ()) }
        let fr' : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly ⟨mkName x⟩ ptr, next_stmt := fr.next_stmt + 1 }
        iprop(⌜0 < ba ∧ al.isAligned ba = true ∧ SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          LLBCLocals fr'.locals ((⟨mkName x⟩, ptr) :: live)⌝ -∗
        localPlace T fr' x id ba rty.ty sz al -∗ locOwn (GF := GF) γf (.alloc id) pty .bot -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hcont; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageLive ⟨mkName x⟩) hblk hne hstmt); inext
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsl := lstmt_storageLive_fresh_sorted κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr x pty rfl hlive.sorted hres hlay hwf hfty (hlive.get_none hnotin) $$ []; · itrivial
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%id, %ba, %⟨hgt, hal, hinb, _, _, hth⟩, Hloc, Hown⟩; subst hth
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := ba, provenance := some (id, ()) }
  let fr_pre : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly ⟨mkName x⟩ ptr }
  let fr' : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly ⟨mkName x⟩ ptr, next_stmt := fr.next_stmt + 1 }
  iexists callers, fr_pre; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  have hloc' : localPlace (GF := GF) T fr' x id ba rty.ty sz al = localPlace (GF := GF) T fr_pre x id ba rty.ty sz al := rfl
  rw [← hloc']; iapply Hcont $$ %id %ba [] Hloc Hown; ipureintro; exact ⟨hgt, hal, hinb, (hlive.insert_fresh ptr hnotin).2⟩

/-- One-step `LCfgWP` combinator for **tracked** `Statement.StorageDead ⟨mkName x⟩`
    with `specMapSorted` threading. -/
theorem lcfg_storageDead_uninit_sorted (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (pty : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align} (id : AllocId) (ba : Address)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals) (hres : κ.resolvePoly? pty false 64 = .ok rty) :
    ▷ (localPlace T fr x id ba rty.ty sz al ∗ locOwn (GF := GF) γf (.alloc id) pty .bot ∗
        iprop(∀ locals', let fr' : StackFrame (BasicMem T) := { fr with locals := locals', next_stmt := fr.next_stmt + 1 }
          iprop(⌜fr.locals.remove ⟨mkName x⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
            LLBC.IrisExt.specMapSorted locals' ∧ locals'.get ⟨mkName x⟩ = none ∧ (∀ y, y ≠ ⟨mkName x⟩ → locals'.get y = fr.locals.get y)⌝ -∗
          LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageDead ⟨mkName x⟩) hblk hne hstmt); inext
  icases Hstep with ⟨Hloc, Hown, Hcont⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsd := lstmt_storageDead_uninit_sorted κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) self callers fr x pty id ba rfl hsorted hres $$ Hloc Hown
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsd
  iintro %th1 ⟨%locals', %⟨hrem, hsort', hnone, hne_get, hth⟩⟩; subst hth
  iexists callers, { fr with locals := locals' }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hcont $$ %locals'; ipureintro; exact ⟨hrem, hsort', hnone, hne_get⟩

/-- One-step `LCfgWP` combinator for **tracked** `Statement.StorageDead ⟨mkName x⟩`
    threading `LLBCLocals` via `hlive.sorted` and `hlive.remove`. -/
theorem lcfg_storageDead_uninit_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (pty : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    {fr_loc : StackFrame (BasicMem T)}
    (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) {live rest : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hlive : LLBCLocals fr.locals live) (hmem : (⟨mkName x⟩, ptr) ∈ live)
    (hrem_list : llbcRemoveLocal ⟨mkName x⟩ live = rest) (hprov : ptr.provenance = some (id, ()))
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some rty.ty)
    (hres : κ.resolvePoly? pty false 64 = .ok rty) :
    ▷ (locOwn (GF := GF) γf (.alloc id) pty .bot ∗ localPlace T fr_loc x id ptr.addr rty.ty sz al ∗
        (∀ locals', ⌜LLBCLocals locals' rest⌝ -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨locals', hrem, hlive'⟩ := hlive.remove hmem; have hlive_rest : LLBCLocals locals' rest := hrem_list ▸ hlive'
  have hptr_eq : ({ addr := ptr.addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)) = ptr := by
    cases ptr; dsimp only at hprov; rw [hprov]
  have hget_fr : fr.locals.get ⟨mkName x⟩ = some { addr := ptr.addr, provenance := some (id, ()) } := by
    rw [hptr_eq]; exact hlive.get hmem
  iintro Hstep; iapply (lcfg_storageDead_uninit_sorted κ γt γf TermPost tid exits callers fr up blk x pty id ptr.addr hblk hne hstmt hlive.sorted hres)
  inext; icases Hstep with ⟨Hown, Hloc, Hcont⟩
  isplitl [Hloc]
  · iunfold localPlace at Hloc; icases Hloc with ⟨_, #Hinfo⟩
    unfold localPlace; isplitr; · (ipureintro; exact ⟨hfty, hget_fr⟩)
    · iexact Hinfo
  isplitl [Hown]; · iexact Hown
  iintro %locals1 %⟨hrem1, _⟩
  rw [hptr_eq, hrem] at hrem1; cases hrem1; iapply Hcont $$ %locals'; ipureintro; exact hlive_rest

/-- One-step `LCfgWP` combinator for **raw** fresh `Statement.StorageLive loc`
    with `LLBCLocals` (and `specMapSorted`) threading. -/
theorem lcfg_storageLive_raw_fresh_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))} (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc))
    (hlive : LLBCLocals fr.locals live) (hnotin : llbcHasLocal loc live = false)
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hwf : ty.Wf T pc.env.prog) :
    ▷ iprop(∀ (id : AllocId) (addr : Address),
        let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
        let fr' : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly loc ptr, next_stmt := fr.next_stmt + 1 }
        iprop(⌜addr > 0 ∧ al.isAligned addr = true ∧ SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          LLBCLocals fr'.locals ((loc, ptr) :: live)⌝ -∗
        stackSlotTok T id .Stack addr sz al -∗ live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hcont; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageLive loc) hblk hne hstmt); inext
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr loc ty sz al rfl hlive.sorted hfty hlay hwf (hlive.get_none hnotin) $$ []; · itrivial
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%id, %addr, %⟨hgt, hal, hinb, _, _, _, hth⟩, Htok, Hun⟩; subst hth
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
  iexists callers, { fr with locals := fr.locals.insertOnly loc ptr }; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hcont $$ %id %addr [] Htok Hun; ipureintro; exact ⟨hgt, hal, hinb, (hlive.insert_fresh ptr hnotin).2⟩

/-- One-step `LCfgWP` combinator for **raw** reuse `Statement.StorageLive loc` (uninitialized slot)
    threading `LLBCLocals` via `LLBCLocals.insert_reuse`. -/
theorem lcfg_storageLive_raw_reuse_uninit_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) {live rest : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc)) (hlive : LLBCLocals fr.locals live)
    (hmem : (loc, old_ptr) ∈ live) (hrem_list : llbcRemoveLocal loc live = rest) (hfty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hwf : ty.Wf T pc.env.prog) (hprov : old_ptr.provenance = some (old_id, ())) :
    ▷ (stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
        live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ∗
        iprop(∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          let fr' : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly loc new_ptr, next_stmt := fr.next_stmt + 1 }
          iprop(⌜new_ptr.provenance = some (new_id, ()) ∧ 0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧ LLBCLocals fr'.locals ((loc, new_ptr) :: rest)⌝ -∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
          LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageLive loc) hblk hne hstmt)
  inext; icases Hstep with ⟨Htok, Hun, Hcont⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsl := lstmt_storageLive_raw_reuse_uninit_sorted κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr loc ty sz al old_ptr old_id rfl hlive.sorted hfty hlay hwf (hlive.get hmem) hprov $$ [Htok Hun]
  · iframe Htok Hun
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, _, _, _, hth⟩, Htok', Hun'⟩; subst hth
  iexists callers, { fr with locals := fr.locals.insertOnly loc new_ptr }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hcont $$ %new_id %new_ptr [] Htok' Hun'; ipureintro; refine ⟨hnp, hgt, hal, hinb, ?_⟩
  rw [← hrem_list]; exact (hlive.insert_reuse new_ptr hmem).2

/-- One-step `LCfgWP` combinator for **raw** reuse `Statement.StorageLive loc` (initialized slot)
    threading `LLBCLocals` via `LLBCLocals.insert_reuse`. -/
theorem lcfg_storageLive_raw_reuse_live_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    {live rest : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc)) (hlive : LLBCLocals fr.locals live)
    (hmem : (loc, old_ptr) ∈ live) (hrem_list : llbcRemoveLocal loc live = rest) (hfty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hwf : ty.Wf T pc.env.prog) (hprov : old_ptr.provenance = some (old_id, ())) :
    ▷ (stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
        live_place_pts T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ∗
        iprop(∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          let fr' : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly loc new_ptr, next_stmt := fr.next_stmt + 1 }
          iprop(⌜new_ptr.provenance = some (new_id, ()) ∧ 0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧ LLBCLocals fr'.locals ((loc, new_ptr) :: rest)⌝ -∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
          LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageLive loc) hblk hne hstmt)
  inext; icases Hstep with ⟨Htok, Hpts, Hcont⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsl := lstmt_storageLive_raw_reuse_live_sorted κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr loc ty sz al old_ptr old_id v_old rfl hlive.sorted hfty hlay hwf (hlive.get hmem) hprov $$ [Htok Hpts]
  · iframe Htok Hpts
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, _, _, _, hth⟩, Htok', Hun'⟩; subst hth
  iexists callers, { fr with locals := fr.locals.insertOnly loc new_ptr }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hcont $$ %new_id %new_ptr [] Htok' Hun'; ipureintro; refine ⟨hnp, hgt, hal, hinb, ?_⟩
  rw [← hrem_list]; exact (hlive.insert_reuse new_ptr hmem).2

/-- One-step `LCfgWP` combinator for `Statement.StorageDead ⟨mkName x⟩` when `⟨mkName x⟩`
    is not currently live in `fr.locals`. -/
theorem lcfg_storageDead_none_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (sz : Size) (al : Align) {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty) (hlay : ty.layout? T = some (.Sized sz al))
    (hlive : LLBCLocals fr.locals live) (hnotin : llbcHasLocal ⟨mkName x⟩ live = false) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hcont; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageDead ⟨mkName x⟩) hblk hne hstmt); inext
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsd := lstmt_storageDead_none κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr x ty sz al rfl hfty hlay (hlive.get_none hnotin) $$ []; · itrivial
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsd
  iintro %th1 %hth; subst hth; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iexact Hcont

/-- One-step `LCfgWP` combinator for **raw** `Statement.StorageDead loc` (uninitialized slot)
    with `LLBCLocals` threading. -/
theorem lcfg_storageDead_raw_uninit_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) {live rest : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc)) (hfty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hlive : LLBCLocals fr.locals live) (hmem : (loc, ptr) ∈ live)
    (hrem_list : llbcRemoveLocal loc live = rest) (hprov : ptr.provenance = some (id, ())) :
    ▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (∀ locals', ⌜LLBCLocals locals' rest⌝ -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨locals', hrem, hlive'⟩ := hlive.remove hmem; have hlive_rest : LLBCLocals locals' rest := hrem_list ▸ hlive'
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageDead loc) hblk hne hstmt)
  inext; icases Hstep with ⟨Htok, Hun, Hcont⟩
  have hidx : fr.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsd := lstmt_storageDead_raw_uninit κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr loc ty sz al ptr locals' id rfl hidx hlay hrem hprov $$ [Htok Hun]
  · iframe Htok Hun
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsd
  iintro %th1 %hth; subst hth; iexists callers, { fr with locals := locals' }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hcont $$ %locals'; ipureintro; exact hlive_rest

/-- One-step `LCfgWP` combinator for **raw** `Statement.StorageDead loc` (initialized slot)
    with `LLBCLocals` threading. -/
theorem lcfg_storageDead_raw_live_locals (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) (v : MrValue) {live rest : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc)) (hfty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hlive : LLBCLocals fr.locals live) (hmem : (loc, ptr) ∈ live)
    (hrem_list : llbcRemoveLocal loc live = rest) (hprov : ptr.provenance = some (id, ())) :
    ▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        (∀ locals', ⌜LLBCLocals locals' rest⌝ -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨locals', hrem, hlive'⟩ := hlive.remove hmem; have hlive_rest : LLBCLocals locals' rest := hrem_list ▸ hlive'
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.StorageDead loc) hblk hne hstmt)
  inext; icases Hstep with ⟨Htok, Hpts, Hcont⟩
  have hidx : fr.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hsd := lstmt_storageDead_raw_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F := F) self callers fr loc ty sz al ptr locals' id v rfl hidx hlay hrem hprov $$ [Htok Hpts]
  · iframe Htok Hpts
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsd
  iintro %th1 %hth; subst hth; iexists callers, { fr with locals := locals' }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hcont $$ %locals'; ipureintro; exact hlive_rest

/-- General safe-ref-compatible `LCfgWP` combinator for `Statement.Validate (.Local loc) fnEntry`
    accepting an arbitrary dereferenceability witness `D` (`hDeref`). -/
theorem lcfg_validate_local_safe (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (fnEntry : Bool) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (v : MrValue) (D : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr) (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    ▷ (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
        (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗ D -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.Validate (.Local loc) fnEntry) hblk hne hstmt)
  inext; icases Hstep with ⟨Hpts, HD, Hcont⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (lstmt_validate_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) self (.Local loc) fnEntry _
    iprop(live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hpts', HD', Hcont'⟩
    iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up loc ty ptr hfty hget)
    iexists v, D; isplitr; · (ipureintro; exact ⟨hwf, hwide, ⟨callers, fr, rfl⟩, hDeref⟩)
    isplitl [Hpts']; · iexact Hpts'
    isplitl [HD']; · iexact HD'
    iintro ⟨Hpts'', HD''⟩; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hcont' $$ Hpts'' HD''
  · iframe Hpts HD Hcont

/-- Safe-pointer (`&T`/`&mut T`/`Box<T>`) specialization of `lcfg_validate_local_safe`. -/
theorem lcfg_validate_local_ref (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (fnEntry : Bool) (ptr_ty : PtrType) (pointee : PointeeInfo)
    (ptr : ThinPointer (BasicProvenance Unit)) (p : MrPlace) (dq : DFrac)
    (v_pt : MrValue) (pointee_ty : Ty) (sz : Size) (al : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some (.Ptr ptr_ty)) (hget : fr.locals.get loc = some ptr)
    (hwf : (Ty.Ptr ptr_ty).Wf T pc.env.prog) (hsp : ptr_ty.safePointee = some pointee)
    (hsz : pc.env.computeSize pointee.layout p.ptr.metadata = .ret sz) (hlay : pointee_ty.layout? T = some (.Sized sz al)) :
    ▷ (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr ptr_ty) ∗
        live_place_pts T pc.env p dq v_pt pointee_ty ∗ live_place_inbounds T p sz ∗
        (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr ptr_ty) -∗
          live_place_pts T pc.env p dq v_pt pointee_ty -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hDeref : iprop(live_place_pts T pc.env p dq v_pt pointee_ty ∗ live_place_inbounds T p sz) ⊢
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr ptr_ty)).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts T pc.env p dq v_pt pointee_ty ∗ live_place_inbounds T p sz) }} := by
    iintro ⟨Hpt, #Hinb⟩
    ihave Hdf := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env p dq v_pt pointee_ty ptr_ty pointee sz al hsp hsz hlay $$ [Hpt]
    · iframe Hpt Hinb
    iapply wpi_wand $$ Hdf; iintro %_ Hpt'; iframe Hpt' Hinb
  iintro ⟨Hpts, Hpt, #Hinb, Hcont⟩
  iapply (lcfg_validate_local_safe hwide κ γt γf TermPost tid exits callers fr up blk loc fnEntry (.Ptr ptr_ty) ptr (.Ptr p.ptr)
    iprop(live_place_pts T pc.env p dq v_pt pointee_ty ∗ live_place_inbounds T p sz) hblk hne hstmt hfty hget hwf hDeref)
  inext; isplitl [Hpts]; · iexact Hpts
  isplitl [Hpt]; · iframe Hpt Hinb
  iintro Hpts' ⟨Hpt', _⟩; iapply Hcont $$ Hpts' Hpt'

/-- One-step `LCfgWP` combinator for `Statement.Validate (.Local loc) fnEntry` on a `noSafePtrs` local. -/
theorem lcfg_validate_local_noSafePtrs (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (fnEntry : Bool) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.Validate (.Local loc) fnEntry) hblk hne hstmt)
  inext; icases Hstep with ⟨Hpts, Hcont⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (lstmt_validate_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) self (.Local loc) fnEntry _
    iprop(live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hpts', Hcont'⟩
    iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up loc ty ptr hfty hget)
    iexists v; isplitr; · (ipureintro; exact ⟨hwf, hwide, hno, ⟨callers, fr, rfl⟩⟩)
    isplitl [Hpts']; · iexact Hpts'
    iintro Hpts''; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hcont' $$ Hpts''
  · iframe Hpts Hcont

/-! ### 2.2 `Assign` & Compositional `LValWP` Combinators -/

/-- One-step `LCfgWP` combinator for `.Assign (.Local dst) src` into an **uninitialized** local `dst`,
    leaving only an `LValWP` obligation for `src`. -/
theorem lcfg_assign_local_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (src : ValueExpr) (dst_ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) src))
    (hfty : fr.func.locals.get dst = some dst_ty) (hget : fr.locals.get dst = some ptr) (hwf : dst_ty.Wf T pc.env.prog) :
    ▷ (live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) dst_ty ∗
        LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } src
          (fun v ty_src => iprop(⌜ty_src = dst_ty⌝ ∗ val_valid T pc.env v dst_ty ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v dst_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hstep; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.Assign (.Local dst) src) hblk hne hstmt)
  inext; icases Hstep with ⟨Hun, Hval⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (lstmt_assign_uninit_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) self (.Local dst) src _
    iprop(live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) dst_ty ∗
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self src
        (fun v ty_src => iprop(⌜ty_src = dst_ty⌝ ∗ val_valid T pc.env v dst_ty ∗
          (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v dst_ty -∗
            LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))))
  · iintro ⟨Hun', Hval'⟩
    iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up dst dst_ty ptr hfty hget)
    iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun'] Hval'
    iintro %v %ty_src ⟨%hty_eq, #Hv, Hcont⟩; isplitr; · (ipureintro; exact ⟨hty_eq.symm, hwide, hwf⟩)
    isplitl [Hun']; · iexact Hun'
    isplitr; · iexact Hv
    iintro Hpts; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hcont $$ Hpts
  · iframe Hun Hval

/-- One-step `LCfgWP` combinator for `.Assign (.Local dst) src` overwriting an **initialized**
    local `dst`, leaving only an `LValWP` obligation for `src`. -/
theorem lcfg_assign_local_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (src : ValueExpr) (dst_ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (v_old : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) src))
    (hfty : fr.func.locals.get dst = some dst_ty) (hget : fr.locals.get dst = some ptr) (hwf : dst_ty.Wf T pc.env.prog) :
    ▷ (LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } src
          (fun v ty_src => iprop(⌜ty_src = dst_ty⌝ ∗ val_valid T pc.env v dst_ty ∗
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v_old dst_ty ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v dst_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hval; iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk (.Assign (.Local dst) src) hblk hne hstmt); inext
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (lstmt_assign_uninit_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) self (.Local dst) src _
    iprop(LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self src
      (fun v ty_src => iprop(⌜ty_src = dst_ty⌝ ∗ val_valid T pc.env v dst_ty ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v_old dst_ty ∗
        (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v dst_ty -∗
          LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))))
  · iintro Hval'
    iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up dst dst_ty ptr hfty hget)
    iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hval'
    iintro %v %ty_src ⟨%hty_eq, #Hv, Hpts_old, Hcont⟩; isplitr; · (ipureintro; exact ⟨hty_eq.symm, hwide, hwf⟩)
    isplitl [Hpts_old]; · iapply live_place_pts_to_uninit pc.env _ (.own 1) v_old dst_ty $$ Hpts_old
    isplitr; · iexact Hv
    iintro Hpts; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hcont $$ Hpts
  · iexact Hval

/-- Compositional `LValWP` step for `.Constant (.Int i) ty`. -/
theorem lval_step_const_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) (i : Int) (ty : Ty) (Φ : MrValue → Ty → IProp GF) :
    Φ (.Int i) ty ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.Int i) ty) Φ := by
  iintro HΦ; ihave Hc := lval_const_int κ γt γf SpawnOblig TermPost tid (E := E) (F := F) self i ty $$ []; · itrivial
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HΦ] Hc; iintro %mv %mty %⟨hmv, hmty⟩; subst hmv hmty; iexact HΦ

/-- Compositional `LValWP` step for `.Constant (.Bool b) ty`. -/
theorem lval_step_const_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) (b : Bool) (ty : Ty) (Φ : MrValue → Ty → IProp GF) :
    Φ (.Bool b) ty ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.Bool b) ty) Φ := by
  iintro HΦ; ihave Hc := lval_const_bool κ γt γf SpawnOblig TermPost tid (E := E) (F := F) self b ty $$ []; · itrivial
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HΦ] Hc; iintro %mv %mty %⟨hmv, hmty⟩; subst hmv hmty; iexact HΦ

/-- Compositional `LValWP` step for `.Tuple [] MiniRust.unitTy`. -/
theorem lval_step_unit_tuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) (Φ : MrValue → Ty → IProp GF) :
    Φ unitValue MiniRust.unitTy ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Tuple [] MiniRust.unitTy) Φ := by
  iintro HΦ; iapply (lval_tuple κ γt γf SpawnOblig TermPost tid self [] MiniRust.unitTy Φ (Φ unitValue MiniRust.unitTy))
  · iintro HΦ'; ihave Hnil := LValListWP_nil κ γt γf SpawnOblig NoErrPost tid (E := E) (F := F) self $$ []; · itrivial
    iapply (LValListWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [HΦ'] Hnil; iintro %mvs %hmvs; subst hmvs
    have hunit : (Value.Tuple [] : MrValue) = unitValue := rfl; rw [hunit]; iexact HΦ'
  · iexact HΦ

/-- Compositional `LValWP` step for `.Load (.Local loc)` on any `noSafePtrs` local,
    preserving `live_place_pts` and exposing `val_valid T pc.env v ty`. -/
theorem lval_step_load_local_noSafePtrs (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (v : MrValue) (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) (Φ : MrValue → Ty → IProp GF) :
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty -∗ val_valid T pc.env v ty -∗ Φ v ty) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Local loc)) Φ := by
  iintro ⟨Hpts, Hcont⟩; let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (lval_load_noSafePtrs_live κ γt γf SpawnOblig TermPost tid self (.Local loc) Φ
    iprop(live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty -∗ val_valid T pc.env v ty -∗ Φ v ty)))
  · iintro ⟨Hpts', Hcont'⟩; iapply (evalPlace_local_wp κ γt γf SpawnOblig NoErrPost tid callers fr up loc ty ptr hfty hget)
    iexists dq, v; isplitr; · (ipureintro; exact ⟨hwf, hno⟩)
    isplitl [Hpts']; · iexact Hpts'
    iintro Hpts''; icases live_place_pts_extract_val_valid pc.env _ dq v ty $$ Hpts'' with ⟨Hpts''', #Hv⟩; iapply Hcont' $$ Hpts''' Hv
  · iframe Hpts Hcont

/-- Compositional `LValWP` step for `.Load (.Field (.Local s) (Int.ofNat field))` on a sized
    tuple/struct local with `noSafePtrs` field type, preserving `live_place_pts` on `s`
    and exposing `val_valid T pc.env v_f field_ty`. -/
theorem lval_step_load_field_local_noSafePtrs (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout) (vals : List MrValue)
    (field : Nat) (foff : Offset) (field_ty : Ty) (totalSz fieldSz : Size) (totalAl fieldAl : Align)
    (dq : DFrac) (v_f : MrValue) (hfty : fr.func.locals.get s = some (.Tuple sized_fields headLay none))
    (hget : fr.locals.get s = some s_ptr) (hfield : sized_fields[field]? = some (foff, field_ty))
    (hval_get : vals[field]? = some v_f) (hwf_tup : (Ty.Tuple sized_fields headLay none).Wf T pc.env.prog)
    (hwf_fld : field_ty.Wf T pc.env.prog) (hno : field_ty.hasNoSafePtrs = true)
    (hlay_tot : (Ty.Tuple sized_fields headLay none).layout? T = some (.Sized totalSz totalAl))
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl)) (hle : foff.raw ≤ totalSz.raw)
    (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds (s_ptr.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (s_ptr.addr + f.1.bytes) = true)
    (Φ : MrValue → Ty → IProp GF) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true }; let tupTy := Ty.Tuple sized_fields headLay none
    live_place_pts T pc.env root dq (.Tuple vals) tupTy ∗ live_place_inbounds T root totalSz ∗
      (live_place_pts T pc.env root dq (.Tuple vals) tupTy -∗ val_valid T pc.env v_f field_ty -∗ Φ v_f field_ty) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Field (.Local s) (Int.ofNat field))) Φ := by
  intro root tupTy; let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lval_load_noSafePtrs_live κ γt γf SpawnOblig TermPost tid self (.Field (.Local s) (Int.ofNat field)) Φ _ ?_
  iintro ⟨Hs, #Hinb, Hcont⟩
  iapply (lplace_field_sized κ γt γf SpawnOblig NoErrPost tid self (.Local s) (Int.ofNat field) _
    iprop(live_place_pts T pc.env root dq (.Tuple vals) tupTy ∗ live_place_inbounds T root totalSz ∗
      (live_place_pts T pc.env root dq (.Tuple vals) tupTy -∗ val_valid T pc.env v_f field_ty -∗ Φ v_f field_ty)))
  · iintro ⟨Hs', #Hinb', Hcont'⟩; iapply (evalPlace_local_wp κ γt γf SpawnOblig NoErrPost tid callers fr up s tupTy s_ptr hfty hget)
    have hacc := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) pc.env root dq (.Tuple vals) tupTy totalSz totalAl Size.ZERO foff hlay_tot (by simp [Size.ZERO]; exact hle)
    icases hacc $$ [Hs'] with ⟨%dq_a, Hraw, Halive, Hclose⟩; · iframe Hs' Hinb'
    have hlt : Int.ofNat field < SpecList.len sized_fields := by have ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hfield; simp [SpecList.len]; exact hlt'
    have hidx : SpecList.indexAtM sized_fields (Int.ofNat field) = .ret (foff, field_ty) := by simp [SpecList.indexAtM, hfield]; rfl
    have hlay_tot_r := Ty.layout_eq_ret_of_layout? T tupTy (.Sized totalSz totalAl) hlay_tot
    have hlay_fld_r := Ty.layout_eq_ret_of_layout? T field_ty (.Sized fieldSz fieldAl) hlay_fld
    have hcomp_sz : pc.env.computeSize (.Sized totalSz totalAl) root.ptr.metadata = .ret totalSz := by simp [GlobalEnv.computeSize, root, ThinPointer.widen]; rfl
    have hplace_zero : (placeOffset root Size.ZERO).ptr.thin_pointer = root.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
    iexists sized_fields, headLay, none, foff, field_ty, (.Sized totalSz totalAl), totalSz, fieldSz, fieldAl, dq_a
    isplitr; · (ipureintro; exact ⟨rfl, Int.natCast_nonneg field, hlt, hidx, hlay_tot_r, hcomp_sz, hle, hlay_fld_r, hinb_off, hinb_addr⟩)
    isplitl [Halive]; · (rw [← hplace_zero]; iexact Halive)
    iintro Halive'
    have hcast : (ptr_inbounds_alive T root.ptr.thin_pointer foff.bytes dq_a : IProp GF) ⊢ ptr_inbounds_alive T (placeOffset root Size.ZERO).ptr.thin_pointer foff.bytes dq_a := by rw [hplace_zero]
    ihave Halive'' := hcast $$ Halive'; ihave Hs'' := Hclose $$ Hraw Halive''
    have hfacc := live_place_pts_tuple_field_acc_read (GF := GF) pc.env root dq vals sized_fields headLay field foff field_ty hwf_tup haligned hfield
    icases hfacc $$ Hs'' with ⟨%vi, %hvi, Hfld, Hclose_f⟩
    have hveq : vi = v_f := by rw [hval_get] at hvi; cases hvi; rfl
    subst hveq; iexists dq, vi; isplitr; · (ipureintro; exact ⟨hwf_fld, hno⟩)
    isplitl [Hfld]; · iexact Hfld
    iintro Hfld'; icases live_place_pts_extract_val_valid pc.env _ dq vi field_ty $$ Hfld' with ⟨Hfld'', #Hv⟩
    iapply Hcont' $$ (Hclose_f $$ Hfld'') Hv
  · iframe Hs Hinb Hcont

/-- Compositional `LValWP` step for `.BinOp (.Int op) left right`. -/
theorem lval_step_binOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T)) (op : IntBinOp) (left right : ValueExpr) (Φ : MrValue → Ty → IProp GF) :
    LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
      (fun lv lty => LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
        (fun rv _ => iprop(∃ l r res int_ty, ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧ GlobalEnv.evalIntBinOp op l r int_ty = .ret (.ok res)⌝ ∗
          Φ (.Int (int_ty.bringInBounds res)) (.Int int_ty)))) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Int op) left right) Φ :=
  lval_binOp_int κ γt γf SpawnOblig TermPost tid self op left right Φ _ .rfl

/-- Compositional `LValWP` step for `.BinOp (.IntWithOverflow op) left right`. -/
theorem lval_step_binOp_intWithOverflow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T)) (op : IntBinOpWithOverflow) (left right : ValueExpr) (Φ : MrValue → Ty → IProp GF) :
    LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
      (fun lv lty => LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
        (fun rv _ => iprop(∃ l r int_ty ty, ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧ int_ty.withOverflow T = .ret ty⌝ ∗
          let raw := match op with | .Add => l + r | .Sub => l - r | .Mul => l * r
          Φ (.Tuple [.Int (int_ty.bringInBounds raw), .Bool (!int_ty.canRepresent raw)]) ty))) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.IntWithOverflow op) left right) Φ :=
  lval_binOp_intWithOverflow κ γt γf SpawnOblig TermPost tid self op left right Φ _ .rfl

/-- Compositional `LValWP` step for `.BinOp (.Rel op) left right` on integers (`op ≠ .Cmp`). -/
theorem lval_step_binOp_rel_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (hne : rel_op ≠ .Cmp) (Φ : MrValue → Ty → IProp GF) :
    LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
      (fun lv lty => LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
        (fun rv _ => iprop(∃ int_ty l r, ⌜lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r⌝ ∗ Φ (.Bool (evalIntRelBool rel_op l r)) .Bool))) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_binOp_rel_int κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self rel_op left right Φ _ ?_
  iintro H; iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H; iintro %lv %lty Hr
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hr; iintro %rv %rty ⟨%int_ty, %l, %r, %hp, HΦ⟩
  iexists int_ty, l, r; isplitr; · ipureintro; exact hp
  rw [evalRelOp_compare_int rel_op l r hne]; iexact HΦ

/-! ### 2.3 Terminators: `Switch`, `Assume`, `PrintStdout`, `Call`, & `Return` -/

/-- General boolean-branching `Switch` rule in `LCfgWP` for Charon's
    `Terminator.Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) condExpr)` on arbitrary `condExpr`. -/
theorem lcfg_switch_bool_transmute_val (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (condExpr : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName) (trueBb falseBb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) condExpr) cases fallback)
    (h0 : (cases.get 0).getD fallback = falseBb) (h1 : (cases.get 1).getD fallback = trueBb) (P : IProp GF)
    (hval : P ⊢@{IProp GF} LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } condExpr
      (fun v ty => iprop(∃ b : Bool, ⌜v = .Bool b ∧ ty = .Bool⌝ ∗
        ((⌜b = true⌝ -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock trueBb], state := .Enabled, unwind_payloads := up }) ∧
         (⌜b = false⌝ -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock falseBb], state := .Enabled, unwind_payloads := up }))))) :
    ▷ P ⊢@{IProp GF} LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_switch_val κ γt γf TermPost tid exits callers fr up blk _ cases fallback hblk heq hterm P ?_
  iintro HP; dsimp only [u8IntTy]
  iapply (lval_cast_transmute_bool_to_u8 κ γt γf (threadWP pc.env TermPost) NoErrPost tid self condExpr _ P)
  · iintro HP'; ihave H1 := hval $$ HP'; iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
    iintro %v %ty ⟨%b, %hb_eq, Hbranches⟩; iexists b; isplitr; · ipureintro; exact hb_eq
    cases b
    · iexists 0, { stack := callers ++ [fr.jumpToBlock falseBb], state := .Enabled, unwind_payloads := up }
      isplitr; · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [h0]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up falseBb
      · ihave Hfalse := BI.and_elim_r $$ Hbranches; iapply Hfalse; ipureintro; rfl
    · iexists 1, { stack := callers ++ [fr.jumpToBlock trueBb], state := .Enabled, unwind_payloads := up }
      isplitr; · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [h1]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up trueBb
      · ihave Htrue := BI.and_elim_l $$ Hbranches; iapply Htrue; ipureintro; rfl
  · iexact HP

/-- Direct `LValWP`-premise variant of `lcfg_switch_bool_transmute_val` for `llbc_switch_bool_val`. -/
theorem lcfg_switch_bool_transmute_wp (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (condExpr : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName) (trueBb falseBb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) condExpr) cases fallback)
    (h0 : (cases.get 0).getD fallback = falseBb) (h1 : (cases.get 1).getD fallback = trueBb) :
    ▷ LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } condExpr
      (fun v ty => iprop(∃ b : Bool, ⌜v = .Bool b ∧ ty = .Bool⌝ ∗
        ((⌜b = true⌝ -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock trueBb], state := .Enabled, unwind_payloads := up }) ∧
         (⌜b = false⌝ -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock falseBb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_switch_bool_transmute_val κ γt γf TermPost tid exits callers fr up blk condExpr cases fallback trueBb falseBb hblk heq hterm h0 h1 _ (by iintro H; iexact H)

/-- Local-variable specialization of `lcfg_switch_bool_transmute_val`. -/
theorem lcfg_switch_bool_transmute (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (condLoc : LocalName) (cases : SpecMap Int BbName) (fallback : BbName) (trueBb falseBb : BbName)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (b : Bool)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local condLoc))) cases fallback)
    (h0 : (cases.get 0).getD fallback = falseBb) (h1 : (cases.get 1).getD fallback = trueBb)
    (hfty : fr.func.locals.get condLoc = some .Bool) (hget : fr.locals.get condLoc = some ptr) (hwf : Ty.Bool.Wf T pc.env.prog) :
    ▷ (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
        ((⌜b = true⌝ -∗ live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool true) .Bool -∗
            LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock trueBb], state := .Enabled, unwind_payloads := up }) ∧
         (⌜b = false⌝ -∗ live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool false) .Bool -∗
            LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock falseBb], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_switch_bool_transmute_val κ γt γf TermPost tid exits callers fr up blk (.Load (.Local condLoc)) cases fallback trueBb falseBb hblk heq hterm h0 h1 _ ?_
  iintro ⟨Hcond, Hbranches⟩
  iapply (lval_step_load_local_noSafePtrs κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up condLoc .Bool ptr dq (.Bool b) hfty hget hwf (by unfold Ty.hasNoSafePtrs; rfl))
  isplitl [Hcond]; · iexact Hcond
  iintro Hcond' _; iexists b; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  cases b
  · isplit <;> iintro %heq_b
    · cases heq_b
    · ihave Hfalse := BI.and_elim_r $$ Hbranches; iapply Hfalse $$ [] Hcond'; ipureintro; rfl
  · isplit <;> iintro %heq_b
    · ihave Htrue := BI.and_elim_l $$ Hbranches; iapply Htrue $$ [] Hcond'; ipureintro; rfl
    · cases heq_b

/-- Direct `Terminator.Intrinsic .Assume` rule in `LCfgWP` for a single boolean `ValueExpr`
    and local unit destination `.Local retLoc`. -/
theorem lcfg_assume_bool (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (condExpr : ValueExpr) (retLoc : LocalName) (nb : BbName) (retPtr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Assume [condExpr] (.Local retLoc) (some nb))
    (hfty_ret : fr.func.locals.get retLoc = some MiniRust.unitTy) (hget_ret : fr.locals.get retLoc = some retPtr) (hunit_wf : MiniRust.unitTy.Wf T pc.env.prog) :
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    ▷ (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
        LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self condExpr
          (fun mv _argTy => iprop(∃ b : Bool, ⌜mv = .Bool b ∧ b = true⌝ ∗
            (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
              LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits self := by
  intro self; refine lcfg_intrinsic_assume hwide κ γt γf TermPost tid exits callers fr up blk [condExpr] (.Local retLoc) nb hblk heq hterm hunit_wf _ ?_
  iintro ⟨HretU, Hcond⟩
  iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up retLoc MiniRust.unitTy retPtr hfty_ret hget_ret)
  iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₂ := F) self condExpr [] _
    iprop(live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self condExpr
        (fun mv _ => iprop(∃ b : Bool, ⌜mv = .Bool b ∧ b = true⌝ ∗
          (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
            LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))
  · iintro ⟨HretU', Hcond'⟩; iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [HretU'] Hcond'
    iintro %mv %argTy ⟨%b, %⟨hmv, hb⟩, Hcont⟩
    ihave Hnil := LValTypedListWP_nil κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) self $$ []; · itrivial
    iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [HretU' Hcont] Hnil
    iintro %evalArgs %heval; subst heval; iexists b, argTy; isplitr; · (ipureintro; exact ⟨rfl, by subst hmv; rfl, hb⟩)
    isplitl [HretU']; · iexact HretU'
    iintro %th4 %hjmp Hret_live; rw [Thread.jumpToBlock_append_singleton callers fr .Enabled up nb] at hjmp
    have hth4 := (Specr.ITree.ret.inj hjmp).symm; subst hth4; iapply Hcont $$ Hret_live
  · iframe HretU Hcond

/-- `LCfgWP` rule for `Terminator.Intrinsic .PrintStdout [.Load (.Local loc)] (.Local retLoc) (some nb)`
    for any integer type `it` (including `u64`). -/
theorem lcfg_printStdout_int (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc retLoc : LocalName) (nb : BbName) (it : IntType) (ptr retPtr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (v : Int) (s : String) (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PrintStdout [.Load (.Local loc)] (.Local retLoc) (some nb))
    (hfty : fr.func.locals.get loc = some (.Int it)) (hfty_ret : fr.func.locals.get retLoc = some MiniRust.unitTy)
    (hget : fr.locals.get loc = some ptr) (hget_ret : fr.locals.get retLoc = some retPtr)
    (hwf_it : (Ty.Int it).Wf T pc.env.prog) (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog) :
    ▷ (output_is pc.env.stdout s ∗ live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int v) (.Int it) ∗
        (output_is pc.env.stdout (s ++ toString v ++ "\n") -∗
          live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int v) (.Int it) -∗
          LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_intrinsic_printStdout hwide κ γt γf TermPost tid exits callers fr up blk [.Load (.Local loc)] (.Local retLoc) nb hblk heq hterm hwf_unit s _ ?_
  iintro ⟨Hout, HretU, Hval, Hcont⟩
  iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up retLoc MiniRust.unitTy retPtr hfty_ret hget_ret)
  iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₂ := F) self (.Load (.Local loc)) [] _
    iprop(output_is pc.env.stdout s ∗ live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int v) (.Int it) ∗
      (output_is pc.env.stdout (s ++ toString v ++ "\n") -∗
        live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int v) (.Int it) -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hout', HretU', Hval', Hcont'⟩
    iapply (lval_step_load_local_noSafePtrs κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up loc (.Int it) ptr dq (.Int v) hfty hget hwf_it (by unfold Ty.hasNoSafePtrs; rfl))
    isplitl [Hval']; · iexact Hval'
    iintro Hval'' _; ihave Hnil := LValTypedListWP_nil κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) self $$ []; · itrivial
    iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout' HretU' Hval'' Hcont'] Hnil
    iintro %evalArgs %heval; subst heval
    isplitr; · (ipureintro; refine ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; left; exact ⟨v, rfl⟩⟩)
    isplitl [Hout']; · iexact Hout'
    isplitl [HretU']; · iexact HretU'
    iintro %th4 %hjmp Hout_after Hret_live; rw [Thread.jumpToBlock_append_singleton callers fr .Enabled up nb] at hjmp
    have hth4 := (Specr.ITree.ret.inj hjmp).symm; subst hth4
    have hout_eq : s ++ evalPrintOutput [(.Int v, .Int it)] = s ++ toString v ++ "\n" := by simp [evalPrintOutput, String.append_assoc]
    have hout_cast : (output_is pc.env.stdout (s ++ evalPrintOutput [(.Int v, .Int it)]) : IProp GF) ⊢ output_is pc.env.stdout (s ++ toString v ++ "\n") := by rw [hout_eq]
    ihave Hout_cast := hout_cast $$ Hout_after; iapply Hcont' $$ Hout_cast Hret_live Hval''
  · iframe Hout HretU Hval Hcont

/-- One-step `LCfgWP` combinator for `Terminator.Intrinsic .Abort [] (.Local retLoc) next_block`. -/
theorem lcfg_abort_local (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (retLoc : LocalName) (next_block : Option BbName)
    (ret_ty : Ty) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort [] (.Local retLoc) next_block)
    (hfty : fr.func.locals.get retLoc = some ret_ty) (hget : fr.locals.get retLoc = some ret_ptr) :
    ▷ TermPost .Abort ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpost
  iapply (lcfg_abort κ γt γf TermPost tid (F₁ := F) (F₂ := F) (F₃ := F) exits callers fr up blk [] (.Local retLoc) next_block hblk heq hterm)
  inext
  iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers fr up retLoc ret_ty ret_ptr hfty hget)
  ihave Hnil := LValTypedListWP_nil κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } $$ []; · itrivial
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hpost] Hnil
  iintro %_ %_; iexact Hpost

/-- General function-level `Terminator.Return` combinator in `LCfgWP` taking `LLBCLocals`
    and an explicit `checkValueDerefLang` witness `D` (`hDeref`), supporting `&T`/`&mut T`/`Box<T>`. -/
theorem lcfg_return_live_fn_locals_general (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit)) (fn : Function) (retLoc : LocalName)
    (callee_ty : Ty) (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (Post : MrValue → IProp GF) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfn : fr.func = fn) (hretLoc : fn.ret = retLoc) (hret : fn.locals.get retLoc = some callee_ty)
    (hlive : LLBCLocals fr.locals live) (hmem : (retLoc, ret_local_ptr) ∈ live) (hrem : llbcRemoveLocal retLoc live = rest)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗ stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP pc.env TermPost tid caller_th') ∗
      listSep (live_local_slot_res T pc.env fn) rest ∗ (D -∗ Post ret_val) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hfn hretLoc
  have hloc := hlive.get hmem
  have hperm := hlive.perm_ret rest hmem hrem
  have hmem_e : (fr.func.ret, ret_local_ptr) ∈ fr.locals.entries := hperm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem hmem_e
  have hperm_rest : List.Perm rest (pref ++ suff) := by
    have h1 : List.Perm ((fr.func.ret, ret_local_ptr) :: rest) (pref ++ (fr.func.ret, ret_local_ptr) :: suff) :=
      hperm.symm.trans (by rw [hentries])
    exact (h1.trans List.perm_middle).cons_inv
  rw [List.append_assoc, List.singleton_append]; iintro ⟨HD, Htok, Hret_pts, Hdst, Hcont, Hrest, Hpost_fn⟩
  iapply (lcfg_return_live hwide κ γt γf TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitl [HD]; · iexact HD
  isplitl [Htok]
  · iexists ret_id, ret_sz, ret_al; isplitr; · (ipureintro; exact ⟨hprov, hlay⟩)
    iexact Htok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hrest]; · (iapply (listSep_perm (live_local_slot_res T pc.env fr.func) hperm_rest).mp; iexact Hrest)
  isplitl [Hdst]; · iexact Hdst
  iintro HD' Hpool Hcaller_pts; ihave Hpost := Hpost_fn $$ HD'
  iapply Hcont $$ [] Hpost Hpool Hcaller_pts; ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb

/-- Function-level `Terminator.Return` combinator in `LCfgWP` taking `LLBCLocals fr.locals live` and
    `fn := fr.func` so `fr` unifies cleanly, proving `checkValueDerefLang` for `noSafePtrs` return types. -/
theorem lcfg_return_live_fn_locals (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit)) (fn : Function) (retLoc : LocalName)
    (callee_ty : Ty) (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (Post : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfn : fr.func = fn) (hretLoc : fn.ret = retLoc) (hret : fn.locals.get retLoc = some callee_ty)
    (hlive : LLBCLocals fr.locals live) (hmem : (retLoc, ret_local_ptr) ∈ live) (hrem : llbcRemoveLocal retLoc live = rest)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T pc.env.prog) (hno : callee_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP pc.env TermPost tid caller_th') ∗
      listSep (live_local_slot_res T pc.env fn) rest ∗ Post ret_val ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hret_pts, Hdst, Hcont, Hrest, Hpost⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) ret_val callee_ty $$ Hret_pts with ⟨Hret_pts', #Hv⟩
  have hDeref : val_valid T pc.env ret_val callee_ty ⊢
      WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env ret_val callee_ty }} := by
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
      pc.env ret_val callee_ty hno $$ Hv'
    iapply wpi_wand $$ Hdf; iintro %u _; cases u; iexact Hv'
  iapply (lcfg_return_live_fn_locals_general hwide κ γt γf TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_local_ptr fn retLoc callee_ty ret_val ret_id ret_sz ret_al rest Post
    (val_valid T pc.env ret_val callee_ty) hblk heq hterm hpop hfn hretLoc hret hlive hmem hrem hprov hlay hwf hDeref)
  isplitr; · iexact Hv
  iframe Htok Hret_pts' Hdst Hcont Hrest; iintro _; iexact Hpost

/-- Direct `Terminator.Call` combinator in `LCfgWP` (uninitialized destination `.Local retLoc`)
    evaluating `arguments` directly via `LArgListWP` in the Iris goal (using `lfn_spec`). -/
theorem lcfg_call_direct_uninit_wp (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit)) (ret_ty callee_ret_ty : Ty) {spec : LFnSpec GF}
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn pc.env.prog) (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention) (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true) :
    let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    ▷ (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        lfn_spec pc TermPost callee_fn spec ∗
        LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
          (fun evalArgs => iprop(
            ⌜callee_fn.args.length = evalArgs.length ∧
              (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                ∃ aty, callee_fn.locals.get loc = some aty ∧
                  checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T pc.env.prog)⌝ ∗
            listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗ spec.Pre γt evalArgs ∗
            (∀ ret_val, spec.Post γt ret_val -∗
              live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits self := by
  intro self
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) nb ub callee_fn spec _ hbb hlen_stmts hterm ?_
  iintro ⟨Hun, #Hspec, Hargs⟩
  iapply (evalPlace_local_wp κ γt γf (threadWP pc.env TermPost) NoErrPost tid callers caller_fr up retLoc ret_ty retPtr hfty_ret hget_ret)
  isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  isplitl [Hun]; · iexact Hun
  ihave Hfn := lval_const_fnPointer κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) self fnName fnPtrTy fnPtr hfn_ptr $$ []; · itrivial
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hargs] Hfn
  iintro %cval %cty ⟨%hcval, _⟩; subst hcval
  isplitr; · (ipureintro; exact hfn_from)
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
  iintro %evalArgs ⟨%⟨hlen_args, hcompat_args⟩, Hvals, Hpre, Hcont⟩
  iexists callee_ret_ty; isplitr; · (ipureintro; exact ⟨hwf_fn, hvsz, hconv, hcal_ret, hret_compat, hlen_args, hcompat_args⟩)
  isplitl [Hvals]; · iexact Hvals
  isplitr [Hpre Hcont]; · iexact Hspec
  isplitl [Hpre]; · iexact Hpre
  iintro %ret_val %caller_th' %hjmp Hpost Hpts
  rw [Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb] at hjmp
  have hth_eq := (Specr.ITree.ret.inj hjmp).symm; subst hth_eq; iapply Hcont $$ Hpost Hpts

/-- Direct `Terminator.Call` combinator in `LCfgWP` (dest-deinit-first on live `.Local retLoc`)
    evaluating `arguments` directly via `LArgListWP` in the Iris goal (using `lfn_spec`). -/
theorem lcfg_call_direct_live_wp (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty) {v_old : MrValue} {spec : LFnSpec GF}
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn pc.env.prog) (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention) (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true) :
    let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    ▷ (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) v_old ret_ty ∗
        lfn_spec pc TermPost callee_fn spec ∗
        LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
          (fun evalArgs => iprop(
            ⌜callee_fn.args.length = evalArgs.length ∧
              (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                ∃ aty, callee_fn.locals.get loc = some aty ∧
                  checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T pc.env.prog)⌝ ∗
            listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗ spec.Pre γt evalArgs ∗
            (∀ ret_val, spec.Post γt ret_val -∗
              live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits self := by
  intro self; iintro Hpre
  iapply (lcfg_call_direct_uninit_wp hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName fnPtrTy caller_conv arguments retLoc nb ub callee_fn fnPtr retPtr ret_ty callee_ret_ty (spec := spec)
    hbb hlen_stmts hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret hret_compat)
  inext; icases Hpre with ⟨Hpts, Hrest⟩
  isplitl [Hpts]; · iapply live_place_pts_to_uninit pc.env _ (.own 1) v_old ret_ty $$ Hpts
  · iexact Hrest

/-- `LAllFnSpecs`-based `Terminator.Call` combinator (uninitialized `.Local retLoc`) evaluating
    `arguments` directly via `LArgListWP` (ideal for recursive / mutually-recursive functions). -/
theorem lcfg_call_spec_uninit_wp (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (specs : FnName → Option (LFnSpec GF)) (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty) {spec : LFnSpec GF}
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn pc.env.prog) (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention) (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true) :
    let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    ▷ (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        LAllFnSpecs pc TermPost specs ∗
        LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
          (fun evalArgs => iprop(
            ⌜callee_fn.args.length = evalArgs.length ∧
              (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                ∃ aty, callee_fn.locals.get loc = some aty ∧
                  checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T pc.env.prog)⌝ ∗
            listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗ spec.Pre γt evalArgs ∗
            (∀ ret_val, spec.Post γt ret_val -∗
              live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits self := by
  intro self; iintro ⟨Hun, #Hall, Hargs⟩
  iapply (lcfg_call_direct_uninit_wp hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName fnPtrTy caller_conv arguments retLoc nb ub callee_fn fnPtr retPtr ret_ty callee_ret_ty (spec := spec)
    hbb hlen_stmts hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret hret_compat)
  inext; isplitl [Hun]; · iexact Hun
  isplitr [Hargs]; · (iapply (LAllFnSpecs_lookup pc TermPost specs hfn_prog hfn_spec); iexact Hall)
  · iexact Hargs

/-- `LAllFnSpecs`-based `Terminator.Call` combinator (live `.Local retLoc`) evaluating
    `arguments` directly via `LArgListWP`. -/
theorem lcfg_call_spec_live_wp (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (specs : FnName → Option (LFnSpec GF)) (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty) {v_old : MrValue} {spec : LFnSpec GF}
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn pc.env.prog) (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention) (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true) :
    let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    ▷ (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) v_old ret_ty ∗
        LAllFnSpecs pc TermPost specs ∗
        LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
          (fun evalArgs => iprop(
            ⌜callee_fn.args.length = evalArgs.length ∧
              (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                ∃ aty, callee_fn.locals.get loc = some aty ∧
                  checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T pc.env.prog)⌝ ∗
            listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗ spec.Pre γt evalArgs ∗
            (∀ ret_val, spec.Post γt ret_val -∗
              live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits self := by
  intro self; iintro ⟨Hpts, #Hall, Hargs⟩
  iapply (lcfg_call_spec_uninit_wp hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName fnPtrTy caller_conv arguments retLoc nb ub specs callee_fn fnPtr retPtr ret_ty callee_ret_ty (spec := spec)
    hbb hlen_stmts hterm hfty_ret hget_ret hfn_prog hfn_spec hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret hret_compat)
  inext; isplitl [Hpts]; · iapply live_place_pts_to_uninit pc.env _ (.own 1) v_old ret_ty $$ Hpts
  isplitr [Hargs]; · iexact Hall
  · iexact Hargs

/-- Direct `Terminator.Call` combinator in `LCfgWP` (uninitialized `.Local retLoc`) taking explicit
    `evalArgs` and an `LArgListWP` proof `hargs` (backward-compatible 5-arg `llbc_call` wrapper). -/
theorem lcfg_call_direct_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty) {spec : LFnSpec GF}
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn pc.env.prog) (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention) (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true)
    (evalArgs : SpecList (MrValue × Ty)) (ArgsPre ArgsPost : IProp GF)
    (hargs : ArgsPre ⊢ LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } arguments
      (fun args' => iprop(⌜args' = evalArgs⌝ ∗ listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
        spec.Pre γt evalArgs ∗ ArgsPost)))
    (hlen_args : callee_fn.args.length = evalArgs.length)
    (hcompat_args : ∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
      ∃ aty, callee_fn.locals.get loc = some aty ∧ checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T pc.env.prog) :
    ▷ (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        lfn_spec pc TermPost callee_fn spec ∗ ArgsPre ∗
        (∀ ret_val, ArgsPost -∗ spec.Post γt ret_val -∗
          live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hun, #Hspec, Hpre_a, Hcont⟩
  iapply (lcfg_call_direct_uninit_wp hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName fnPtrTy caller_conv arguments retLoc nb ub callee_fn fnPtr retPtr ret_ty callee_ret_ty (spec := spec)
    hbb hlen_stmts hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret hret_compat)
  inext; isplitl [Hun]; · iexact Hun
  isplitr [Hpre_a Hcont]; · iexact Hspec
  ihave Hwa := hargs $$ Hpre_a
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [Hcont] Hwa
  iintro %ea ⟨%hea, Hvals, Hpre, Hpost_a⟩; subst hea
  isplitr; · (ipureintro; exact ⟨hlen_args, hcompat_args⟩)
  iframe Hvals Hpre; iintro %ret_val Hpost Hpts; iapply Hcont $$ Hpost_a Hpost Hpts

/-- Direct `Terminator.Call` combinator in `LCfgWP` (live `.Local retLoc`) taking explicit
    `evalArgs` and an `LArgListWP` proof `hargs`. -/
theorem lcfg_call_direct_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty) {v_old : MrValue} {spec : LFnSpec GF}
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn pc.env.prog) (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention) (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true)
    (evalArgs : SpecList (MrValue × Ty)) (ArgsPre ArgsPost : IProp GF)
    (hargs : ArgsPre ⊢ LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } arguments
      (fun args' => iprop(⌜args' = evalArgs⌝ ∗ listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
        spec.Pre γt evalArgs ∗ ArgsPost)))
    (hlen_args : callee_fn.args.length = evalArgs.length)
    (hcompat_args : ∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
      ∃ aty, callee_fn.locals.get loc = some aty ∧ checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T pc.env.prog) :
    ▷ (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) v_old ret_ty ∗
        lfn_spec pc TermPost callee_fn spec ∗ ArgsPre ∗
        (∀ ret_val, ArgsPost -∗ spec.Post γt ret_val -∗
          live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          LCfgWP κ γt γf TermPost tid F exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpts, #Hspec, Hpre_a, Hcont⟩
  iapply (lcfg_call_direct_uninit hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName fnPtrTy caller_conv arguments retLoc nb ub callee_fn fnPtr retPtr ret_ty callee_ret_ty (spec := spec)
    hbb hlen_stmts hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret hret_compat
    evalArgs ArgsPre ArgsPost hargs hlen_args hcompat_args)
  inext; isplitl [Hpts]; · iapply live_place_pts_to_uninit pc.env _ (.own 1) v_old ret_ty $$ Hpts
  iframe Hspec Hpre_a Hcont

/-- Evaluate `.ByValue valExpr` in `LArgListWP` via `LValWP`. -/
theorem largList_byValue (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (valExpr : ValueExpr) (rest : SpecList ArgumentExpr) (Φ : SpecList (MrValue × Ty) → IProp GF) :
    LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self valExpr
      (fun mv mty => LArgListWP κ γt γf SpawnOblig tid F₂ F₃ self rest (fun vs => Φ ((mv, mty) :: vs))) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₃ self (.ByValue valExpr :: rest) Φ := by
  refine LArgListWP_cons κ γt γf SpawnOblig tid (F₂ := F₂) self (.ByValue valExpr) rest Φ _ ?_
  iintro Hval; iapply (larg_byValue κ γt γf SpawnOblig NoErrPost tid); iexact Hval

/-- Evaluate `.ByValue (.Constant (.Int i) ty)` in `LArgListWP`. -/
theorem largList_byValue_const_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (i : Int) (ty : Ty) (rest : SpecList ArgumentExpr) (Φ : SpecList (MrValue × Ty) → IProp GF) :
    LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self rest (fun vs => Φ ((.Int i, ty) :: vs)) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self (.ByValue (.Constant (.Int i) ty) :: rest) Φ := by
  iintro Hrest; iapply (largList_byValue κ γt γf SpawnOblig tid self (.Constant (.Int i) ty) rest Φ)
  iapply lval_step_const_int; iexact Hrest

/-- Evaluate `.ByValue (.Constant (.Bool b) ty)` in `LArgListWP`. -/
theorem largList_byValue_const_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (b : Bool) (ty : Ty) (rest : SpecList ArgumentExpr) (Φ : SpecList (MrValue × Ty) → IProp GF) :
    LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self rest (fun vs => Φ ((.Bool b, ty) :: vs)) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self (.ByValue (.Constant (.Bool b) ty) :: rest) Φ := by
  iintro Hrest; iapply (largList_byValue κ γt γf SpawnOblig tid self (.Constant (.Bool b) ty) rest Φ)
  iapply lval_step_const_bool; iexact Hrest

/-- Evaluate `.InPlace (.Local loc)` on a `noSafePtrs` local in `LArgListWP` (Charon `Operand.Move`),
    consuming `live_place_pts` and providing `live_place_pts_uninit` + `val_valid` to the continuation. -/
theorem largList_inPlace_local_noSafePtrs (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ : CoPset}
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (rest : SpecList ArgumentExpr)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) (Φ : SpecList (MrValue × Ty) → IProp GF) :
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        val_valid T pc.env v ty -∗
        LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self rest (fun vs => Φ ((v, ty) :: vs))) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self (.InPlace (.Local loc) :: rest) Φ := by
  intro self
  iapply (LArgListWP_cons κ γt γf SpawnOblig tid (F₂ := F₁) self _ rest Φ
    iprop(live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        val_valid T pc.env v ty -∗
        LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self rest (fun vs => Φ ((v, ty) :: vs)))))
  iapply (larg_inPlace_noSafePtrs_live κ γt γf SpawnOblig NoErrPost tid self (.Local loc))
  iintro ⟨Hpts, Hrest⟩
  iapply (evalPlace_local_wp κ γt γf SpawnOblig NoErrPost tid callers fr up loc ty ptr hfty hget)
  iexists v; isplitr; · (ipureintro; exact ⟨hwf, hno⟩)
  isplitl [Hpts]; · iexact Hpts
  iintro ⟨Hun, #Hv⟩; iapply Hrest $$ Hun Hv

/-- Evaluate `.ByValue (.Load (.Local loc))` on a `noSafePtrs` local in `LArgListWP`. -/
theorem largList_byValue_load_local_noSafePtrs (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ : CoPset}
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue) (rest : SpecList ArgumentExpr)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) (Φ : SpecList (MrValue × Ty) → IProp GF) :
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty -∗
        val_valid T pc.env v ty -∗
        LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self rest (fun vs => Φ ((v, ty) :: vs))) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self (.ByValue (.Load (.Local loc)) :: rest) Φ := by
  intro self
  iapply (LArgListWP_cons κ γt γf SpawnOblig tid (F₂ := F₁) self _ rest Φ
    iprop(live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty -∗
        val_valid T pc.env v ty -∗
        LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self rest (fun vs => Φ ((v, ty) :: vs)))))
  · iintro ⟨Hpts, Hrest⟩
    iapply (larg_byValue κ γt γf SpawnOblig NoErrPost tid)
    iapply (lval_step_load_local_noSafePtrs κ γt γf SpawnOblig NoErrPost tid callers fr up loc ty ptr dq v hfty hget hwf hno)
    iframe Hpts Hrest

/-- Empty `LArgListWP` helper. -/
theorem largList_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) (Φ : SpecList (MrValue × Ty) → IProp GF) :
    Φ [] ⊢@{IProp GF} LArgListWP κ γt γf SpawnOblig tid F F self [] Φ := by
  iintro HΦ
  ihave Hnil := LArgListWP_nil κ γt γf SpawnOblig tid (F := F) self $$ []; · itrivial
  iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [HΦ] Hnil
  iintro %evalArgs %heval; subst heval; iexact HΦ

/-- Empty `InstCtx` for functions/modules without polymorphic/trait assumptions. -/
abbrev emptyInstCtx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] (pc : ProgCtx T) :
    InstCtx T GF pc (SemCtx.empty (T := T) (GF := GF) (pc := pc)) :=
  { tyArgs := [], constArgs := [], traitArgs := [] }

private theorem thinPtr_eta_prov (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId)
    (hprov : ptr.provenance = some (id, ())) :
    ({ addr := ptr.addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)) = ptr := by
  cases ptr; dsimp only at hprov; rw [hprov]

private theorem u64WithOverflow_specInt_inBounds_mono (a b : Int)
    (hpos : 0 ≤ a) (hle : a ≤ b) (hinb : SpecInt.inBounds b .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds a .Unsigned (Target.ptrSize X86_64) = true := by
  have h1 : (IntType.usizeTy X86_64).canRepresent b = true := hinb
  have h2 : (IntType.usizeTy X86_64).canRepresent a = true := by
    rw [usize_canRepresent_iff (T := X86_64) (hpos := by decide)] at h1 ⊢; omega
  exact h2

end LLBCCombinators

/-- Associative framing helper for `(live_local_slot_res ... ∗ R) ∗ Q` from initialized `live_place_pts`. -/
theorem slot_res_pts_assoc {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fn : Function) (loc : LocalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) (sz : Size) (al : Align)
    (val : MrValue) (ty : Ty) (R Q : IProp GF)
    (hfty : fn.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) val ty ∗ (R ∗ Q) ⊢@{IProp GF}
      (live_local_slot_res T env fn (loc, ptr) ∗ R) ∗ Q := by
  iintro ⟨Htok, Hpts, HR, HQ⟩
  isplitl [Htok Hpts HR]
  · isplitl [Htok Hpts]; · (iapply (live_local_slot_res_of_pts env fn loc ptr id sz al val ty hfty hlay hprov); iframe Htok Hpts)
    · iexact HR
  · iexact HQ

/-- Associative framing helper for `(live_local_slot_res ... ∗ R) ∗ Q` from `live_place_pts_uninit`. -/
theorem slot_res_uninit_assoc {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fn : Function) (loc : LocalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) (sz : Size) (al : Align) (ty : Ty) (R Q : IProp GF)
    (hfty : fn.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗ (R ∗ Q) ⊢@{IProp GF}
      (live_local_slot_res T env fn (loc, ptr) ∗ R) ∗ Q := by
  iintro ⟨Htok, Hun, HR, HQ⟩
  isplitl [Htok Hun HR]
  · isplitl [Htok Hun]; · (iapply (live_local_slot_res_of_uninit env fn loc ptr id sz al ty hfty hlay hprov); iframe Htok Hun)
    · iexact HR
  · iexact HQ

/-- Strip trailing `emp ∗ Q` after canceling all remaining local slots in `llbc_return`. -/
theorem slot_res_emp_left {GF : BundledGFunctors} (Q : IProp GF) : Q ⊢@{IProp GF} emp ∗ Q := by
  iintro HQ; isplitr; · itrivial
  · iexact HQ

/-- Associative framing helper for an already-packed `live_local_slot_res` resource. -/
theorem slot_res_packed_assoc {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fn : Function) (slot : LocalName × ThinPointer (BasicProvenance Unit)) (R Q : IProp GF) :
    live_local_slot_res T env fn slot ∗ (R ∗ Q) ⊢@{IProp GF} (live_local_slot_res T env fn slot ∗ R) ∗ Q := by
  iintro ⟨Hslot, HR, HQ⟩; iframe Hslot HR HQ

/-- `SpecMap Int BbName` lookup helper for Charon two-branch boolean `Switch` (`get 0`). -/
theorem specMap_getD_pair01_0 (b0 b1 fb : BbName) : (({ entries := [(0, b0), (1, b1)] } : SpecMap Int BbName).get 0).getD fb = b0 := rfl
/-- `SpecMap Int BbName` lookup helper for Charon two-branch boolean `Switch` (`get 1`). -/
theorem specMap_getD_pair01_1 (b0 b1 fb : BbName) : (({ entries := [(0, b0), (1, b1)] } : SpecMap Int BbName).get 1).getD fb = b1 := rfl
/-- `SpecMap Int BbName` lookup helper for single-entry `(0, b0)` boolean `Switch` (`get 0`). -/
theorem specMap_getD_single0_0 (b0 fb : BbName) : (({ entries := [(0, b0)] } : SpecMap Int BbName).get 0).getD fb = b0 := rfl
/-- `SpecMap Int BbName` lookup helper for single-entry `(0, b0)` boolean `Switch` (`get 1`). -/
theorem specMap_getD_single0_1 (b0 fb : BbName) : (({ entries := [(0, b0)] } : SpecMap Int BbName).get 1).getD fb = fb := rfl
/-- `SpecMap Int BbName` lookup helper for single-entry `(1, b1)` boolean `Switch` (`get 0`). -/
theorem specMap_getD_single1_0 (b1 fb : BbName) : (({ entries := [(1, b1)] } : SpecMap Int BbName).get 0).getD fb = fb := rfl
/-- `SpecMap Int BbName` lookup helper for single-entry `(1, b1)` boolean `Switch` (`get 1`). -/
theorem specMap_getD_single1_1 (b1 fb : BbName) : (({ entries := [(1, b1)] } : SpecMap Int BbName).get 1).getD fb = b1 := rfl

/-- General `LValWP` load for field `0` (`it`) or `1` (`bool`) of a live local of type
    `intWithOverflowTy it totSz al`, deriving `live_place_inbounds` and exposing `val_valid`. -/
theorem lval_step_load_intWithOverflow_field {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (it : IntType) (totSz : Size) (al : Align)
    (field : Nat) (foff : Offset) (field_ty : Ty) (fieldSz : Size) (fieldAl : Align) (v0 v1 v_f : MrValue)
    (hfty : fr.func.locals.get s = some (intWithOverflowTy it totSz al))
    (hget : fr.locals.get s = some s_ptr) (hprov : s_ptr.provenance = some (id, ()))
    (hpos : 0 < s_ptr.addr) (hal : al.isAligned s_ptr.addr = true)
    (hinb_tot : SpecInt.inBounds (s_ptr.addr + totSz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hwf_tup : (intWithOverflowTy it totSz al).Wf X86_64 pc.env.prog)
    (hlay_tup : (intWithOverflowTy it totSz al).layout? X86_64 = some (.Sized totSz al))
    (hlay_it : (Ty.Int it).layout? X86_64 = some (.Sized it.size al))
    (hfield : ([(Size.ZERO, Ty.Int it), (it.size, Ty.Bool)] : List (Offset × Ty))[field]? = some (foff, field_ty))
    (hval_get : ([v0, v1] : List MrValue)[field]? = some v_f) (hwf_fld : field_ty.Wf X86_64 pc.env.prog)
    (hno : field_ty.hasNoSafePtrs = true) (hlay_fld : field_ty.layout? X86_64 = some (.Sized fieldSz fieldAl))
    (hle : foff.raw ≤ totSz.raw) (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize X86_64) = true)
    (Φ : MrValue → Ty → IProp GF) :
    stackSlotTok X86_64 id .Stack s_ptr.addr totSz al ∗
      live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (intWithOverflowTy it totSz al) ∗
      (stackSlotTok X86_64 id .Stack s_ptr.addr totSz al -∗
        live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (intWithOverflowTy it totSz al) -∗
        val_valid X86_64 pc.env v_f field_ty -∗ Φ v_f field_ty) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Field (.Local s) (Int.ofNat field))) Φ := by
  iintro ⟨Htok, Hpts, Hcont⟩
  have hptr_eq := thinPtr_eta_prov s_ptr id hprov
  icases stackSlotTok_to_live_place_inbounds (T := X86_64) (GF := GF) id .Stack s_ptr.addr totSz al $$ Htok with ⟨Htok', #Hinb⟩
  have hinb' : (live_place_inbounds X86_64 { ptr := ({ addr := s_ptr.addr, provenance := some (id, ()) } :
      ThinPointer (BasicProvenance Unit)).widen none, aligned := true } totSz : IProp GF) ⊢
      live_place_inbounds X86_64 { ptr := s_ptr.widen none, aligned := true } totSz := by rw [hptr_eq]
  ihave #Hinb' := hinb' $$ Hinb
  have haligned : ∀ f ∈ ([(Size.ZERO, Ty.Int it), (it.size, Ty.Bool)] : List (Offset × Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (s_ptr.addr + f.1.bytes) = true := by
    intro f hf fsz fal hlayf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · have hfl : fal = al := by rw [hlay_it] at hlayf; cases hlayf; rfl
      subst hfl; simpa [Size.ZERO, Size.bytes] using hal
    · have hfl : fal = ⟨0⟩ := by rw [ty_layout_bool_X86_64] at hlayf; cases hlayf; rfl
      subst hfl; have hb1 : ({ log2 := 0 } : Align).bytesNat = 1 := rfl
      simp only [Align.isAligned, Align.bytes, hb1, beq_iff_eq]; exact Int.emod_one _
  have hle_bytes : foff.bytes ≤ totSz.bytes := by change (foff.raw : Int) ≤ (totSz.raw : Int); omega
  have hinb_addr := u64WithOverflow_specInt_inBounds_mono (s_ptr.addr + foff.bytes) (s_ptr.addr + totSz.bytes)
    (Int.add_nonneg (Int.le_of_lt hpos) (Int.natCast_nonneg foff.raw)) (Int.add_le_add_left hle_bytes _) hinb_tot
  iapply (lval_step_load_field_local_noSafePtrs κ γt γf SpawnOblig TermPost tid callers fr up
    s s_ptr [(Size.ZERO, Ty.Int it), (it.size, Ty.Bool)] ⟨totSz, al, none⟩
    [v0, v1] field foff field_ty totSz fieldSz al fieldAl (.own 1) v_f
    hfty hget hfield hval_get hwf_tup hwf_fld hno hlay_tup hlay_fld hle hinb_off hinb_addr haligned Φ)
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Hinb'
  iintro Hpts' #Hv; iapply Hcont $$ Htok' Hpts' Hv

/-- Field `0` (`it`) load specialization of `lval_step_load_intWithOverflow_field`. -/
theorem lval_step_load_intWithOverflow_0 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (it : IntType) (totSz : Size) (al : Align) (v0 v1 : MrValue)
    (hfty : fr.func.locals.get s = some (intWithOverflowTy it totSz al))
    (hget : fr.locals.get s = some s_ptr) (hprov : s_ptr.provenance = some (id, ()))
    (hpos : 0 < s_ptr.addr) (hal : al.isAligned s_ptr.addr = true)
    (hinb_tot : SpecInt.inBounds (s_ptr.addr + totSz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hwf_tup : (intWithOverflowTy it totSz al).Wf X86_64 pc.env.prog)
    (hlay_tup : (intWithOverflowTy it totSz al).layout? X86_64 = some (.Sized totSz al))
    (hlay_it : (Ty.Int it).layout? X86_64 = some (.Sized it.size al)) (hwf_it : (Ty.Int it).Wf X86_64 pc.env.prog) (Φ : MrValue → Ty → IProp GF) :
    stackSlotTok X86_64 id .Stack s_ptr.addr totSz al ∗
      live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (intWithOverflowTy it totSz al) ∗
      (stackSlotTok X86_64 id .Stack s_ptr.addr totSz al -∗
        live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (intWithOverflowTy it totSz al) -∗
        val_valid X86_64 pc.env v0 (.Int it) -∗ Φ v0 (.Int it)) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Field (.Local s) 0)) Φ :=
  lval_step_load_intWithOverflow_field κ γt γf SpawnOblig TermPost tid callers fr up
    s s_ptr id it totSz al 0 Size.ZERO (.Int it) it.size al v0 v1 v0
    hfty hget hprov hpos hal hinb_tot hwf_tup hlay_tup hlay_it rfl rfl hwf_it (ty_hasNoSafePtrs_int it) hlay_it (Nat.zero_le _) (by decide) Φ

/-- Field `1` (`Bool`) load specialization of `lval_step_load_intWithOverflow_field`. -/
theorem lval_step_load_intWithOverflow_1 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (it : IntType) (totSz : Size) (al : Align) (v0 v1 : MrValue)
    (hfty : fr.func.locals.get s = some (intWithOverflowTy it totSz al))
    (hget : fr.locals.get s = some s_ptr) (hprov : s_ptr.provenance = some (id, ()))
    (hpos : 0 < s_ptr.addr) (hal : al.isAligned s_ptr.addr = true)
    (hinb_tot : SpecInt.inBounds (s_ptr.addr + totSz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hwf_tup : (intWithOverflowTy it totSz al).Wf X86_64 pc.env.prog)
    (hlay_tup : (intWithOverflowTy it totSz al).layout? X86_64 = some (.Sized totSz al))
    (hlay_it : (Ty.Int it).layout? X86_64 = some (.Sized it.size al))
    (hle : it.size.raw ≤ totSz.raw) (hinb_off : SpecInt.inBounds it.size.bytes .Signed (Target.ptrSize X86_64) = true)
    (Φ : MrValue → Ty → IProp GF) :
    stackSlotTok X86_64 id .Stack s_ptr.addr totSz al ∗
      live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (intWithOverflowTy it totSz al) ∗
      (stackSlotTok X86_64 id .Stack s_ptr.addr totSz al -∗
        live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (intWithOverflowTy it totSz al) -∗
        val_valid X86_64 pc.env v1 .Bool -∗ Φ v1 .Bool) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Field (.Local s) 1)) Φ :=
  lval_step_load_intWithOverflow_field κ γt γf SpawnOblig TermPost tid callers fr up
    s s_ptr id it totSz al 1 it.size .Bool (Size.fromBytesConst 1) ⟨0⟩ v0 v1 v1
    hfty hget hprov hpos hal hinb_tot hwf_tup hlay_tup hlay_it rfl rfl (ty_wf_bool_X86_64 pc.env.prog)
    ty_hasNoSafePtrs_bool ty_layout_bool_X86_64 hle hinb_off Φ

/-- Field `0` (`u64`) load specialization (kept for backward compatibility). -/
theorem lval_step_load_u64WithOverflow_0 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (v0 v1 : MrValue) (hfty : fr.func.locals.get s = some u64WithOverflowTy)
    (hget : fr.locals.get s = some s_ptr) (hprov : s_ptr.provenance = some (id, ()))
    (hpos : 0 < s_ptr.addr) (hal : Align.isAligned ⟨3⟩ s_ptr.addr = true)
    (hinb16 : SpecInt.inBounds (s_ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true) (Φ : MrValue → Ty → IProp GF) :
    stackSlotTok X86_64 id .Stack s_ptr.addr (Size.fromBytesConst 16) ⟨3⟩ ∗
      live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) u64WithOverflowTy ∗
      (stackSlotTok X86_64 id .Stack s_ptr.addr (Size.fromBytesConst 16) ⟨3⟩ -∗
        live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) u64WithOverflowTy -∗
        val_valid X86_64 pc.env v0 u64Ty -∗ Φ v0 u64Ty) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Field (.Local s) 0)) Φ :=
  lval_step_load_intWithOverflow_0 κ γt γf SpawnOblig TermPost tid callers fr up
    s s_ptr id u64IntTy (Size.fromBytesConst 16) ⟨3⟩ v0 v1
    hfty hget hprov hpos hal hinb16 (ty_wf_u64WithOverflow_X86_64 pc.env.prog)
    ty_layout_u64WithOverflow_X86_64 ty_layout_u64_X86_64 (ty_wf_u64_X86_64 pc.env.prog) Φ

/-- Field `1` (`Bool`) load specialization (kept for backward compatibility). -/
theorem lval_step_load_u64WithOverflow_1 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (v0 v1 : MrValue) (hfty : fr.func.locals.get s = some u64WithOverflowTy)
    (hget : fr.locals.get s = some s_ptr) (hprov : s_ptr.provenance = some (id, ()))
    (hpos : 0 < s_ptr.addr) (hal : Align.isAligned ⟨3⟩ s_ptr.addr = true)
    (hinb16 : SpecInt.inBounds (s_ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true) (Φ : MrValue → Ty → IProp GF) :
    stackSlotTok X86_64 id .Stack s_ptr.addr (Size.fromBytesConst 16) ⟨3⟩ ∗
      live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) u64WithOverflowTy ∗
      (stackSlotTok X86_64 id .Stack s_ptr.addr (Size.fromBytesConst 16) ⟨3⟩ -∗
        live_place_pts X86_64 pc.env { ptr := s_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) u64WithOverflowTy -∗
        val_valid X86_64 pc.env v1 .Bool -∗ Φ v1 .Bool) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Load (.Field (.Local s) 1)) Φ :=
  lval_step_load_intWithOverflow_1 κ γt γf SpawnOblig TermPost tid callers fr up
    s s_ptr id u64IntTy (Size.fromBytesConst 16) ⟨3⟩ v0 v1
    hfty hget hprov hpos hal hinb16 (ty_wf_u64WithOverflow_X86_64 pc.env.prog)
    ty_layout_u64WithOverflow_X86_64 ty_layout_u64_X86_64 (by decide) (by decide) Φ

/-- One-argument `.ByValue (.Load (.Local loc))` helper for `lcfg_call_direct_{uninit,live}`. -/
theorem largList_one_byValue_load_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {T : Type} [Target T] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F : CoPset} (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) (spec : LFnSpec GF) :
    (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      val_valid T pc.env v ty ∗ spec.Pre γt [(v, ty)]) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        [.ByValue (.Load (.Local loc))]
        (fun args' => iprop(⌜args' = [(v, ty)]⌝ ∗
          listSep (fun (p : MrValue × Ty) => val_valid T pc.env p.1 p.2) [(v, ty)] ∗
          spec.Pre γt [(v, ty)] ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq v ty)) := by
  iintro ⟨Hpts, #Hv, Hpre⟩
  iapply (largList_byValue_load_local_noSafePtrs κ γt γf SpawnOblig tid callers fr up loc ty ptr dq v [] hfty hget hwf hno)
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts' _; iapply (largList_nil κ γt γf SpawnOblig tid)
  isplitr; · ipureintro; rfl
  isplitr; · (simp [listSep]; isplitl; (· iexact Hv); ipureintro; trivial)
  iframe Hpre Hpts'

/-! ## Section 3: Ergonomic `llbc_*` Tactics & `llbc_steps` -/

/-- Exact left-framing soundness lemma used by `llbc_iframe_exact_left`. -/
theorem llbc_sep_frame_left_of_close {PROP : Type _} [BI PROP] {origE e' Q1 Q2 G : PROP}
    [inst : Iris.ProofMode.FromSep G Q1 Q2] (h1 : origE ⊢ e' ∗ Q1) (h2 : e' ⊢ Q2) : origE ⊢ G :=
  (h1.trans ((BI.sep_mono_left h2).trans BI.sep_comm.mp)).trans inst.1

section ExactFrameElab
open Lean Elab Tactic Meta Iris.ProofMode

/-- Frame ONLY the left conjunct `Q1` of a separating conjunction `Q1 ∗ Q2`, failing cleanly
    (so `first | ...` backtracks) unless `Q1` is completely discharged by framing. -/
scoped elab "llbc_iframe_exact_left" : tactic => do
  ProofModeM.runTactic `llbc_iframe_exact_left fun mvar { prop, bi, hyps, goal, .. } => do
    let q1 ← mkFreshExprMVar prop; let q2 ← mkFreshExprMVar prop
    let fromSepTy ← mkAppM ``Iris.ProofMode.FromSep #[goal, q1, q2]
    let some inst ← synthInstance? fromSepTy | throwIPMError "{goal} is not a separating conjunction"
    let q1 ← instantiateMVars q1; let q2 ← instantiateMVars q2
    let pats ← SelPat.resolve hyps [.spatial, .intuitionistic] .bottomToTop
    let ⟨e', hyps', hframe⟩ ← (← iFrame hyps q1 pats).finishClose
    let m2 ← addBIGoal hyps' q2
    mvar.assign (← mkAppOptM ``llbc_sep_frame_left_of_close #[prop, bi, none, e', q1, q2, goal, inst, hframe, m2])

end ExactFrameElab

/-- Division (`IntBinOp.Div`) helper in `evalIntBinOp` for arbitrary `IntType`. -/
theorem evalIntBinOp_div (a b : Int) (it : IntType) (hbz : b ≠ 0) (htdiv : it.canRepresent (Int.tdiv a b) = true) :
    GlobalEnv.evalIntBinOp .Div a b it = .ret (.ok (Int.tdiv a b)) := by
  simp [GlobalEnv.evalIntBinOp, SpecInt.tdiv, hbz, htdiv]; rfl

/-- Remainder (`IntBinOp.Rem`) helper in `evalIntBinOp` for arbitrary `IntType`. -/
theorem evalIntBinOp_rem (a b : Int) (it : IntType) (hbz : b ≠ 0) (htdiv : it.canRepresent (Int.tdiv a b) = true) :
    GlobalEnv.evalIntBinOp .Rem a b it = .ret (.ok (Int.tmod a b)) := by
  simp [GlobalEnv.evalIntBinOp, SpecInt.tdiv, SpecInt.tmod, hbz, htdiv]; rfl

/-- Discharge `(loc, ptr) ∈ live` for a concrete `LocalName` `loc`, unifying `ptr` if symbolic. -/
syntax "llbc_mem" : tactic
macro_rules
  | `(tactic| llbc_mem) => `(tactic| (first | exact List.mem_cons_self .. | (apply List.mem_cons_of_mem; llbc_mem)))

/-- Discharge `llbcHasLocal loc live = false` when `loc` and the keys of `live` are concrete. -/
macro "llbc_not_mem" : tactic => `(tactic|
  ((repeat (first | exact llbcHasLocal_nil _ | (apply llbcHasLocal_cons_ne _ _ _ _ (by decide)))); done))

/-- Discharge pure LLBC/MiniRust side conditions (block lookup, stmt/terminator index, `LocalName`
    lookup/removal, X86_64 layouts/WF/`hasNoSafePtrs`, ABI compatibility, and simple arithmetic). -/
macro "llbc_side" : tactic => `(tactic|
  (first
    | exact ty_layout_u64_X86_64 | exact ty_layout_u32_X86_64 | exact ty_layout_u16_X86_64 | exact ty_layout_u8_X86_64
    | exact ty_layout_usize_X86_64 | exact ty_layout_i64_X86_64 | exact ty_layout_i32_X86_64 | exact ty_layout_i16_X86_64
    | exact ty_layout_i8_X86_64 | exact ty_layout_isize_X86_64 | exact ty_layout_bool_X86_64 | exact ty_layout_unit_X86_64
    | exact ty_layout_u64WithOverflow_X86_64 | exact ty_layout_u32WithOverflow_X86_64
    | exact ty_layout_i32WithOverflow_X86_64 | exact ty_layout_i64WithOverflow_X86_64
    | (apply ty_layout_thin_ptr_X86_64; decide)
    | rfl | assumption | (dsimp only [SpecMap.get, List.find?]; rfl)
    | (simp only [GlobalEnv.computeSize]; rfl)
    | (simp [GlobalEnv.computeSize, LayoutStrategy.computeSizeAndAlign, ThinPointer.widen]; rfl) | decide
    | (apply curBlock?_append_singleton <;> (first | rfl | decide))
    | exact widePtrWf_X86_64 | exact checkAbiCompatibility_bool_refl | exact checkAbiCompatibility_unit_refl
    | exact checkAbiCompatibility_int_refl _ | (apply checkAbiCompatibility_thin_ptr_refl; decide)
    | exact ty_hasNoSafePtrs_int _ | exact ty_hasNoSafePtrs_bool | exact ty_hasNoSafePtrs_unit
    | exact ty_hasNoSafePtrs_intWithOverflow _ _ _ | (apply ty_layout_intWithOverflow; decide)
    | (unfold Ty.Wf Ty.checkWf IntType.checkWf; rfl) | exact ty_wf_u64ShrRef_X86_64 _
    | (unfold Ty.Wf Ty.checkWf PtrType.checkWf PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf Target.validSize; rfl)
    | (unfold IntType.withOverflow; rfl) | omega))

/-- Enter a function body on an `lfn_wp` (or `lfn_spec`) goal via `lfn_wp_enter_cfg`,
    leaving all entry parameters and Iris resources to be introduced manually. -/
macro "llbc_enter_cfg" : tactic => `(tactic| ((try (unfold lfn_spec; imodintro)); iapply (lfn_wp_enter_cfg (emptyInstCtx _))))

/-- Contextual variant of `llbc_enter_cfg` using `lfn_wp_enter_cfg_ctx` with context `P`. -/
macro "llbc_enter_cfg_ctx" P:term : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro)); iapply (lfn_wp_enter_cfg_ctx (emptyInstCtx _) _ _ _ $P); rotate_left 1; (try iassumption); rotate_left 1))

/-- Enter a function body via `lfn_wp_enter_cfg`, constructing `LLBCLocals` automatically. -/
macro "llbc_enter" Hpre:icasesPatAlts Hret:icasesPatAlts Hargs:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  (llbc_enter_cfg;
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg_ptrs _args _callee_ret_ty _up _hfty_ret hperm _hlen_args _hlen_ptrs hsorted;
   have _hlive := LLBCLocals.of_perm_sorted hsorted hperm;
   iintro ⟨$Hpre, $Hret, $Hargs, $Hdst, $Hcont⟩))

/-- Named variant of `llbc_enter` exposing all entry frame binders explicitly. -/
macro "llbc_enter_named" γt:ident F:ident tid:ident callers:ident caller_fr:ident fr_locals:ident
    nb:ident ub:ident caller_ret_ptr:ident ret_ptr:ident arg_ptrs:ident args:ident callee_ret_ty:ident up:ident "|"
    Hpre:icasesPatAlts Hret:icasesPatAlts Hargs:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  (llbc_enter_cfg;
   intro $γt _γf $F $tid $callers $caller_fr $fr_locals $nb $ub $caller_ret_ptr $ret_ptr $arg_ptrs $args $callee_ret_ty $up _hfty_ret _hperm _hlen_args _hlen_ptrs _hsorted;
   have _hlive := LLBCLocals.of_perm_sorted _hsorted _hperm;
   iintro ⟨$Hpre, $Hret, $Hargs, $Hdst, $Hcont⟩))

/-- Zero-argument specialization of `llbc_enter`. -/
macro "llbc_enter_0arg" Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_0arg (emptyInstCtx _) _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side));
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _ret_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret;
   iintro ⟨$Hpre, $HtokRet, $Hret, $Hdst, $Hcont⟩))

/-- Named variant of `llbc_enter_0arg`. -/
macro "llbc_enter_0arg_named" γt:ident F:ident tid:ident callers:ident caller_fr:ident
    nb:ident ub:ident caller_ret_ptr:ident ret_ptr:ident ret_id:ident up:ident "|"
    Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_0arg (emptyInstCtx _) _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side));
   intro $γt _γf $F $tid $callers $caller_fr _fr_locals $nb $ub $caller_ret_ptr $ret_ptr $ret_id $up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret;
   iintro ⟨$Hpre, $HtokRet, $Hret, $Hdst, $Hcont⟩))

/-- Contextual variant of `llbc_enter_0arg` carrying persistent/Iris hypothesis `P`. -/
macro "llbc_enter_0arg_ctx" P:term "|" HP:icasesPatAlts Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_0arg_ctx (emptyInstCtx _) _ _ _ $P _ _ _ (by llbc_side) (by llbc_side) (by llbc_side));
   rotate_left 1; (try iassumption); rotate_left 1;
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _ret_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret;
   iintro ⟨$HP, $Hpre, $HtokRet, $Hret, $Hdst, $Hcont⟩))

/-- One-argument specialization of `llbc_enter`. -/
macro "llbc_enter_1arg" Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts HtokArg:icasesPatAlts Harg:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_1arg (emptyInstCtx _) _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg_ptr _arg_val _arg_vty _ret_id _arg_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov_arg _hpos_arg _hal_arg _hinb_arg _hcompat_arg;
   iintro ⟨$Hpre, $HtokRet, $Hret, $HtokArg, $Harg, $Hdst, $Hcont⟩))

/-- Named variant of `llbc_enter_1arg` exposing frame binders for `llbc_loop`. -/
macro "llbc_enter_1arg_named" γt:ident F:ident tid:ident callers:ident caller_fr:ident
    nb:ident ub:ident caller_ret_ptr:ident ret_ptr:ident arg_ptr:ident ret_id:ident arg_id:ident up:ident "|"
    Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts HtokArg:icasesPatAlts Harg:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_1arg (emptyInstCtx _) _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   intro $γt _γf $F $tid $callers $caller_fr _fr_locals $nb $ub $caller_ret_ptr $ret_ptr $arg_ptr _arg_val _arg_vty $ret_id $arg_id $up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov_arg _hpos_arg _hal_arg _hinb_arg _hcompat_arg;
   iintro ⟨$Hpre, $HtokRet, $Hret, $HtokArg, $Harg, $Hdst, $Hcont⟩))

/-- Contextual variant of `llbc_enter_1arg` carrying persistent/Iris hypothesis `P`. -/
macro "llbc_enter_1arg_ctx" P:term "|" HP:icasesPatAlts Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts HtokArg:icasesPatAlts Harg:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_1arg_ctx (emptyInstCtx _) _ _ _ $P _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   rotate_left 1; (try iassumption); rotate_left 1;
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg_ptr _arg_val _arg_vty _ret_id _arg_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov_arg _hpos_arg _hal_arg _hinb_arg _hcompat_arg;
   iintro ⟨$HP, $Hpre, $HtokRet, $Hret, $HtokArg, $Harg, $Hdst, $Hcont⟩))

/-- Two-argument specialization of `llbc_enter`. -/
macro "llbc_enter_2arg" Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Htok1:icasesPatAlts Harg1:icasesPatAlts Htok2:icasesPatAlts Harg2:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_2arg (emptyInstCtx _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg1_ptr _arg2_ptr _arg1_val _arg2_val _arg1_vty _arg2_vty _ret_id _arg1_id _arg2_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov1 _hpos1 _hal1 _hinb1 _hcompat1 _hprov2 _hpos2 _hal2 _hinb2 _hcompat2;
   iintro ⟨$Hpre, $HtokRet, $Hret, $Htok1, $Harg1, $Htok2, $Harg2, $Hdst, $Hcont⟩))

/-- Named variant of `llbc_enter_2arg` exposing frame binders for `llbc_loop`. -/
macro "llbc_enter_2arg_named" γt:ident F:ident tid:ident callers:ident caller_fr:ident
    nb:ident ub:ident caller_ret_ptr:ident ret_ptr:ident arg1_ptr:ident arg2_ptr:ident ret_id:ident arg1_id:ident arg2_id:ident up:ident "|"
    Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Htok1:icasesPatAlts Harg1:icasesPatAlts Htok2:icasesPatAlts Harg2:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_2arg (emptyInstCtx _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   intro $γt _γf $F $tid $callers $caller_fr _fr_locals $nb $ub $caller_ret_ptr $ret_ptr $arg1_ptr $arg2_ptr _arg1_val _arg2_val _arg1_vty _arg2_vty $ret_id $arg1_id $arg2_id $up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov1 _hpos1 _hal1 _hinb1 _hcompat1 _hprov2 _hpos2 _hal2 _hinb2 _hcompat2;
   iintro ⟨$Hpre, $HtokRet, $Hret, $Htok1, $Harg1, $Htok2, $Harg2, $Hdst, $Hcont⟩))

/-- Contextual variant of `llbc_enter_2arg`. -/
macro "llbc_enter_2arg_ctx" P:term "|" HP:icasesPatAlts Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Htok1:icasesPatAlts Harg1:icasesPatAlts Htok2:icasesPatAlts Harg2:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_2arg_ctx (emptyInstCtx _) _ _ _ $P _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   rotate_left 1; (try iassumption); rotate_left 1;
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg1_ptr _arg2_ptr _arg1_val _arg2_val _arg1_vty _arg2_vty _ret_id _arg1_id _arg2_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov1 _hpos1 _hal1 _hinb1 _hcompat1 _hprov2 _hpos2 _hal2 _hinb2 _hcompat2;
   iintro ⟨$HP, $Hpre, $HtokRet, $Hret, $Htok1, $Harg1, $Htok2, $Harg2, $Hdst, $Hcont⟩))

/-- Three-argument specialization of `llbc_enter`. -/
macro "llbc_enter_3arg" Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Htok1:icasesPatAlts Harg1:icasesPatAlts Htok2:icasesPatAlts Harg2:icasesPatAlts Htok3:icasesPatAlts Harg3:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_3arg (emptyInstCtx _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg1_ptr _arg2_ptr _arg3_ptr _arg1_val _arg2_val _arg3_val _arg1_vty _arg2_vty _arg3_vty _ret_id _arg1_id _arg2_id _arg3_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov1 _hpos1 _hal1 _hinb1 _hcompat1 _hprov2 _hpos2 _hal2 _hinb2 _hcompat2 _hprov3 _hpos3 _hal3 _hinb3 _hcompat3;
   iintro ⟨$Hpre, $HtokRet, $Hret, $Htok1, $Harg1, $Htok2, $Harg2, $Htok3, $Harg3, $Hdst, $Hcont⟩))

/-- Named variant of `llbc_enter_3arg`. -/
macro "llbc_enter_3arg_named" γt:ident F:ident tid:ident callers:ident caller_fr:ident
    nb:ident ub:ident caller_ret_ptr:ident ret_ptr:ident arg1_ptr:ident arg2_ptr:ident arg3_ptr:ident ret_id:ident arg1_id:ident arg2_id:ident arg3_id:ident up:ident "|"
    Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Htok1:icasesPatAlts Harg1:icasesPatAlts Htok2:icasesPatAlts Harg2:icasesPatAlts Htok3:icasesPatAlts Harg3:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_3arg (emptyInstCtx _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   intro $γt _γf $F $tid $callers $caller_fr _fr_locals $nb $ub $caller_ret_ptr $ret_ptr $arg1_ptr $arg2_ptr $arg3_ptr _arg1_val _arg2_val _arg3_val _arg1_vty _arg2_vty _arg3_vty $ret_id $arg1_id $arg2_id $arg3_id $up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov1 _hpos1 _hal1 _hinb1 _hcompat1 _hprov2 _hpos2 _hal2 _hinb2 _hcompat2 _hprov3 _hpos3 _hal3 _hinb3 _hcompat3;
   iintro ⟨$Hpre, $HtokRet, $Hret, $Htok1, $Harg1, $Htok2, $Harg2, $Htok3, $Harg3, $Hdst, $Hcont⟩))

/-- Contextual variant of `llbc_enter_3arg`. -/
macro "llbc_enter_3arg_ctx" P:term "|" HP:icasesPatAlts Hpre:icasesPatAlts HtokRet:icasesPatAlts Hret:icasesPatAlts Htok1:icasesPatAlts Harg1:icasesPatAlts Htok2:icasesPatAlts Harg2:icasesPatAlts Htok3:icasesPatAlts Harg3:icasesPatAlts Hdst:icasesPatAlts Hcont:icasesPatAlts : tactic => `(tactic|
  ((try (unfold lfn_spec; imodintro));
   iapply (lfn_wp_enter_cfg_3arg_ctx (emptyInstCtx _) _ _ _ $P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
   rotate_left 1; (try iassumption); rotate_left 1;
   intro _γt _γf _F _tid _callers _caller_fr _fr_locals _nb _ub _caller_ret_ptr _ret_ptr _arg1_ptr _arg2_ptr _arg3_ptr _arg1_val _arg2_val _arg3_val _arg1_vty _arg2_vty _arg3_vty _ret_id _arg1_id _arg2_id _arg3_id _up _hlive _hprov_ret _hpos_ret _hal_ret _hinb_ret _hprov1 _hpos1 _hal1 _hinb1 _hcompat1 _hprov2 _hpos2 _hal2 _hinb2 _hcompat2 _hprov3 _hpos3 _hal3 _hinb3 _hcompat3;
   iintro ⟨$HP, $Hpre, $HtokRet, $Hret, $Htok1, $Harg1, $Htok2, $Harg2, $Htok3, $Harg3, $Hdst, $Hcont⟩))

/-- Peel the next statement off the active basic block on an `LCfgWP` goal, leaving `LStmtWP`. -/
macro "llbc_stmt" : tactic => `(tactic|
  (iapply (LCfgWP_stmt _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)); inext))

/-- Step a `Terminator.Goto` on an `LCfgWP` goal, leaving `LCfgWP` at the target block. -/
macro "llbc_goto" : tactic => `(tactic|
  (iapply (LCfgWP_goto _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl));
   inext; (try dsimp only [StackFrame.jumpToBlock]); (try dsimp only)))

/-- Step a tracked fresh `Statement.StorageLive ⟨mkName x⟩` with explicit `pty` (and optional
    `hres` resolution proof), threading `LLBCLocals` and introducing `localPlace` & `locOwn`. -/
syntax "llbc_storage_live" term "|" ident ident ident introPat introPat : tactic
syntax "llbc_storage_live" term "," term "|" ident ident ident introPat introPat : tactic
macro_rules
  | `(tactic| llbc_storage_live $pty:term | $id:ident $ba:ident $hlive':ident $Hloc:introPat $Hown:introPat) => `(tactic|
    (iapply (lcfg_storageLive_fresh_locals _ _ _ _ _ _ _ _ _ _ _ $pty
      (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
      (by assumption) (by llbc_not_mem) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
     inext; iintro %$id %$ba %⟨_, _, _, $hlive'⟩ $Hloc $Hown))
  | `(tactic| llbc_storage_live $pty:term, $hres:term | $id:ident $ba:ident $hlive':ident $Hloc:introPat $Hown:introPat) => `(tactic|
    (iapply (lcfg_storageLive_fresh_locals _ _ _ _ _ _ _ _ _ _ _ $pty
      (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
      (by assumption) (by llbc_not_mem) $hres _ _ _);
     all_goals (first | (inext; iintro %$id %$ba %⟨_, _, _, $hlive'⟩ $Hloc $Hown) | llbc_side | skip)))

/-- Step a raw reuse `Statement.StorageLive loc` (uninit or live), threading `LLBCLocals` via
    `LLBCLocals.insert_reuse` and framing old `stackSlotTok` + `live_place_pts{_uninit}`. -/
macro "llbc_storage_live_reuse_named" new_id:ident new_ptr:ident hnp:ident hgt:ident hal:ident hinb:ident
    hlive':ident "|" Htok:introPat Hun:introPat : tactic => `(tactic|
  (first
    | (iapply (lcfg_storageLive_raw_reuse_uninit_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
         (by assumption) (by llbc_mem) (by llbc_remove_step) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
       inext; llbc_iframe_exact_left; llbc_iframe_exact_left;
       iintro %$new_id %$new_ptr %⟨$hnp, $hgt, $hal, $hinb, $hlive'⟩ $Htok $Hun; try dsimp only)
    | (iapply (lcfg_storageLive_raw_reuse_live_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
         (by assumption) (by llbc_mem) (by llbc_remove_step) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
       inext; llbc_iframe_exact_left; llbc_iframe_exact_left;
       iintro %$new_id %$new_ptr %⟨$hnp, $hgt, $hal, $hinb, $hlive'⟩ $Htok $Hun; try dsimp only)))

/-- Anonymous variant of `llbc_storage_live_reuse_named`. -/
macro "llbc_storage_live_reuse" : tactic => `(tactic|
  llbc_storage_live_reuse_named _new_id _new_ptr _hnp _hgt _hal _hinb _hlive | _Htok _Hun)

/-- Step a raw fresh `Statement.StorageLive loc` on an `LCfgWP` goal, threading `LLBCLocals`. -/
macro "llbc_storage_live_raw_named" id:ident addr:ident hgt:ident hal:ident hinb:ident hlive':ident "|" Htok:introPat Hun:introPat : tactic => `(tactic|
  (iapply (lcfg_storageLive_raw_fresh_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
    (by assumption) (by llbc_not_mem) (by llbc_side) (by llbc_side) (by llbc_side));
   inext; iintro %$id %$addr %⟨$hgt, $hal, $hinb, $hlive'⟩ $Htok $Hun; try dsimp only))

/-- Anonymous variant of `llbc_storage_live_raw`: tries fresh first, then reuse via `llbc_storage_live_reuse`. -/
macro "llbc_storage_live_raw" : tactic => `(tactic|
  (first
    | (iapply (lcfg_storageLive_raw_fresh_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
        (by assumption) (by llbc_not_mem) (by llbc_side) (by llbc_side) (by llbc_side));
       inext; iintro %_id %_addr %⟨_hgt, _hal, _hinb, _hlive⟩ _Htok _Hun; try dsimp only)
    | llbc_storage_live_reuse))

/-- Step a tracked `Statement.StorageDead ⟨mkName x⟩` on an `LCfgWP` goal (`uninit` slot),
    threading `LLBCLocals` cleanly via `lcfg_storageDead_uninit_locals`. -/
macro "llbc_storage_dead" : tactic => `(tactic|
  (iapply (lcfg_storageDead_uninit_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
    (by assumption) (by llbc_mem) (by llbc_remove_step) (by llbc_side) _ _);
   any_goals (inext; llbc_iframe_exact_left; llbc_iframe_exact_left; iintro %_locs' %_hlive'; try dsimp only);
   all_goals (try (first | llbc_side | (dsimp only [SpecMap.get, List.find?]; exact congrArg some (Eq.symm (by assumption)))))))

/-- Step a `Statement.StorageDead ⟨mkName x⟩` when `⟨mkName x⟩` is not currently live in `fr.locals`. -/
macro "llbc_storage_dead_none" : tactic => `(tactic|
  (iapply (lcfg_storageDead_none_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
    (by llbc_side) (by llbc_side) (by assumption) (by llbc_not_mem));
   inext; try dsimp only))

/-- Step a raw `Statement.StorageDead loc` (`uninit`, `live`, or non-live `none`) on an
    `LCfgWP` goal, updating `LLBCLocals` and framing `stackSlotTok` + `live_place_pts{_uninit}`. -/
macro "llbc_storage_dead_raw" : tactic => `(tactic|
  (first
    | (iapply (lcfg_storageDead_raw_uninit_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
         (by llbc_side) (by llbc_side) (by assumption) (by llbc_mem) (by llbc_remove_step) (by llbc_side));
       inext; (try dsimp only); llbc_iframe_exact_left; llbc_iframe_exact_left; iintro %_locals' %_hlive; try dsimp only)
    | (iapply (lcfg_storageDead_raw_live_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
         (by llbc_side) (by llbc_side) (by assumption) (by llbc_mem) (by llbc_remove_step) (by llbc_side));
       inext; (try dsimp only); llbc_iframe_exact_left; llbc_iframe_exact_left; iintro %_locals' %_hlive; try dsimp only)
    | llbc_storage_dead_none))

/-- Step `Statement.Validate (.Local loc) fnEntry` on a `noSafePtrs` local. -/
macro "llbc_validate" : tactic => `(tactic|
  (iapply (lcfg_validate_local_noSafePtrs (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl)
    (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side));
   inext; llbc_iframe_exact_left; iintro _))

/-- Step `Statement.Validate (.Local loc) fnEntry` on an arbitrary local (including safe pointers)
    given dereferenceability witness `D` and proof `hDeref`. -/
macro "llbc_validate_safe" D:term "," hDeref:term "," Hloc:introPat "," HD:introPat : tactic => `(tactic|
  (iapply (lcfg_validate_local_safe (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $D
    (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
    ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) $hDeref);
   inext; llbc_iframe_exact_left; llbc_iframe_exact_left; iintro $Hloc $HD))

/-- Safe-pointer (`&T`/`&mut T`/`Box<T>`) specialization of `llbc_validate_safe`. -/
macro "llbc_validate_ref" Hloc:introPat "," Hpt:introPat : tactic => `(tactic|
  (iapply (lcfg_validate_local_ref (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
    ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by simp [PtrType.safePointee]; rfl) _ _);
   any_goals (inext; llbc_iframe_exact_left; llbc_iframe_exact_left; llbc_iframe_exact_left; iintro $Hloc $Hpt);
   all_goals (try llbc_side)))

/-- Discharge `evalIntBinOp` side conditions for `Add`/`Sub`/`Mul`/`Div`/`Rem` across `IntType`. -/
macro "llbc_eval_binop" : tactic => `(tactic|
  (first
    | (apply evalIntBinOp_add <;> (first | llbc_side | omega))
    | (apply evalIntBinOp_sub <;> (first | llbc_side | omega))
    | (apply evalIntBinOp_mul <;> (first | llbc_side | omega))
    | (apply evalIntBinOp_div_unsigned <;>
        (first | llbc_side | (rw [u8_canRepresent_iff]; omega) | (rw [u16_canRepresent_iff]; omega)
               | (rw [u32_canRepresent_iff]; omega) | (rw [u64_canRepresent_iff]; omega) | (rw [usize_canRepresent_iff]; omega) | omega))
    | (apply evalIntBinOp_rem_unsigned <;>
        (first | llbc_side | (rw [u8_canRepresent_iff]; omega) | (rw [u16_canRepresent_iff]; omega)
               | (rw [u32_canRepresent_iff]; omega) | (rw [u64_canRepresent_iff]; omega) | (rw [usize_canRepresent_iff]; omega) | omega))
    | (apply evalIntBinOp_div <;>
        (first | llbc_side | (rw [i8_canRepresent_iff]; omega) | (rw [i16_canRepresent_iff]; omega)
               | (rw [i32_canRepresent_iff]; omega) | (rw [i64_canRepresent_iff]; omega) | (rw [isize_canRepresent_iff_X86_64]; omega) | omega))
    | (apply evalIntBinOp_rem <;>
        (first | llbc_side | (rw [i8_canRepresent_iff]; omega) | (rw [i16_canRepresent_iff]; omega)
               | (rw [i32_canRepresent_iff]; omega) | (rw [i64_canRepresent_iff]; omega) | (rw [isize_canRepresent_iff_X86_64]; omega) | omega))))

/-- Recursively evaluate an `LValWP` goal for constants, unit `()`, `noSafePtrs` local loads,
    `intWithOverflowTy` tuple field loads (`0`/`1`), integer binary ops, checked overflow ops,
    and integer comparison relops (`≠ .Cmp`), preserving loaded resources & `val_valid`. -/
syntax "llbc_eval_val" : tactic
macro_rules
  | `(tactic| llbc_eval_val) => `(tactic|
    (first
      | iapply lval_step_const_int | iapply lval_step_const_bool | iapply lval_step_unit_tuple
      | (iapply (lval_step_load_local_noSafePtrs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side));
         llbc_iframe_exact_left; iintro _ #_)
      | (iapply (lval_step_load_intWithOverflow_0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
         (try dsimp only); llbc_iframe_exact_left; llbc_iframe_exact_left; iintro _ _ #_)
      | (iapply (lval_step_load_intWithOverflow_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side));
         (try dsimp only); llbc_iframe_exact_left; llbc_iframe_exact_left; iintro _ _ #_)
      | (iapply lval_step_binOp_int; llbc_eval_val; llbc_eval_val; iexists _, _, _, _;
         isplitr; · (ipureintro; refine ⟨rfl, rfl, rfl, ?_⟩; llbc_eval_binop);
         try dsimp only)
      | (iapply lval_step_binOp_intWithOverflow; llbc_eval_val; llbc_eval_val; iexists _, _, _, _;
         isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, by llbc_side⟩);
         try dsimp only)
      | (iapply (lval_step_binOp_rel_int _ _ _ _ _ _ _ _ _ _ (by decide)); llbc_eval_val; llbc_eval_val; iexists _, _, _;
         isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩);
         try dsimp only)))

/-- Discharge `val_valid` goals from Iris persistent context or concrete/bounded `Int`/`Bool`/unit/overflow. -/
macro "llbc_val_valid" : tactic => `(tactic|
  (first
    | iassumption
    | (iapply val_valid_int_of_canRepresent; decide) | (iapply val_valid_int_bringInBounds; decide)
    | (iapply val_valid_intWithOverflow; decide) | (iapply val_valid_bool) | (iapply val_valid_unit')
    | (unfold val_valid; (try unfold u64Ty u32Ty u16Ty u8Ty i64Ty i32Ty i16Ty i8Ty usizeTy isizeTy);
       (try dsimp only); ipureintro;
       first | exact trivial | llbc_side
             | (rw [u8_canRepresent_iff]; omega) | (rw [u16_canRepresent_iff]; omega) | (rw [u32_canRepresent_iff]; omega)
             | (rw [u64_canRepresent_iff]; omega) | (rw [usize_canRepresent_iff]; omega) | (rw [i8_canRepresent_iff]; omega)
             | (rw [i16_canRepresent_iff]; omega) | (rw [i32_canRepresent_iff]; omega) | (rw [i64_canRepresent_iff]; omega)
             | (rw [isize_canRepresent_iff_X86_64]; omega) | omega)
    | assumption))

/-- Step `Statement.Assign (.Local dst) src` (`uninit` or `live`), evaluating `src` via
    `llbc_eval_val`, checking `val_valid` via `llbc_val_valid`, and introducing `Hdst`. -/
macro "llbc_assign_named" Hdst:introPat : tactic => `(tactic|
  (first
    | (iapply (lcfg_assign_local_uninit (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
        ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side));
       inext; llbc_iframe_exact_left; llbc_eval_val;
       isplitr; · (ipureintro; rfl);
       isplitr; · llbc_val_valid;
       iintro $Hdst; try dsimp only)
    | (iapply (lcfg_assign_local_live (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
        ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side));
       inext; llbc_eval_val;
       isplitr; · (ipureintro; rfl);
       isplitr; · llbc_val_valid;
       llbc_iframe_exact_left; iintro $Hdst; try dsimp only)))

/-- Anonymous variant of `llbc_assign_named`. -/
macro "llbc_assign" : tactic => `(tactic| (llbc_assign_named _))

/-- Helper tactic for boolean `Switch` target index lookup. -/
macro "llbc_switch_side" : tactic => `(tactic|
  (first | exact specMap_getD_pair01_0 _ _ _ | exact specMap_getD_pair01_1 _ _ _
         | exact specMap_getD_single0_0 _ _ | exact specMap_getD_single0_1 _ _
         | exact specMap_getD_single1_0 _ _ | exact specMap_getD_single1_1 _ _ | llbc_side))

/-- Step `Terminator.Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) condExpr)` on a `.Local`
    or arbitrary `ValueExpr` `condExpr`, splitting into `b = true` and `b = false` branches. -/
macro "llbc_switch_bool" hb:ident Hcond:introPat : tactic => `(tactic|
  (first
    | (iapply (lcfg_switch_bool_transmute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_switch_side) (by llbc_switch_side)
        (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side));
       inext; llbc_iframe_exact_left;
       isplit <;> (iintro %$hb $Hcond; (try dsimp only [StackFrame.jumpToBlock]); try dsimp only))
    | (iapply (lcfg_switch_bool_transmute_wp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_switch_side) (by llbc_switch_side));
       inext; llbc_eval_val; iexists _; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩);
       isplit <;> (iintro %$hb; (try dsimp only [StackFrame.jumpToBlock]); try dsimp only))))

/-- Direct-expression variant of `llbc_switch_bool` without dummy `Hcond` pattern. -/
macro "llbc_switch_bool_val" hb:ident : tactic => `(tactic|
  (iapply (lcfg_switch_bool_transmute_wp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_switch_side) (by llbc_switch_side));
   inext; llbc_eval_val; iexists _; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩);
   isplit <;> (iintro %$hb; (try dsimp only [StackFrame.jumpToBlock]); try dsimp only)))

/-- Step `Terminator.Intrinsic .Assume [condExpr] (.Local retLoc) (some nb)` for symbolic or
    concrete booleans, evaluating `condExpr` via `llbc_eval_val` and discharging `b = true`. -/
syntax "llbc_assume" introPat : tactic
syntax "llbc_assume" introPat "," tacticSeq : tactic
macro_rules
  | `(tactic| llbc_assume $Hret:introPat) => `(tactic|
    (iapply (lcfg_assume_bool (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side));
     inext; llbc_iframe_exact_left; llbc_eval_val;
     iexists _; isplitr; · (ipureintro; refine ⟨rfl, ?_⟩; first | rfl | decide | assumption | omega | simp_all);
     iintro $Hret))
  | `(tactic| llbc_assume $Hret:introPat , $tac:tacticSeq) => `(tactic|
    (iapply (lcfg_assume_bool (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side));
     inext; llbc_iframe_exact_left; llbc_eval_val;
     iexists _; isplitr; · (ipureintro; refine ⟨rfl, by $tac⟩);
     iintro $Hret))

/-- Close `Terminator.Unreachable` from a contradictory pure hypothesis in the context. -/
macro "llbc_unreachable" : tactic => `(tactic|
  (iapply (lcfg_unreachable _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side)); try (exfalso; simp_all)))

/-- Step `Terminator.Intrinsic .Abort` via `lcfg_abort_local` (or close dead branches by `iexfalso`). -/
macro "llbc_abort" : tactic => `(tactic|
  (first
    | (iexfalso; ipureintro; (first | llbc_side | simp_all | decide +revert); done)
    | (iapply (lcfg_abort_local _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [SpecMap.get, List.find?]; rfl)
        (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert)
        (by rfl) (by llbc_side)
        (by first | exact ((by assumption : LLBCLocals _ _).get (by llbc_mem)) | assumption));
       inext)))

/-- Step `Terminator.Intrinsic .PrintStdout [.Load (.Local loc)] (.Local retLoc) (some nb)` for
    any integer local, framing `output_is`, `live_place_pts_uninit`, and `live_place_pts`. -/
macro "llbc_print_u64" Hout:introPat Hret:introPat Hval:introPat : tactic => `(tactic|
  (iapply (lcfg_printStdout_int (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side) (by llbc_side)
    ((by assumption : LLBCLocals _ _).get (by llbc_mem)) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side));
   inext; llbc_iframe_exact_left; llbc_iframe_exact_left; llbc_iframe_exact_left; iintro $Hout $Hret $Hval))

/-- Cancel remaining local stack slots (`stackSlotTok` + `live_place_pts{_uninit}` or packed
    `live_local_slot_res`) against `listSep (live_local_slot_res ...)` at `Return`. -/
syntax "llbc_cancel_slots" : tactic
macro_rules
  | `(tactic| llbc_cancel_slots) => `(tactic|
    (try (first | done | (first
      | (iapply (slot_res_pts_assoc _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side));
         llbc_iframe_exact_left; llbc_iframe_exact_left; (all_goals (try iapply slot_res_emp_left)); llbc_cancel_slots)
      | (iapply (slot_res_uninit_assoc _ _ _ _ _ _ _ _ _ _ (by llbc_side) (by llbc_side) (by llbc_side));
         llbc_iframe_exact_left; llbc_iframe_exact_left; (all_goals (try iapply slot_res_emp_left)); llbc_cancel_slots)
      | (iapply (slot_res_packed_assoc _ _ _ _ _);
         llbc_iframe_exact_left; (all_goals (try iapply slot_res_emp_left)); llbc_cancel_slots)))))

/-- Step `Terminator.Return` on a `noSafePtrs` return type via `lcfg_return_live_fn_locals`. -/
macro "llbc_return" : tactic => `(tactic|
  (iapply lcfg_return_live_fn_locals;
   (case hwide => exact widePtrWf_X86_64); (case hpop => rfl); (case hfn => rfl); (case hretLoc => rfl);
   (case hblk => (try dsimp only); (dsimp only [SpecMap.get, List.find?]; rfl));
   (case heq => (try dsimp only [SpecList.len, List.length]); first | rfl | decide +revert);
   (case hterm => rfl); (case hret => (dsimp only [SpecMap.get, List.find?]; rfl));
   (case hlive => assumption); (case hmem => llbc_mem); (case hrem => llbc_remove_step);
   (case hprov => llbc_side); (case hlay => llbc_side); (case hwf => llbc_side); (case hno => llbc_side);
   iframe;
   (all_goals (try dsimp only [StackFrame.jumpToBlock, listSep])); (all_goals (try dsimp only [listSep]));
   llbc_cancel_slots; (all_goals (try iapply slot_res_emp_left)); (all_goals (try iassumption))))

/-- Safe-ref-compatible `Terminator.Return` tactic using `lcfg_return_live_fn_locals_general`
    given dereferenceability witness `D` and proof `hDeref`. -/
syntax "llbc_return_safe" term "|" term : tactic
macro_rules
  | `(tactic| llbc_return_safe $D:term | $hDeref:term) => `(tactic|
    (iapply (lcfg_return_live_fn_locals_general (D := $D));
     (case hwide => exact widePtrWf_X86_64); (case hpop => rfl); (case hfn => rfl); (case hretLoc => rfl);
     (case hblk => (try dsimp only); (dsimp only [SpecMap.get, List.find?]; rfl));
     (case heq => (try dsimp only [SpecList.len, List.length]); first | rfl | decide +revert);
     (case hterm => rfl); (case hret => (dsimp only [SpecMap.get, List.find?]; rfl));
     (case hlive => assumption); (case hmem => llbc_mem); (case hrem => llbc_remove_step);
     (case hprov => llbc_side); (case hlay => llbc_side); (case hwf => llbc_side);
     first | (llbc_iframe_exact_left; iframe) | (rotate_left 1; llbc_iframe_exact_left; iframe);
     (case hDeref => exact $hDeref);
     (all_goals (try dsimp only [StackFrame.jumpToBlock, listSep])); (all_goals (try dsimp only [listSep]));
     llbc_cancel_slots; (all_goals (try iapply slot_res_emp_left)); (all_goals (try iassumption))))

/-- Recursive argument ABI compatibility check for `callee_fn.args.zip evalArgs` (arbitrary arity). -/
syntax "llbc_compat_args_list" : tactic
macro_rules
  | `(tactic| llbc_compat_args_list) => `(tactic|
    (first
      | (intro _loc _cval _cty _h; cases _h; done)
      | (intro _loc _cval _cty _h; cases _h with
         | head => exact Exists.intro _ (And.intro (by llbc_side) (And.intro (by llbc_side) (by llbc_side)))
         | tail _ _h => revert _h _cty _cval _loc; llbc_compat_args_list)))

syntax "llbc_compat_args" : tactic
macro_rules
  | `(tactic| llbc_compat_args) => `(tactic| ((try dsimp only [List.zip]); (try simp only [List.zipWith]); llbc_compat_args_list))

/-- Discharge `listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs` without consuming linear hyps. -/
syntax "llbc_listSep_val_valid" : tactic
macro_rules
  | `(tactic| llbc_listSep_val_valid) => `(tactic|
    ((try dsimp only [listSep]);
     first | itrivial | (ipureintro; trivial) | (isplitr; { llbc_val_valid }; llbc_listSep_val_valid)))

/-- Evaluate `LArgListWP` for `.ByValue (.Constant ...)` (`Int`/`Bool`), `.ByValue (.Load (.Local ...))`,
    `.InPlace (.Local ...)` (Charon `Operand.Move`), general `.ByValue`, and `[]`. -/
syntax "llbc_eval_args" : tactic
macro_rules
  | `(tactic| llbc_eval_args) => `(tactic|
    (first
      | (iapply largList_byValue_const_int; llbc_eval_args)
      | (iapply largList_byValue_const_bool; llbc_eval_args)
      | (iapply (largList_byValue_load_local_noSafePtrs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side));
         llbc_iframe_exact_left; iintro _ #_; llbc_eval_args)
      | (iapply (largList_inPlace_local_noSafePtrs _ _ _ _ _ _ _ _ _ _ _ _ _ (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem)) (by llbc_side) (by llbc_side));
         llbc_iframe_exact_left; iintro _ #_; llbc_eval_args)
      | (iapply largList_byValue; llbc_eval_val; llbc_eval_args)
      | (iapply largList_nil; dsimp only; isplitr; { ipureintro; exact ⟨rfl, by llbc_compat_args⟩ }; isplitr; { llbc_listSep_val_valid })))

/-- Step a direct `Terminator.Call (.Constant (.FnPointer fnName) _) ...` using `lfn_spec`:
    4-arg form evaluates arguments automatically via `llbc_eval_args`; 5-arg form takes `arg_tac`. -/
syntax "llbc_call" term "," term "," term "," term : tactic
syntax "llbc_call" term "," term "," term "," term "," tacticSeq : tactic
macro_rules
  | `(tactic| llbc_call $hfn_ptr:term, $hfn_from:term, $hwf_fn:term, $hvsz:term) => `(tactic|
    (first
      | (iapply (lcfg_call_direct_uninit_wp (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
          ((by assumption : LLBCLocals _ _).get (by llbc_mem)) $hfn_ptr $hfn_from $hwf_fn $hvsz (by llbc_side) (by llbc_side) (by llbc_side));
         inext; llbc_iframe_exact_left;
         first | (llbc_iframe_exact_left; llbc_eval_args) | ({ isplitr; { iassumption }; llbc_eval_args }) | ({ isplitr; rotate_left 1; { llbc_eval_args } }))
      | (iapply (lcfg_call_direct_live_wp (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
          ((by assumption : LLBCLocals _ _).get (by llbc_mem)) $hfn_ptr $hfn_from $hwf_fn $hvsz (by llbc_side) (by llbc_side) (by llbc_side));
         inext; llbc_iframe_exact_left;
         first | (llbc_iframe_exact_left; llbc_eval_args) | ({ isplitr; { iassumption }; llbc_eval_args }) | ({ isplitr; rotate_left 1; { llbc_eval_args } }))))
  | `(tactic| llbc_call $hfn_ptr:term, $hfn_from:term, $hwf_fn:term, $hvsz:term, $arg_tac:tacticSeq) => `(tactic|
    (first
      | (iapply (lcfg_call_direct_uninit (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
          ((by assumption : LLBCLocals _ _).get (by llbc_mem)) $hfn_ptr $hfn_from $hwf_fn $hvsz (by llbc_side) (by llbc_side) (by llbc_side)
          _ _ _ (by $arg_tac) (by llbc_side) (by llbc_compat_args));
         inext; iframe; (try dsimp only [StackFrame.jumpToBlock]); (try dsimp only))
      | (iapply (lcfg_call_direct_live (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
          ((by assumption : LLBCLocals _ _).get (by llbc_mem)) $hfn_ptr $hfn_from $hwf_fn $hvsz (by llbc_side) (by llbc_side) (by llbc_side)
          _ _ _ (by $arg_tac) (by llbc_side) (by llbc_compat_args));
         inext; iframe; (try dsimp only [StackFrame.jumpToBlock]); (try dsimp only))))

/-- Step `Terminator.Call` using an `LAllFnSpecs` table (`hfn_prog`, `hfn_spec`, `hfn_ptr`,
    `hfn_from`, `hwf_fn`, `hvsz`), framing `LAllFnSpecs` and evaluating args via `llbc_eval_args`. -/
macro "llbc_call_spec" hfn_prog:term "," hfn_spec:term "," hfn_ptr:term "," hfn_from:term "," hwf_fn:term "," hvsz:term : tactic => `(tactic|
  (first
    | (iapply (lcfg_call_spec_uninit_wp (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
        ((by assumption : LLBCLocals _ _).get (by llbc_mem)) $hfn_prog $hfn_spec $hfn_ptr $hfn_from $hwf_fn $hvsz (by llbc_side) (by llbc_side) (by llbc_side));
       inext; llbc_iframe_exact_left; llbc_iframe_exact_left; llbc_eval_args)
    | (iapply (lcfg_call_spec_live_wp (by llbc_side) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [SpecMap.get, List.find?]; rfl) (by dsimp only [SpecList.len, List.length]; first | rfl | decide +revert) (by rfl) (by llbc_side)
        ((by assumption : LLBCLocals _ _).get (by llbc_mem)) $hfn_prog $hfn_spec $hfn_ptr $hfn_from $hwf_fn $hvsz (by llbc_side) (by llbc_side) (by llbc_side));
       inext; llbc_iframe_exact_left; llbc_iframe_exact_left; llbc_eval_args)))

/-- Apply Löb-style loop-invariant reasoning (`lcfg_loop_inv`) at `header` with invariant `Inv`. -/
macro "llbc_loop" header:term "," Inv:term : tactic => `(tactic| (iapply (lcfg_loop_inv _ _ _ _ _ $header $Inv _ _ (by llbc_side)); isplitr; rotate_left 1))

/-- Introduce the inductive loop-step hypotheses `(th, hcur, Hinv, Hloop)` on subgoal 2 of `llbc_loop`. -/
macro "llbc_loop_step" th:ident "," hcur_l:ident "," Hinv:introPat "," Hloop:introPat : tactic => `(tactic| (imodintro; iintro %$th %$hcur_l $Hinv $Hloop))

/-- Repeatedly step straight-line statements in the current basic block without crossing `Goto`. -/
macro "llbc_stmt_steps" : tactic => `(tactic| (repeat (first | llbc_validate | llbc_assign | llbc_storage_live_raw | llbc_storage_dead_raw)))

/-- Repeatedly step unconditional control flow and straight-line statements until a branch,
    `Call`, `Return`, or `Abort` is reached. -/
macro "llbc_steps" : tactic => `(tactic| (repeat (first | llbc_goto | llbc_validate | llbc_assign | llbc_storage_live_raw | llbc_storage_dead_raw)))

/-! ## Section 4: Acceptance Smoke Tests (`TacticsSmokeTest`) -/

section TacticsSmokeTest

abbrev smkLoc (n : Nat) : LocalName := ⟨mkName n⟩
abbrev smkBb (n : Nat) : BbName := ⟨mkName n⟩

/-- Charon-shaped `add_one(x: u64) -> u64` with `StorageLive` temporaries, checked overflow
    addition (`IntWithOverflow .Add`), boolean flag extraction, `Switch`, and `.Abort` on overflow. -/
def addOneFn : Function where
  locals := SpecMap.mk [(smkLoc 0, u64Ty), (smkLoc 1, u64Ty), (smkLoc 2, u64WithOverflowTy), (smkLoc 3, .Bool)]
  args := [smkLoc 1]; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements :=
          [ .StorageLive (smkLoc 2),
            .Assign (.Local (smkLoc 2)) (.BinOp (.IntWithOverflow .Add) (.Load (.Local (smkLoc 1))) (.Constant (.Int 1) u64Ty)),
            .StorageLive (smkLoc 3),
            .Assign (.Local (smkLoc 3)) (.Load (.Field (.Local (smkLoc 2)) 1)) ]
        terminator :=
          .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (smkLoc 3))))
            (SpecMap.mk [(0, smkBb 1), (1, smkBb 2)]) (smkBb 2)
        kind := .Regular })
    , (smkBb 1, {
        statements := [.Assign (.Local (smkLoc 0)) (.Load (.Field (.Local (smkLoc 2)) 0)), .StorageDead (smkLoc 3), .StorageDead (smkLoc 2)]
        terminator := .Return, kind := .Regular })
    , (smkBb 2, { statements := [], terminator := .Intrinsic .Abort [] (.Local (smkLoc 0)) none, kind := .Terminate }) ]
  start := smkBb 0
  implicit_writes := false

/-- Specification for `addOneFn`: requires `x : u64` with `x + 1 < 2^64`, returns `x + 1`. -/
def addOneSpec {GF : BundledGFunctors} (x : Int) : LFnSpec GF where
  Pre _ args := iprop(⌜args = [(.Int x, u64Ty)] ∧ 0 ≤ x ∧ x + 1 < 2 ^ 64⌝)
  Post _ ret := iprop(⌜ret = .Int (x + 1)⌝)

/-- Acceptance smoke test 1: verifying `addOneFn` using `llbc_*` and `llbc_steps`. -/
theorem addOne_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (x : Int) :
    ⊢@{IProp GF} lfn_spec pc TermPost addOneFn (addOneSpec x) := by
  llbc_enter_1arg Hpre HtokRet Hret HtokX Hx Hdst Hcont
  dsimp only [addOneSpec]
  icases Hpre with %⟨hargs_eq, hx0, hx1⟩; cases hargs_eq
  llbc_steps
  llbc_switch_bool hcond _
  · have hno_ovf : u64IntTy.canRepresent (x + 1) = true :=
      (u64_canRepresent_iff (x + 1)).mpr ⟨by omega, hx1⟩
    llbc_abort
  · have hno_ovf : u64IntTy.canRepresent (x + 1) = true :=
      (u64_canRepresent_iff (x + 1)).mpr ⟨by omega, hx1⟩
    have hval_eq : u64IntTy.bringInBounds (x + 1) = x + 1 :=
      bringInBounds_eq_of_canRepresent _ _ hno_ovf
    llbc_steps
    llbc_return
    ipureintro; exact congrArg Value.Int hval_eq

/-- Mathematical specification function `sumToNat n = 1 + 2 + ... + n`. -/
def sumToNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumToNat n + (n + 1)

/-- Charon-shaped `sum_to(n: u64) -> u64` computing `1 + ... + n` via a `Switch` back-edge loop. -/
def sumToFn : Function where
  locals := SpecMap.mk
    [ (smkLoc 0, u64Ty)
    , (smkLoc 1, u64Ty)
    , (smkLoc 2, u64Ty)
    , (smkLoc 3, u64Ty)
    , (smkLoc 4, .Bool) ]
  args := [smkLoc 1]
  ret := smkLoc 0
  calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements :=
          [ .StorageLive (smkLoc 2)
          , .Assign (.Local (smkLoc 2)) (.Constant (.Int 0) u64Ty)
          , .StorageLive (smkLoc 3)
          , .Assign (.Local (smkLoc 3)) (.Constant (.Int 1) u64Ty)
          , .StorageLive (smkLoc 4) ]
        terminator := .Goto (smkBb 1)
        kind := .Regular })
    , (smkBb 1, {
        statements :=
          [ .Assign (.Local (smkLoc 4))
              (.BinOp (.Rel .Le) (.Load (.Local (smkLoc 3))) (.Load (.Local (smkLoc 1)))) ]
        terminator :=
          .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (smkLoc 4))))
            (SpecMap.mk [(0, smkBb 3), (1, smkBb 2)]) (smkBb 3)
        kind := .Regular })
    , (smkBb 2, {
        statements :=
          [ .Assign (.Local (smkLoc 2))
              (.BinOp (.Int .Add) (.Load (.Local (smkLoc 2))) (.Load (.Local (smkLoc 3))))
          , .Assign (.Local (smkLoc 3))
              (.BinOp (.Int .Add) (.Load (.Local (smkLoc 3))) (.Constant (.Int 1) u64Ty)) ]
        terminator := .Goto (smkBb 1)
        kind := .Regular })
    , (smkBb 3, {
        statements :=
          [ .Assign (.Local (smkLoc 0)) (.Load (.Local (smkLoc 2)))
          , .StorageDead (smkLoc 4)
          , .StorageDead (smkLoc 3)
          , .StorageDead (smkLoc 2) ]
        terminator := .Return
        kind := .Regular }) ]
  start := smkBb 0
  implicit_writes := false

/-- Specification for `sumToFn`: requires `n : u64` with `sumToNat n + n + 1 < 2^64`. -/
def sumToSpec {GF : BundledGFunctors} (n : Nat) : LFnSpec GF where
  Pre _ args := iprop(⌜args = [(.Int n, u64Ty)] ∧ (sumToNat n : Int) + n + 1 < 2 ^ 64⌝)
  Post _ ret := iprop(⌜ret = .Int (sumToNat n)⌝)

private def sumToLoopInv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64)
    (TermPost : TerminationInfo → IProp GF) (γt : LLBCThreadId) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_ptr arg_ptr : ThinPointer (BasicProvenance Unit))
    (ret_id arg_id : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (n : Nat) (th : Thread (BasicMem X86_64)) : IProp GF :=
  iprop(∃ (frL : StackFrame (BasicMem X86_64)) (localsL : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (accP iP condP : ThinPointer (BasicProvenance Unit)) (idAcc idI idCond : AllocId) (accI iNat : Nat),
    ⌜th = { stack := (callers ++ [caller_fr]) ++ [frL], state := .Enabled, unwind_payloads := up } ∧
      frL.func = sumToFn ∧ frL.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      frL.next_block = smkBb 1 ∧ frL.next_stmt = 0 ∧ frL.locals = localsL ∧
      LLBCLocals localsL [(smkLoc 4, condP), (smkLoc 3, iP), (smkLoc 2, accP), (smkLoc 0, ret_ptr), (smkLoc 1, arg_ptr)] ∧
      condP.provenance = some (idCond, ()) ∧ iP.provenance = some (idI, ()) ∧ accP.provenance = some (idAcc, ()) ∧
      1 ≤ iNat ∧ iNat ≤ n + 1 ∧ accI = sumToNat (iNat - 1)⌝ ∗
    stackSlotTok X86_64 ret_id .Stack ret_ptr.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 arg_id .Stack arg_ptr.addr ⟨8⟩ ⟨3⟩ ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
    live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) (.Int n) u64Ty ∗
    live_place_pts X86_64 pc.env { ptr := accP.widen none, aligned := true } (.own 1) (.Int accI) u64Ty ∗
    live_place_pts X86_64 pc.env { ptr := iP.widen none, aligned := true } (.own 1) (.Int iNat) u64Ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := condP.widen none, aligned := true } (.own 1) .Bool ∗
    stackSlotTok X86_64 idCond .Stack condP.addr ⟨1⟩ ⟨0⟩ ∗ stackSlotTok X86_64 idI .Stack iP.addr ⟨8⟩ ⟨3⟩ ∗
    stackSlotTok X86_64 idAcc .Stack accP.addr ⟨8⟩ ⟨3⟩ ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = .Int (sumToNat n)⌝ -∗ NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val u64Ty -∗
      threadWP pc.env TermPost tid caller_th'))

private theorem sumTo_exit_block {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64)
    (TermPost : TerminationInfo → IProp GF) (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_ptr arg_ptr accP iP condP : ThinPointer (BasicProvenance Unit))
    (ret_id arg_id idAcc idI idCond : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (localsL : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (exL : Memory.FrameExtra (BasicMem X86_64))
    (n accI iNat : Nat)
    (hliveL : LLBCLocals localsL [(smkLoc 4, condP), (smkLoc 3, iP), (smkLoc 2, accP), (smkLoc 0, ret_ptr), (smkLoc 1, arg_ptr)])
    (_hprovRet : ret_ptr.provenance = some (ret_id, ())) (_hprovArg : arg_ptr.provenance = some (arg_id, ()))
    (_hprovC : condP.provenance = some (idCond, ())) (_hprovI : iP.provenance = some (idI, ()))
    (_hprovA : accP.provenance = some (idAcc, ())) (hacc_val : accI = sumToNat n) (_hacc_lt : (accI : Int) < 2 ^ 64) :
    stackSlotTok X86_64 ret_id .Stack ret_ptr.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 arg_id .Stack arg_ptr.addr ⟨8⟩ ⟨3⟩ ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
      live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) (.Int n) u64Ty ∗
      live_place_pts X86_64 pc.env { ptr := accP.widen none, aligned := true } (.own 1) (.Int accI) u64Ty ∗
      live_place_pts X86_64 pc.env { ptr := iP.widen none, aligned := true } (.own 1) (.Int iNat) u64Ty ∗
      live_place_pts X86_64 pc.env { ptr := condP.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
      stackSlotTok X86_64 idCond .Stack condP.addr ⟨1⟩ ⟨0⟩ ∗ stackSlotTok X86_64 idI .Stack iP.addr ⟨8⟩ ⟨3⟩ ∗
      stackSlotTok X86_64 idAcc .Stack accP.addr ⟨8⟩ ⟨3⟩ ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Int (sumToNat n)⌝ -∗ NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val u64Ty -∗
        threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP (emptyInstCtx pc) γt γf TermPost tid F (fun _ _ => iprop(False))
        (let frExit : StackFrame (BasicMem X86_64) :=
          { func := sumToFn, locals := localsL,
            stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
            next_block := smkBb 3, next_stmt := 0, extra := exL }
         { stack := (callers ++ [caller_fr]) ++ [frExit], state := .Enabled, unwind_payloads := up }) := by
  iintro ⟨HtokRet, HtokArg, HretU, Hn, Hacc, Hi, Hcond, HtokC, HtokI, HtokA, Hdst, Hcont⟩
  llbc_steps; llbc_return; ipureintro; rw [hacc_val]

/-- Acceptance smoke test 2: verifying `sumToFn` with `llbc_loop`, `llbc_steps`,
    `llbc_switch_bool`, and `llbc_return`. -/
theorem sumTo_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (n : Nat) :
    ⊢@{IProp GF} lfn_spec pc TermPost sumToFn (sumToSpec n) := by
  llbc_enter_1arg_named γt F tid callers caller_fr nb ub caller_ret_ptr ret_ptr arg_ptr ret_id arg_id up |
    Hpre HtokRet Hret HtokN Hn Hdst Hcont
  dsimp only [sumToSpec]
  icases Hpre with %⟨hargs_eq, hbound⟩; cases hargs_eq
  llbc_stmt_steps
  llbc_goto
  llbc_loop smkBb 1, sumToLoopInv pc TermPost γt F tid callers caller_fr nb ub caller_ret_ptr ret_ptr arg_ptr ret_id arg_id up n
  · unfold sumToLoopInv
    iexists _, _, _, _, _, _, _, _, 0, 1
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by assumption, ?_, ?_, ?_, by omega, by omega, rfl⟩ <;> rfl
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl]
    iframe
  · llbc_loop_step _th, _hcur, Hinv, Hloop
    iunfold sumToLoopInv at Hinv
    icases Hinv with ⟨%frL, %localsL, %accP, %iP, %condP, %idAcc, %idI, %idCond,
      %accI, %iNat, %⟨htheq, hfnL, hpopL, hblkL, hstmtL, hlocsL, hliveL, hprovC, hprovI, hprovA,
        hi1, hin1, hacc_eq⟩, HtokRetL, HtokNL, HretL, HnL, HaccL, HiL, HcondU, HtokC, HtokI, HtokA, HdstL, HcontL⟩
    subst htheq
    rcases frL with ⟨fL, locsL, popL, blkL, stmtL, exL⟩
    dsimp only at hfnL hpopL hblkL hstmtL hlocsL
    subst hfnL hpopL hblkL hstmtL hlocsL
    llbc_steps
    llbc_switch_bool hcond HcondPts
    · have hle_n : iNat ≤ n := by
        simp only [evalIntRelBool, decide_eq_true_eq] at hcond
        omega
      have hmono : sumToNat (iNat - 1) ≤ sumToNat n := by
        clear hcond
        have hstep_mono : ∀ a b : Nat, a ≤ b → sumToNat a ≤ sumToNat b := by
          intro a b hab
          induction hab with
          | refl => exact Nat.le_refl _
          | step _ ih => simp [sumToNat]; omega
        exact hstep_mono (iNat - 1) n (by omega)
      have hsum_can : u64IntTy.canRepresent ((accI : Int) + iNat) = true := by
        rw [u64_canRepresent_iff]; omega
      have hi_can : u64IntTy.canRepresent ((iNat : Int) + 1) = true := by
        rw [u64_canRepresent_iff]; omega
      llbc_stmt_steps
      llbc_goto
      have hacc_nat : ((accI + iNat : Nat) : Int) = u64IntTy.bringInBounds ((accI : Int) + iNat) := by
        push_cast; exact (bringInBounds_eq_of_canRepresent _ _ hsum_can).symm
      have hi_nat : ((iNat + 1 : Nat) : Int) = u64IntTy.bringInBounds ((iNat : Int) + 1) := by
        push_cast; exact (bringInBounds_eq_of_canRepresent _ _ hi_can).symm
      iapply Hloop
      · ipureintro; llbc_side
      unfold sumToLoopInv
      iexists _, _, _, _, _, _, _, _, (accI + iNat), (iNat + 1)
      isplitr
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hprovC, hprovI, hprovA, by omega, by omega, ?_⟩
        · assumption
        · subst hacc_eq
          have hsub : iNat - 1 + 1 = iNat := by omega
          have h1 : iNat + 1 - 1 = iNat := by omega
          rw [h1]
          conv => rhs; rw [← hsub]
          simp [sumToNat]; omega
      rw [hacc_nat, hi_nat]
      ihave HcondU' := live_place_pts_to_uninit pc.env _ (.own 1) (.Bool true) Ty.Bool $$ HcondPts
      iframe
    · have heq_n1 : iNat = n + 1 := by
        simp only [evalIntRelBool, decide_eq_false_iff_not] at hcond
        omega
      have hacc_val : accI = sumToNat n := by rw [hacc_eq, heq_n1]; simp
      iclear Hloop
      iapply (sumTo_exit_block pc TermPost γt _ F tid callers caller_fr nb ub
        caller_ret_ptr ret_ptr arg_ptr accP iP condP ret_id arg_id idAcc idI idCond up locsL exL
        n accI iNat hliveL (by assumption) (by assumption) hprovC hprovI hprovA hacc_val (by omega))
      iframe

/-- Charon-shaped caller `call_add_one(x: u64) -> u64` performing a direct `Terminator.Call`
    to `addOneFn`. -/
def callAddOneFn : Function where
  locals := SpecMap.mk [(smkLoc 0, u64Ty), (smkLoc 1, u64Ty)]
  args := [smkLoc 1]
  ret := smkLoc 0
  calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements := []
        terminator :=
          .Call (.Constant (.FnPointer ⟨mkName 10⟩) fnPtrTy) .Rust
            [.ByValue (.Load (.Local (smkLoc 1)))] (.Local (smkLoc 0)) (some (smkBb 1)) none
        kind := .Regular })
    , (smkBb 1, {
        statements := []
        terminator := .Return
        kind := .Regular }) ]
  start := smkBb 0
  implicit_writes := false

/-- Acceptance smoke test 3: direct function call via `llbc_call` + `llbc_return`. -/
theorem callAddOne_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (fnPtr : ThinPointer (BasicProvenance Unit))
    (hfn_ptr : pc.env.fn_ptrs.get ⟨mkName 10⟩ = some fnPtr)
    (hfn_from : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok addOneFn))
    (hwf_fn : Function.Wf X86_64 addOneFn pc.env.prog) (hvsz : Function.localsValidSize X86_64 addOneFn = true)
    (x : Int) :
    ⊢@{IProp GF} lfn_spec pc TermPost callAddOneFn (addOneSpec x) := by
  llbc_enter_1arg Hpre HtokRet Hret HtokX Hx Hdst Hcont
  dsimp only [addOneSpec]
  icases Hpre with %⟨hargs_eq, hx0, hx1⟩; cases hargs_eq
  icases live_place_pts_extract_val_valid $$ Hx with ⟨Hx, #Hv⟩
  ihave #Hcallee := addOne_spec pc TermPost x
  llbc_call hfn_ptr, hfn_from, hwf_fn, hvsz,
    (exact largList_one_byValue_load_local _ _ _ _ _ _ _ _ _ _ _ (.own 1) (.Int x)
      (by llbc_side) ((by assumption : LLBCLocals _ _).get (by llbc_mem))
      (by llbc_side) (by llbc_side) (addOneSpec x))
  isplitr
  · iexact Hcallee
  isplitr
  · dsimp only [addOneSpec]
    isplitr
    · iexact Hv
    · ipureintro; exact ⟨rfl, hx0, hx1⟩
  · iintro %ret_val Hx' Hpost Hret'
    dsimp only [addOneSpec]
    llbc_steps
    llbc_return

/-- Reference Euclidean specification for `gcdFn`. -/
def gcdNat (a b : Nat) : Nat :=
  if _hb : b = 0 then a else gcdNat b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

/-- Charon-shaped 2-arg `gcd(a: u64, b: u64) -> u64` exercising `Validate`, live temp at `Return`,
    direct non-`.Local` `Switch`, symbolic `Assume`, `Rem`, and `y = x` copy without pure bounds. -/
def gcdFn : Function where
  locals := SpecMap.mk
    [ (smkLoc 0, u64Ty), (smkLoc 1, u64Ty), (smkLoc 2, u64Ty), (smkLoc 3, u64Ty)
    , (smkLoc 4, u64Ty), (smkLoc 5, .Bool), (smkLoc 6, MiniRust.unitTy) ]
  args := [smkLoc 1, smkLoc 2]; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements :=
          [ .Validate (.Local (smkLoc 1)) true, .Validate (.Local (smkLoc 2)) true
          , .StorageLive (smkLoc 4), .Assign (.Local (smkLoc 4)) (.Constant (.Int 0) u64Ty) ]
        terminator := .Goto (smkBb 1), kind := .Regular })
    , (smkBb 1, {
        statements := []
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local (smkLoc 2))) (.Constant (.Int 0) u64Ty)))
          (SpecMap.mk [(0, smkBb 3), (1, smkBb 2)]) (smkBb 3)
        kind := .Regular })
    , (smkBb 2, {
        statements :=
          [ .StorageLive (smkLoc 5)
          , .Assign (.Local (smkLoc 5))
              (.BinOp (.Rel .Ne) (.Load (.Local (smkLoc 2))) (.Constant (.Int 0) u64Ty))
          , .StorageLive (smkLoc 6) ]
        terminator := .Intrinsic .Assume [.Load (.Local (smkLoc 5))] (.Local (smkLoc 6)) (some (smkBb 4))
        kind := .Regular })
    , (smkBb 4, {
        statements :=
          [ .StorageDead (smkLoc 6), .StorageDead (smkLoc 5), .StorageLive (smkLoc 3)
          , .Assign (.Local (smkLoc 3)) (.BinOp (.Int .Rem) (.Load (.Local (smkLoc 1))) (.Load (.Local (smkLoc 2))))
          , .Assign (.Local (smkLoc 1)) (.Load (.Local (smkLoc 2)))
          , .Assign (.Local (smkLoc 2)) (.Load (.Local (smkLoc 3)))
          , .StorageDead (smkLoc 3) ]
        terminator := .Goto (smkBb 1), kind := .Regular })
    , (smkBb 3, { statements := [.Assign (.Local (smkLoc 0)) (.Load (.Local (smkLoc 1)))],
                  terminator := .Return, kind := .Regular }) ]
  start := smkBb 0; implicit_writes := false

def gcdSpec {GF : BundledGFunctors} (a b : Nat) : LFnSpec GF where
  Pre _ args := iprop(⌜args = [(.Int a, u64Ty), (.Int b, u64Ty)] ∧ (a : Int) < 2 ^ 64 ∧ (b : Int) < 2 ^ 64⌝)
  Post _ ret := iprop(⌜ret = .Int (gcdNat a b)⌝)

private def gcdLoopInv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64)
    (TermPost : TerminationInfo → IProp GF) (γt : LLBCThreadId) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_ptr aP bP : ThinPointer (BasicProvenance Unit))
    (ret_id a_id b_id : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (a0 b0 : Nat) (th : Thread (BasicMem X86_64)) : IProp GF :=
  iprop(∃ (frL : StackFrame (BasicMem X86_64)) (localsL : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (tmpP : ThinPointer (BasicProvenance Unit)) (idTmp : AllocId) (aCur bCur : Nat),
    ⌜th = { stack := (callers ++ [caller_fr]) ++ [frL], state := .Enabled, unwind_payloads := up } ∧
      frL.func = gcdFn ∧ frL.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
      frL.next_block = smkBb 1 ∧ frL.next_stmt = 0 ∧ frL.locals = localsL ∧
      LLBCLocals localsL [(smkLoc 4, tmpP), (smkLoc 0, ret_ptr), (smkLoc 1, aP), (smkLoc 2, bP)] ∧
      tmpP.provenance = some (idTmp, ()) ∧
      (aCur : Int) < 2 ^ 64 ∧ (bCur : Int) < 2 ^ 64 ∧ gcdNat aCur bCur = gcdNat a0 b0⌝ ∗
    stackSlotTok X86_64 ret_id .Stack ret_ptr.addr ⟨8⟩ ⟨3⟩ ∗
    stackSlotTok X86_64 a_id .Stack aP.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 b_id .Stack bP.addr ⟨8⟩ ⟨3⟩ ∗
    stackSlotTok X86_64 idTmp .Stack tmpP.addr ⟨8⟩ ⟨3⟩ ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
    live_place_pts X86_64 pc.env { ptr := aP.widen none, aligned := true } (.own 1) (.Int aCur) u64Ty ∗
    live_place_pts X86_64 pc.env { ptr := bP.widen none, aligned := true } (.own 1) (.Int bCur) u64Ty ∗
    live_place_pts X86_64 pc.env { ptr := tmpP.widen none, aligned := true } (.own 1) (.Int 0) u64Ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = .Int (gcdNat a0 b0)⌝ -∗ NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val u64Ty -∗
      threadWP pc.env TermPost tid caller_th'))

/-- Acceptance smoke test 4: 2-arg Charon-shaped `gcd` exercising `llbc_enter_2arg_named`,
    `llbc_validate`, direct relop `llbc_switch_bool_val`, symbolic `llbc_assume`, `Rem`,
    copy without pure bounds, and live temp canceled at `Return`. -/
theorem gcd_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (a b : Nat) :
    ⊢@{IProp GF} lfn_spec pc TermPost gcdFn (gcdSpec a b) := by
  llbc_enter_2arg_named γt F tid callers caller_fr nb ub caller_ret_ptr ret_ptr a_ptr b_ptr
    ret_id a_id b_id up | Hpre HtokRet Hret HtokA Ha HtokB Hb Hdst Hcont
  dsimp only [gcdSpec]
  icases Hpre with %⟨hargs_eq, ha_lt, hb_lt⟩; cases hargs_eq
  llbc_steps
  llbc_loop smkBb 1, gcdLoopInv pc TermPost γt F tid callers caller_fr nb ub caller_ret_ptr ret_ptr a_ptr b_ptr ret_id a_id b_id up a b
  · unfold gcdLoopInv
    iexists _, _, _, _, a, b
    isplitr; · (ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by assumption, rfl, ha_lt, hb_lt, rfl⟩)
    iframe
  · llbc_loop_step _th, _hcur, Hinv, Hloop
    iunfold gcdLoopInv at Hinv
    icases Hinv with ⟨%frL, %localsL, %tmpP, %idTmp, %aCur, %bCur,
      %⟨htheq, hfnL, hpopL, hblkL, hstmtL, hlocsL, hliveL, hprovTmp, haC, hbC, hgcd⟩,
      HtokRetL, HtokAL, HtokBL, HtokTmp, HretL, HaL, HbL, HtmpL, HdstL, HcontL⟩
    subst htheq
    rcases frL with ⟨fL, locsL, popL, blkL, stmtL, exL⟩
    dsimp only at hfnL hpopL hblkL hstmtL hlocsL
    subst hfnL hpopL hblkL hstmtL hlocsL
    llbc_switch_bool_val hcond
    · have hb_ne : (bCur : Int) ≠ 0 := by simp only [evalIntRelBool, decide_eq_true_eq] at hcond; exact hcond
      have hb_nat_ne : bCur ≠ 0 := by omega
      llbc_stmt_steps
      llbc_assume Hunit
      llbc_stmt_steps
      llbc_goto
      have hrem_nat : ((aCur % bCur : Nat) : Int) = u64IntTy.bringInBounds (Int.tmod aCur bCur) := by
        have htmod : Int.tmod aCur bCur = ((aCur % bCur : Nat) : Int) := rfl
        rw [htmod]
        exact (bringInBounds_eq_of_canRepresent _ _ ((u64_canRepresent_iff _).mpr
          ⟨Int.natCast_nonneg _, by have := Nat.mod_lt aCur (Nat.pos_of_ne_zero hb_nat_ne); omega⟩)).symm
      iapply Hloop; · (ipureintro; llbc_side)
      unfold gcdLoopInv
      iexists _, _, _, _, bCur, (aCur % bCur)
      isplitr
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by assumption, hprovTmp, hbC,
          by have := Nat.mod_lt aCur (Nat.pos_of_ne_zero hb_nat_ne); omega, ?_⟩
        rw [← hgcd]; conv => rhs; unfold gcdNat
        simp [hb_nat_ne]
      rw [hrem_nat]; iframe
    · have hb0 : bCur = 0 := by simp only [evalIntRelBool, decide_eq_false_iff_not] at hcond; omega
      iclear Hloop
      llbc_steps
      llbc_return
      ipureintro
      have hgcd0 : gcdNat aCur bCur = aCur := by rw [hb0]; unfold gcdNat; simp
      rw [← hgcd, hgcd0]

/-- Charon-shaped `print_u64(x: u64) -> ()` exercising `llbc_print_u64`. -/
def printU64Fn : Function where
  locals := SpecMap.mk [(smkLoc 0, MiniRust.unitTy), (smkLoc 1, u64Ty)]
  args := [smkLoc 1]; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, { statements := [], terminator := .Intrinsic .PrintStdout [.Load (.Local (smkLoc 1))] (.Local (smkLoc 0)) (some (smkBb 1)), kind := .Regular })
    , (smkBb 1, { statements := [], terminator := .Return, kind := .Regular }) ]
  start := smkBb 0; implicit_writes := false

def printU64Spec {GF : BundledGFunctors} [OutputGS GF] (pc : ProgCtx X86_64) (s : String) (v : Int) : LFnSpec GF where
  Pre _ args := iprop(⌜args = [(.Int v, u64Ty)]⌝ ∗ output_is pc.env.stdout s)
  Post _ ret := iprop(⌜ret = unitValue⌝ ∗ output_is pc.env.stdout (s ++ toString v ++ "\n"))

/-- Acceptance smoke test 5a: `llbc_print_u64` + `unitTy` `llbc_return`. -/
theorem printU64_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (s : String) (v : Int) :
    ⊢@{IProp GF} lfn_spec pc TermPost printU64Fn (printU64Spec pc s v) := by
  llbc_enter_1arg Hpre HtokRet Hret HtokX Hx Hdst Hcont
  dsimp only [printU64Spec]
  icases Hpre with ⟨%hargs_eq, Hout⟩; cases hargs_eq
  llbc_print_u64 Hout' Hret' Hx'
  llbc_return
  isplitr; · (ipureintro; rfl)
  · iexact Hout'

/-- Charon-shaped 0-arg `gcd_main() -> ()` calling `gcd(48, 18)` (`.ByValue (.Constant ...)`)
    and `print_u64(move _1)` (`.InPlace (.Local ...)`). -/
def gcdMainFn : Function where
  locals := SpecMap.mk [(smkLoc 0, MiniRust.unitTy), (smkLoc 1, u64Ty)]
  args := []; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements := [.StorageLive (smkLoc 1)]
        terminator := .Call (.Constant (.FnPointer ⟨mkName 20⟩) fnPtrTy) .Rust
          [.ByValue (.Constant (.Int 48) u64Ty), .ByValue (.Constant (.Int 18) u64Ty)]
          (.Local (smkLoc 1)) (some (smkBb 1)) none
        kind := .Regular })
    , (smkBb 1, {
        statements := []
        terminator := .Call (.Constant (.FnPointer ⟨mkName 21⟩) fnPtrTy) .Rust
          [.InPlace (.Local (smkLoc 1))] (.Local (smkLoc 0)) (some (smkBb 2)) none
        kind := .Regular })
    , (smkBb 2, { statements := [.StorageDead (smkLoc 1)], terminator := .Return, kind := .Regular }) ]
  start := smkBb 0; implicit_writes := false

def gcdMainSpec {GF : BundledGFunctors} [OutputGS GF] (pc : ProgCtx X86_64) (s : String) : LFnSpec GF where
  Pre _ args := iprop(⌜args = []⌝ ∗ output_is pc.env.stdout s)
  Post _ ret := iprop(⌜ret = unitValue⌝ ∗ output_is pc.env.stdout (s ++ toString (gcdNat 48 18 : Int) ++ "\n"))

/-- Acceptance smoke test 5b: 0-arg caller using `llbc_enter_0arg` + 4-arg `llbc_call`
    with `.ByValue (.Constant ...)` and `.InPlace (.Local ...)` (`Operand.Move`). -/
theorem gcdMain_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (gcdPtr prPtr : ThinPointer (BasicProvenance Unit))
    (hg_ptr : pc.env.fn_ptrs.get ⟨mkName 20⟩ = some gcdPtr)
    (hg_from : (pc.env.fnFromPtr (.Ptr (gcdPtr.widen none))).run = .ret (.ok gcdFn))
    (hg_wf : Function.Wf X86_64 gcdFn pc.env.prog) (hg_vsz : Function.localsValidSize X86_64 gcdFn = true)
    (hp_ptr : pc.env.fn_ptrs.get ⟨mkName 21⟩ = some prPtr)
    (hp_from : (pc.env.fnFromPtr (.Ptr (prPtr.widen none))).run = .ret (.ok printU64Fn))
    (hp_wf : Function.Wf X86_64 printU64Fn pc.env.prog) (hp_vsz : Function.localsValidSize X86_64 printU64Fn = true)
    (s : String) :
    ⊢@{IProp GF} lfn_spec pc TermPost gcdMainFn (gcdMainSpec pc s) := by
  llbc_enter_0arg Hpre HtokRet Hret Hdst Hcont
  dsimp only [gcdMainSpec]
  icases Hpre with ⟨%hargs_eq, Hout⟩; cases hargs_eq
  ihave #Hgcd := gcd_spec pc TermPost 48 18
  ihave #Hpr := printU64_spec pc TermPost s (gcdNat 48 18)
  llbc_steps
  llbc_call hg_ptr, hg_from, hg_wf, hg_vsz
  isplitr
  · dsimp only [gcdSpec]; ipureintro; exact ⟨rfl, by omega, by omega⟩
  · iintro %r1 Hpost1 Hret1; dsimp only [gcdSpec]; icases Hpost1 with %hr1; subst hr1
    llbc_call hp_ptr, hp_from, hp_wf, hp_vsz
    isplitl [Hout]
    · dsimp only [printU64Spec]; isplitr; { ipureintro; rfl }; iexact Hout
    · iintro %r2 Hpost2 Hret2; dsimp only [printU64Spec]; icases Hpost2 with ⟨%hr2, Hout'⟩; subst hr2
      llbc_steps; llbc_return
      isplitr; { ipureintro; rfl }; iexact Hout'

/-- Acceptance smoke test 5c: `LAllFnSpecs` contextual entry (`llbc_enter_0arg_ctx`) + `llbc_call_spec`. -/
theorem gcdMain_ctx_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (specs : FnName → Option (LFnSpec GF))
    (gcdPtr prPtr : ThinPointer (BasicProvenance Unit))
    (hg_prog : pc.env.prog.functions.get ⟨mkName 20⟩ = some gcdFn)
    (hg_spec : specs ⟨mkName 20⟩ = some (gcdSpec 48 18))
    (hg_ptr : pc.env.fn_ptrs.get ⟨mkName 20⟩ = some gcdPtr)
    (hg_from : (pc.env.fnFromPtr (.Ptr (gcdPtr.widen none))).run = .ret (.ok gcdFn))
    (hg_wf : Function.Wf X86_64 gcdFn pc.env.prog) (hg_vsz : Function.localsValidSize X86_64 gcdFn = true)
    (hp_prog : pc.env.prog.functions.get ⟨mkName 21⟩ = some printU64Fn)
    (hp_spec : specs ⟨mkName 21⟩ = some (printU64Spec pc "" (gcdNat 48 18)))
    (hp_ptr : pc.env.fn_ptrs.get ⟨mkName 21⟩ = some prPtr)
    (hp_from : (pc.env.fnFromPtr (.Ptr (prPtr.widen none))).run = .ret (.ok printU64Fn))
    (hp_wf : Function.Wf X86_64 printU64Fn pc.env.prog) (hp_vsz : Function.localsValidSize X86_64 printU64Fn = true) :
    LAllFnSpecs pc TermPost specs ⊢@{IProp GF} lfn_spec pc TermPost gcdMainFn (gcdMainSpec pc "") := by
  iintro #Hall
  llbc_enter_0arg_ctx iprop(LAllFnSpecs pc TermPost specs) | #Hall' Hpre HtokRet Hret Hdst Hcont
  dsimp only [gcdMainSpec]
  icases Hpre with ⟨%hargs_eq, Hout⟩; cases hargs_eq
  llbc_steps
  llbc_call_spec hg_prog, hg_spec, hg_ptr, hg_from, hg_wf, hg_vsz
  isplitr
  · dsimp only [gcdSpec]; ipureintro; exact ⟨rfl, by omega, by omega⟩
  · iintro %r1 Hpost1 Hret1; dsimp only [gcdSpec]; icases Hpost1 with %hr1; subst hr1
    llbc_call_spec hp_prog, hp_spec, hp_ptr, hp_from, hp_wf, hp_vsz
    isplitl [Hout]
    · dsimp only [printU64Spec]; isplitr; { ipureintro; rfl }; iexact Hout
    · iintro %r2 Hpost2 Hret2; dsimp only [printU64Spec]; icases Hpost2 with ⟨%hr2, Hout'⟩; subst hr2
      llbc_steps; llbc_return
      isplitr; { ipureintro; rfl }; iexact Hout'

/-- Charon-shaped 3-arg function (`i32`, `i32`, `Bool` -> `u32`) exercising `llbc_enter_3arg`,
    `i32`/`u32` `IntWithOverflow`, direct `.Field` `Switch`, `llbc_abort`, and `llbc_unreachable`. -/
def step3ArgFn : Function where
  locals := SpecMap.mk
    [ (smkLoc 0, u32Ty), (smkLoc 1, i32Ty), (smkLoc 2, i32Ty), (smkLoc 3, .Bool)
    , (smkLoc 4, u32WithOverflowTy), (smkLoc 5, i32Ty) ]
  args := [smkLoc 1, smkLoc 2, smkLoc 3]; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements := []
        terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (smkLoc 3))))
          (SpecMap.mk [(0, smkBb 2), (1, smkBb 1)]) (smkBb 2)
        kind := .Regular })
    , (smkBb 1, {
        statements :=
          [ .StorageLive (smkLoc 5)
          , .Assign (.Local (smkLoc 5)) (.BinOp (.Int .Add) (.Load (.Local (smkLoc 1))) (.Load (.Local (smkLoc 2))))
          , .StorageDead (smkLoc 5)
          , .StorageLive (smkLoc 4)
          , .Assign (.Local (smkLoc 4)) (.BinOp (.IntWithOverflow .Add) (.Constant (.Int 10) u32Ty) (.Constant (.Int 20) u32Ty)) ]
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Field (.Local (smkLoc 4)) 1)))
          (SpecMap.mk [(0, smkBb 3), (1, smkBb 4)]) (smkBb 4)
        kind := .Regular })
    , (smkBb 3, {
        statements := [.Assign (.Local (smkLoc 0)) (.Load (.Field (.Local (smkLoc 4)) 0)), .StorageDead (smkLoc 4)]
        terminator := .Return, kind := .Regular })
    , (smkBb 4, { statements := [], terminator := .Intrinsic .Abort [] (.Local (smkLoc 0)) none, kind := .Terminate })
    , (smkBb 2, { statements := [], terminator := .Unreachable, kind := .Terminate }) ]
  start := smkBb 0; implicit_writes := false

def step3ArgSpec {GF : BundledGFunctors} (x y : Int) : LFnSpec GF where
  Pre _ args := iprop(⌜args = [(.Int x, i32Ty), (.Int y, i32Ty), (.Bool true, .Bool)]⌝)
  Post _ ret := iprop(⌜ret = .Int 30⌝)

/-- Acceptance smoke test 6a: 3-arg `i32`/`Bool`/`u32` spec with direct field `Switch`, `llbc_abort`, `llbc_unreachable`. -/
theorem step3Arg_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (x y : Int) :
    ⊢@{IProp GF} lfn_spec pc TermPost step3ArgFn (step3ArgSpec x y) := by
  llbc_enter_3arg Hpre HtokRet Hret Htok1 Hx Htok2 Hy Htok3 Hflag Hdst Hcont
  dsimp only [step3ArgSpec]
  icases Hpre with %hargs_eq; cases hargs_eq
  llbc_switch_bool hflag _
  · llbc_steps
    llbc_switch_bool_val hovf
    · have hno : u32IntTy.canRepresent (10 + 20) = true := (u32_canRepresent_iff _).mpr (by omega)
      llbc_abort
    · llbc_steps; llbc_return; ipureintro; rfl
  · llbc_unreachable

/-- Acceptance smoke test 6b: public recursive `llbc_compat_args` at arity 3. -/
theorem compat_args_3_test (prog : Program) (x y : Int) :
    ∀ loc cval cty, (loc, cval, cty) ∈ step3ArgFn.args.zip ([(.Int x, i32Ty), (.Int y, i32Ty), (.Bool true, .Bool)] : List (MrValue × Ty)) →
      ∃ aty, step3ArgFn.locals.get loc = some aty ∧ checkAbiCompatibility cty aty = .ret true ∧ cty.Wf X86_64 prog := by
  llbc_compat_args

/-- Function exercising nested LIFO tracked `llbc_storage_live`/`llbc_storage_dead`,
    `llbc_storage_dead_none`, and `llbc_storage_live_reuse`. -/
def trackedStorageFn : Function where
  locals := SpecMap.mk [(smkLoc 0, MiniRust.unitTy), (smkLoc 1, u64Ty), (smkLoc 2, u32Ty)]
  args := []; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements :=
          [ .StorageLive (smkLoc 1), .StorageLive (smkLoc 2), .StorageDead (smkLoc 2), .StorageDead (smkLoc 1)
          , .StorageDead (smkLoc 1), .StorageLive (smkLoc 1), .StorageLive (smkLoc 1), .StorageDead (smkLoc 1)
          , .Assign (.Local (smkLoc 0)) (.Tuple [] MiniRust.unitTy) ]
        terminator := .Return, kind := .Regular }) ]
  start := smkBb 0; implicit_writes := false

def unitRetSpec {GF : BundledGFunctors} : LFnSpec GF where
  Pre _ args := iprop(⌜args = []⌝)
  Post _ ret := iprop(⌜ret = unitValue⌝)

/-- Acceptance smoke test 7a: 2 nested LIFO tracked locals (`u64Ty` and `u32Ty`) via
    `llbc_storage_live`/`llbc_storage_dead` across intervening frames and multiple `pty`s,
    plus `llbc_storage_dead_none` and `llbc_storage_live_reuse`. -/
theorem trackedStorage_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (pty1 pty2 : PolyTyId) (rty1 rty2 : ResolvedTy)
    (hres1 : (emptyInstCtx (GF := GF) pc).resolvePoly? pty1 false 64 = .ok rty1)
    (hres2 : (emptyInstCtx (GF := GF) pc).resolvePoly? pty2 false 64 = .ok rty2)
    (hrty1 : rty1.ty = u64Ty) (hrty2 : rty2.ty = u32Ty) :
    ⊢@{IProp GF} lfn_spec pc TermPost trackedStorageFn unitRetSpec := by
  llbc_enter_0arg Hpre HtokRet Hret Hdst Hcont
  dsimp only [unitRetSpec]
  icases Hpre with %hargs_eq; cases hargs_eq
  llbc_storage_live pty1, hres1 | id1 ba1 hlive1 Hloc1 Hown1
  · rw [hrty1]; exact ty_layout_u64_X86_64
  · rw [hrty1]; exact ty_wf_u64_X86_64 _
  · rw [hrty1]; dsimp only [SpecMap.get, List.find?]; rfl
  · llbc_storage_live pty2, hres2 | id2 ba2 hlive2 Hloc2 Hown2
    · rw [hrty2]; exact ty_layout_u32_X86_64
    · rw [hrty2]; exact ty_wf_u32_X86_64 _
    · rw [hrty2]; dsimp only [SpecMap.get, List.find?]; rfl
    · llbc_storage_dead
      llbc_storage_dead
      llbc_storage_dead_none
      llbc_storage_live_raw
      llbc_storage_live_reuse
      llbc_storage_dead_raw
      llbc_assign
      llbc_return
      ipureintro; rfl

/-- Safe-pointer (`&u64`) function exercising `llbc_enter_1arg`, `llbc_validate_ref`, and `llbc_return_safe`. -/
def safeRefReadFn : Function where
  locals := SpecMap.mk [(smkLoc 0, u64Ty), (smkLoc 1, u64ShrRefTy)]
  args := [smkLoc 1]; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements := [.Validate (.Local (smkLoc 1)) true, .Assign (.Local (smkLoc 0)) (.Constant (.Int 7) u64Ty)]
        terminator := .Return, kind := .Regular }) ]
  start := smkBb 0; implicit_writes := false

/-- Acceptance smoke test 7b: `llbc_validate_ref` on `&u64` + `llbc_return_safe`. -/
theorem safeRefRead_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (tp : ThinPointer (BasicProvenance Unit)) (al : Bool) (dq : DFrac) (v : Int) :
    let p : MrPlace := { ptr := tp.widen none, aligned := al };
    ⊢@{IProp GF} lfn_spec pc TermPost safeRefReadFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p.ptr, u64ShrRefTy)]⌝ ∗
          live_place_pts X86_64 pc.env p dq (.Int v) u64Ty ∗ live_place_inbounds X86_64 p ⟨8⟩),
        Post := fun _ ret => iprop(⌜ret = .Int 7⌝ ∗ live_place_pts X86_64 pc.env p dq (.Int v) u64Ty) } := by
  intro p
  llbc_enter_1arg Hpre HtokRet Hret HtokR Hr Hdst Hcont
  icases Hpre with ⟨%hargs_eq, Hpt, #Hinb⟩; cases hargs_eq
  llbc_validate_ref Hr', Hpt'
  llbc_assign
  ihave #Hv7 := val_valid_int_of_canRepresent (T := X86_64) (GF := GF) pc.env 7 u64IntTy (by decide)
  llbc_return_safe iprop(val_valid X86_64 pc.env (.Int 7) u64Ty) |
    (by iintro #Hv'; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost _ (Ms := ⊤) pc.env (.Int 7) u64Ty ty_hasNoSafePtrs_u64 $$ Hv'; iapply wpi_wand $$ Hdf; iintro %u _; cases u; iexact Hv')
  iintro _
  isplitr; · (ipureintro; rfl)
  · iexact Hpt'

abbrev u32Pointee : PointeeInfo := ⟨.Sized ⟨4⟩ ⟨2⟩, true, .Sized [], true, true⟩
abbrev u32ShrRefTy : Ty := .Ptr (.Ref .Immutable u32Pointee)

/-- Safe-pointer (`&u32`) function exercising `llbc_validate_ref` on a non-`u64` reference. -/
def safeRefU32Fn : Function where
  locals := SpecMap.mk [(smkLoc 0, u32Ty), (smkLoc 1, u32ShrRefTy)]
  args := [smkLoc 1]; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, {
        statements := [.Validate (.Local (smkLoc 1)) true, .Assign (.Local (smkLoc 0)) (.Constant (.Int 7) u32Ty)]
        terminator := .Return, kind := .Regular }) ]
  start := smkBb 0; implicit_writes := false

/-- Acceptance smoke test 7c: `llbc_validate_ref` on `&u32` + `llbc_return_safe`. -/
theorem safeRefU32_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (tp : ThinPointer (BasicProvenance Unit)) (al : Bool) (dq : DFrac) (v : Int) :
    let p : MrPlace := { ptr := tp.widen none, aligned := al };
    ⊢@{IProp GF} lfn_spec pc TermPost safeRefU32Fn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p.ptr, u32ShrRefTy)]⌝ ∗
          live_place_pts X86_64 pc.env p dq (.Int v) u32Ty ∗ live_place_inbounds X86_64 p ⟨4⟩),
        Post := fun _ ret => iprop(⌜ret = .Int 7⌝ ∗ live_place_pts X86_64 pc.env p dq (.Int v) u32Ty) } := by
  intro p
  llbc_enter_1arg Hpre HtokRet Hret HtokR Hr Hdst Hcont
  icases Hpre with ⟨%hargs_eq, Hpt, #Hinb⟩; cases hargs_eq
  llbc_validate_ref Hr', Hpt'
  llbc_assign
  ihave #Hv7 := val_valid_int_of_canRepresent (T := X86_64) (GF := GF) pc.env 7 u32IntTy (by decide)
  llbc_return_safe iprop(val_valid X86_64 pc.env (.Int 7) u32Ty) |
    (by iintro #Hv'; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost _ (Ms := ⊤) pc.env (.Int 7) u32Ty (ty_hasNoSafePtrs_int u32IntTy) $$ Hv'; iapply wpi_wand $$ Hdf; iintro %u _; cases u; iexact Hv')
  iintro _
  isplitr; · (ipureintro; rfl)
  · iexact Hpt'

/-- Function exercising live `Terminator.Intrinsic .Abort`. -/
def liveAbortFn : Function where
  locals := SpecMap.mk [(smkLoc 0, MiniRust.unitTy)]
  args := []; ret := smkLoc 0; calling_convention := .Rust
  blocks := SpecMap.mk
    [ (smkBb 0, { statements := [], terminator := .Intrinsic .Abort [] (.Local (smkLoc 0)) none, kind := .Terminate }) ]
  start := smkBb 0; implicit_writes := false

/-- Acceptance smoke test 7d: live-abort branch of `llbc_abort` via `lcfg_abort_local`. -/
theorem liveAbort_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) :
    ⊢@{IProp GF} lfn_spec pc (fun ti => iprop(⌜ti = .Abort⌝)) liveAbortFn unitRetSpec := by
  llbc_enter_0arg Hpre HtokRet Hret Hdst Hcont
  dsimp only [unitRetSpec]
  icases Hpre with %hargs_eq; cases hargs_eq
  llbc_abort
  ipureintro; rfl

end TacticsSmokeTest

end LLBC
