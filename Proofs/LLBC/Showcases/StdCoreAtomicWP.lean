/-
  Standard Core Atomic, Slice Metadata, and Interior Mutability Shims (`Showcases/StdCoreAtomicWP.lean`).

  Companion to `Showcases/StdCoreShimsWP.lean`, providing reusable, parametric `live_fn_spec`
  combinators matching the exact Charon `0.1.340` monomorphized MiniRust CFGs for:

  - Section 1: Mask-opening Deref/Inbounds View-Shift Helpers, Slice/Field `AddrOf (.Deref ...)`,
    `IntToInt (GetDiscriminant)`, and `CellAndArc` `arcHandle_count_inbounds_vs`.
  - Section 2: `containers.llbc` Slice/Metadata Shims (`ptr::metadata`, `slice::len`).
  - Section 3: `arc.llbc` `UnsafeCell::{new, get}` and `AtomicUsize::{new, as_ptr}`
    (parametric over arbitrary inbounds view-shift resources, specialized to both direct
    `live_place_pts` and `CellAndArc`'s `arcHandle`).
  - Section 4: `arc.llbc` Atomic Operations (`fence` → `atomic_fence`, `atomic_add`/`atomic_sub`,
    `AtomicUsize::{fetch_add, fetch_sub}`, and end-to-end `arcHandle` `clone`/`drop` specs).
-/
import Proofs.LLBC.Showcases.StdCoreShimsWP
import Proofs.LLBC.LiveTacticsBorrows
import Proofs.LLBC.IrisExt.LiveAtomicSpecialWP
import Proofs.LLBC.Lib.CellAndArc

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Lib

/-! ## Section 1: Core Stepping, Mask-Opening Inbounds & Deref Helpers -/

section CoreAtomicHelpers

private theorem wpi_evalPlace_local_pure {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env (.Local loc))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} :=
  iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc

private theorem later_exists_fupd_here {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {α : Sort _} {E : CoPset} {Φ : α → IProp GF} :
    (▷ ∃ a : α, Φ a) ⊢@{IProp GF} |={E}=> ∃ a : α, ▷ Φ a :=
  BI.Entails.trans (BI.Entails.trans BI.later_exists_false fupd_intro) fupd_except0

private theorem checkAbiCompat_raw_self (mk : PointerMetaKind) (hmk : mk = .None ∨ mk = .ElementCount) :
    checkAbiCompatibility (.Ptr (.Raw mk)) (.Ptr (.Raw mk)) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; rcases hmk with rfl | rfl <;> rfl

private theorem checkAbiCompat_usize_self (T : Type) [Target T] :
    checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true := by
  unfold checkAbiCompatibility IntType.usizeTy; dsimp only [BEq.beq]; cases Target.ptrSize T with | mk raw =>
  change Pure.pure (Signedness.Unsigned == Signedness.Unsigned && ({ raw := raw } : Size) == { raw := raw }) = ITree.ret true
  congr 1; exact (Bool.and_eq_true _ _).mpr ⟨rfl, Nat.beq_refl raw⟩

private theorem usizeTy_layout?_exists {T : Type} [Target T] {prog : Program} (hwf : (Ty.Int (IntType.usizeTy T)).Wf T prog) :
    ∃ al, (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) al) := by
  have hok : (Ty.Int (IntType.usizeTy T)).checkWf T prog = .ok () := by
    unfold Ty.Wf at hwf; cases hc : (Ty.Int (IntType.usizeTy T)).checkWf T prog with | ok _ => rfl | error _ => rw [hc] at hwf; cases hwf
  unfold Ty.checkWf at hok; obtain ⟨_, _, hlay_ok⟩ := wf_bind_ok _ _ _ hok
  have hdo : (do
      let some layout := (Ty.Int (IntType.usizeTy T)).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog; layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Int (IntType.usizeTy T)).metaKind) "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok () := hlay_ok
  cases h : (IntType.usizeTy T).align? T with
  | none => have hnone : (Ty.Int (IntType.usizeTy T)).layout? T = none := by unfold Ty.layout?; rw [h]
            rw [hnone] at hdo; cases hdo
  | some al => exact ⟨al, by unfold Ty.layout?; rw [h]; rfl⟩

private theorem ord_then_eq_loc (o : Ordering) : o.then .eq = o := by cases o <;> rfl

private instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_loc, ord_then_eq_loc]; exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab; change Ordering.isLE ((compare br cr).then .eq) = true at hbc; change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_loc] at hab hbc ⊢; exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by cases a with | mk ar => change (compare ar ar).then .eq = .eq; rw [ord_then_eq_loc]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h; rw [ord_then_eq_loc] at h; congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private theorem sm_get_none_of_perm_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {live : List (K × V)} (hperm : m.entries.Perm live) (hnot : ∀ v, (k, v) ∉ live) : m.get k = none := by
  unfold SpecMap.get; cases h : m.entries.find? (fun p => compare p.1 k == .eq) with
  | none => rfl
  | some p => exfalso; have hmem := List.mem_of_find?_eq_some h; have heq := Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp (List.find?_some (p := fun q : K × V => compare q.1 k == .eq) h))
              exact hnot p.2 (by have := hperm.subset hmem; rwa [← heq])

private theorem sm_get_of_mem_sorted {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V} (hs : specMapSorted m) (hin : (k, v) ∈ m.entries) : m.get k = some v := by
  cases m with | mk entries => induction entries with
  | nil => cases hin
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩; obtain ⟨hhead, htl⟩ := List.pairwise_cons.mp hs; simp only [SpecMap.get, List.find?]
    rcases List.mem_cons.mp hin with hhd | htl_mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd; simp [Std.ReflOrd.compare_self]
    · have hlt : compare ek k = .lt := beq_iff_eq.mp (hhead (k, v) htl_mem); simp only [hlt]; exact ih htl htl_mem

private theorem sm_get_of_perm_sorted {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V} {live : List (K × V)} (hs : specMapSorted m) (hperm : m.entries.Perm live) (hmem : (k, v) ∈ live) : m.get k = some v :=
  sm_get_of_mem_sorted hs (hperm.symm.subset hmem)

private theorem sm_remove_cons {K V : Type} [Ord K] (k ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt => let res := (SpecMap.mk tl).remove k; (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove; dsimp only; conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem sm_remove_perm_of_sorted {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hs : specMapSorted m) (hget : m.get k = some v) : (m.remove k).1 = some v ∧ specMapSorted (m.remove k).2 ∧ m.entries.Perm ((k, v) :: (m.remove k).2.entries) := by
  cases m with | mk entries => induction entries with
  | nil => simp [SpecMap.get] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩; obtain ⟨hhead, htl⟩ := List.pairwise_cons.mp hs; rw [sm_remove_cons]
    cases hcmp : compare k ek with
    | lt =>
      exfalso; cases hf : List.find? (fun p => compare p.1 k == .eq) ((ek, ev) :: tl) with
      | none => simp [SpecMap.get, hf] at hget
      | some p =>
        have hin := List.mem_of_find?_eq_some hf; have heq := Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp (List.find?_some (p := fun q : K × V => compare q.1 k == .eq) hf))
        rcases List.mem_cons.mp hin with h0 | h1
        · subst h0; dsimp only at heq; subst heq; rw [Std.ReflOrd.compare_self] at hcmp; cases hcmp
        · have h2 : compare ek _ = .lt := beq_iff_eq.mp (hhead _ h1); rw [heq] at h2; have hsw := Std.OrientedOrd.eq_swap (a := k) (b := ek); rw [hcmp] at hsw; rw [h2] at hsw; cases hsw
    | eq => have heq := Std.LawfulEqOrd.eq_of_compare hcmp; subst heq; simp only [SpecMap.get, List.find?, Std.ReflOrd.compare_self, beq_self_eq_true] at hget
            injection hget with hp; subst hp; exact ⟨rfl, htl, List.Perm.refl _⟩
    | gt =>
      have hne : (compare ek k == .eq) = false := by have hsw := Std.OrientedOrd.eq_swap (a := ek) (b := k); rw [hcmp] at hsw; simp [hsw]
      obtain ⟨h1, _, h3⟩ := ih htl (by simpa [SpecMap.get, List.find?, hne] using hget); refine ⟨h1, ?_, (List.Perm.cons (ek, ev) h3).trans (List.Perm.swap (k, v) (ek, ev) _)⟩; have hsr := specMapSorted_remove (SpecMap.mk ((ek, ev) :: tl)) k hs; rw [sm_remove_cons, hcmp] at hsr; exact hsr

private theorem step_storageLive_perm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (size : Size) (align : Align) (live : List (LocalName × ThinPointer (BasicProvenance Unit))) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc)) (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized size align)) (hsz : Target.validSize T size = true) (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries live) (hnotmem : ∀ p, (loc, p) ∉ live) :
    iprop(▷ (∀ ptr id (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        ⌜ptr.provenance = some (id, ()) ∧ ptr.addr > 0 ∧ align.isAligned ptr.addr = true ∧ SpecInt.inBounds (ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
        ⌜specMapSorted locals' ∧ List.Perm locals'.entries ((loc, ptr) :: live)⌝ -∗
        stackSlotTok T id .Stack ptr.addr size align -∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hnone : fr.locals.get loc = none := sm_get_none_of_perm_not_mem hperm hnotmem; iintro Hcont; iapply (live_wp_storageLive_fresh env TermPost tid exits callers fr up blk loc ty size align hblk hne hstmt hfty hlay hnone hsz); inext; iintro %id %addr %⟨hgt, hal, hinb⟩ Htok Hun; let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }; iapply Hcont $$ %ptr %id %(fr.locals.insertOnly loc ptr) [] [] Htok Hun
  · ipureintro; exact ⟨rfl, hgt, hal, hinb⟩
  · ipureintro; exact ⟨specMapSorted_insertOnly fr.locals loc ptr hsorted, (specMap_perm_insertOnly_of_get_none fr.locals loc ptr hnone).trans (List.Perm.cons (loc, ptr) hperm)⟩

private theorem step_storageDead_perm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (sz : Size) (al : Align) (live rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc)) (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hprov : ptr.provenance = some (id, ())) (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries live) (hperm_live : List.Perm live ((loc, ptr) :: rest)) :
    iprop(▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))), ⌜specMapSorted locals' ∧ List.Perm locals'.entries rest⌝ -∗
         cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hget : fr.locals.get loc = some ptr := sm_get_of_perm_sorted hsorted hperm (hperm_live.mem_iff.mpr (List.mem_cons_self ..)); obtain ⟨hrem1, hsorted', hperm_rem⟩ := sm_remove_perm_of_sorted fr.locals loc ptr hsorted hget; let locals' := (fr.locals.remove loc).2; iintro ⟨Htok, Hun, Hk⟩; iapply (live_wp_storageDead_slot_res env TermPost tid exits callers fr up blk loc ptr locals' hblk hne hstmt (Prod.ext hrem1 rfl)); inext; isplitl [Htok Hun]
  · iapply (live_local_slot_res_of_uninit env fr.func loc ptr id sz al ty hfty hlay hprov); iframe Htok Hun
  · iapply Hk $$ %locals'; ipureintro; exact ⟨hsorted', ((hperm_rem.symm.trans hperm).trans hperm_live).cons_inv⟩

private theorem enter_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : List (ThinPointer (BasicProvenance Unit))) (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty),
      func.locals.get func.ret = some callee_ret_ty → fr_locals.entries.Perm ((func.ret, ret_ptr) :: List.zip func.args arg_ptrs) →
        List.length func.args = List.length args → arg_ptrs.length = List.length args → specMapSorted fr_locals →
        have callee_fr : StackFrame (BasicMem T) := ⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, func.start, 0, ()⟩;
        (Pre args ∗ live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗ live_frame_args_pts T env callee_fr func.args arg_ptrs args ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢ live_fn_spec env TermPost func Pre Post := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up; iapply live_fn_wp_enter_cfg; exact Henter tid callers caller_fr nb ub caller_ret_ptr up

private theorem enter_fn_spec_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ : IProp GF) [Persistent Δ]
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : List (ThinPointer (BasicProvenance Unit))) (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty),
      func.locals.get func.ret = some callee_ret_ty → fr_locals.entries.Perm ((func.ret, ret_ptr) :: List.zip func.args arg_ptrs) →
        List.length func.args = List.length args → arg_ptrs.length = List.length args → specMapSorted fr_locals →
        have callee_fr : StackFrame (BasicMem T) := ⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, func.start, 0, ()⟩;
        (Δ ∗ Pre args ∗ live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗ live_frame_args_pts T env callee_fr func.args arg_ptrs args ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iintro #HΔ
  have hbase : ⊢ live_fn_spec env TermPost func (fun args => iprop(Δ ∗ Pre args)) Post := by
    iapply enter_fn_spec; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret hperm hlen1 hlen2 hsorted; iintro ⟨⟨HΔ', Hpre⟩, Hret, Hargs, HdstU, Hcont⟩; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret hperm hlen1 hlen2 hsorted); iframe HΔ' Hpre Hret Hargs HdstU Hcont
  ihave #H := hbase; unfold live_fn_spec live_fn_wp; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty Hmeta Hpre Hret Hargs HdstU Hcont; iapply H $$ Hmeta [Hpre] Hret Hargs HdstU Hcont; isplitr; { iexact HΔ }; iexact Hpre

private theorem step_opt_validate_local_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind) (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩) (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p) (hwf : ty.Wf T env.prog) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩
  cases retag
  · have hfr : ({ fr with next_stmt := pre.length + 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    have hfr' : ({ fr with next_stmt := ↑pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := hfr; rw [hfr']; iapply Hk $$ Hp HD
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = ITree.ret (Statement.Validate (PlaceExpr.Local loc) false) := by rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up _ loc false ty p v D hblk hne hidx hfloc hloc hwf hd); inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp HD; rw [← hn]; iapply Hk $$ Hp HD

private theorem enter_1arg_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align)
    (inVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (id_ret id0 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) → specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] →
        (Δ ∗ Extra ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩; icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩; dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted (by simpa [hret, hargs] using hperm)); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem enter_3arg_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 a1 a2 : LocalName) (b0 : BbName) (a0Ty a1Ty a2Ty retTy : Ty) (sz0 sz1 sz2 rsz : Size) (al0 al1 al2 ral : Align)
    (v0 v1 v2 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty) (hfa2 : func.locals.get a2 = some a2Ty) (hlay0 : a0Ty.layout? T = some (.Sized sz0 al0)) (hlay1 : a1Ty.layout? T = some (.Sized sz1 al1)) (hlay2 : a2Ty.layout? T = some (.Sized sz2 al2)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(v0, a0Ty), (v1, a1Ty), (v2, a2Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 p1 p2 : ThinPointer (BasicProvenance Unit)) (id_ret id0 id1 id2 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) → p1.provenance = some (id1, ()) → p2.provenance = some (id2, ()) → specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)] →
        (Δ ∗ Extra ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr sz0 al0 ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 a0Ty ∗
          stackSlotTok T id1 .Stack p1.addr sz1 al1 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 a1Ty ∗
          stackSlotTok T id2 .Stack p2.addr sz2 al2 ∗ live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 a2Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
  · cases hlen2
  · cases hlen2
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [a1, a2] hargs p0 [p1, p2] (v0, a0Ty) [(v1, a1Ty), (v2, a2Ty)] $$ Hargs_fr with ⟨Harg0, Hrest1⟩
    icases live_frame_args_pts_cons env callee_fr [a1, a2] a1 [a2] rfl p1 [p2] (v1, a1Ty) [(v2, a2Ty)] $$ Hrest1 with ⟨Harg1, Hrest2⟩
    icases live_frame_args_pts_cons env callee_fr [a2] a2 [] rfl p2 [] (v2, a2Ty) [] $$ Hrest2 with ⟨Harg2, _⟩
    icases live_frame_arg_pts_unpack env callee_fr a0 p0 v0 a0Ty a0Ty sz0 al0 hfa0 hlay0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    icases live_frame_arg_pts_unpack env callee_fr a1 p1 v1 a1Ty a1Ty sz1 al1 hfa1 hlay1 $$ Harg1 with ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
    icases live_frame_arg_pts_unpack env callee_fr a2 p2 v2 a2Ty a2Ty sz2 al2 hfa2 hlay2 $$ Harg2 with ⟨%id2, %⟨_, _, hprov2, _, _, _⟩, Htok2, Hp2⟩
    dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 p2 id_ret id0 id1 id2 hprov_ret hprov0 hprov1 hprov2 hsorted (by simpa [hret, hargs] using hperm)); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem step_dead_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (tmp : LocalName) (ptmp : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty) (idtmp : AllocId) (tsz : Size) (tal : Align) (b_cur : BbName) (next_stmt : Int) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne : (next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM next_stmt = .ret (.StorageDead tmp)) (hftmp : func.locals.get tmp = some tmpTy) (hlay : tmpTy.layout? T = some (.Sized tsz tal)) (hprov : ptmp.provenance = some (idtmp, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((tmp, ptmp) :: rest)) :
    stackSlotTok T idtmp .Stack ptmp.addr tsz tal ∗ live_place_pts_uninit T env { ptr := ptmp.widen none, aligned := true } (.own 1) tmpTy ∗
    (∀ locs', ⌜specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hunt, Hk⟩
  iapply (step_storageDead_perm env TermPost _ _ _ _ up _ tmp ptmp tmpTy idtmp tsz tal ((tmp, ptmp) :: rest) rest) <;> (first | exact hbb | rfl | exact hne | exact hstmt | exact hftmp | exact hlay | exact hprov | exact hsorted | exact hperm | exact List.Perm.refl _ | skip)
  inext; isplitl [Htok]; { iexact Htok }; isplitl [Hunt]; { iexact Hunt }; iintro %locs' %hp; iapply Hk; ipureintro; exact hp

private theorem step_dead_pts {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (tmp : LocalName) (ptmp : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty) (v : MrValue) (idtmp : AllocId) (tsz : Size) (tal : Align) (b_cur : BbName) (next_stmt : Int) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne : (next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM next_stmt = .ret (.StorageDead tmp)) (hftmp : func.locals.get tmp = some tmpTy) (hlay : tmpTy.layout? T = some (.Sized tsz tal)) (hprov : ptmp.provenance = some (idtmp, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((tmp, ptmp) :: rest)) :
    stackSlotTok T idtmp .Stack ptmp.addr tsz tal ∗ live_place_pts T env { ptr := ptmp.widen none, aligned := true } (.own 1) v tmpTy ∗
    (∀ locs', ⌜specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hpt, Hk⟩; ihave Hunt := (live_place_pts_to_uninit env _ (.own 1) v tmpTy) $$ Hpt; iapply (step_dead_uninit env TermPost tid callers func locs spa up tmp ptmp tmpTy idtmp tsz tal b_cur next_stmt rest blk hbb hne hstmt hftmp hlay hprov hsorted hperm); iframe Htok Hunt Hk

private theorem step_live_load_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (tmp src : LocalName) (psrc : ThinPointer (BasicProvenance Unit)) (ty : Ty) (v : MrValue) (sz : Size) (al : Align) (b_cur : BbName) (next_stmt : Int) (entries : List (LocalName × ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne1 : (next_stmt == blk.statements.len) = false) (hstmt1 : blk.statements.indexAtM next_stmt = .ret (.StorageLive tmp)) (hne2 : ((next_stmt + 1) == blk.statements.len) = false)
    (hstmt2 : blk.statements.indexAtM (next_stmt + 1) = .ret (.Assign (.Local tmp) (.Load (.Local src)))) (hftmp : func.locals.get tmp = some ty) (hfsrc : func.locals.get src = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hsz : Target.validSize T sz = true) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries entries) (hfresh : ∀ p, (tmp, p) ∈ entries → False) (hsrc_mem : (src, psrc) ∈ entries) :
    live_place_pts T env { ptr := psrc.widen none, aligned := true } (.own 1) v ty ∗
    (∀ pt id locs', ⌜pt.provenance = some (id, ()) ∧ specMapSorted locs' ∧ List.Perm locs'.entries ((tmp, pt) :: entries)⌝ -∗
      stackSlotTok T id .Stack pt.addr sz al -∗ live_place_pts T env { ptr := pt.widen none, aligned := true } (.own 1) v ty -∗
      live_place_pts T env { ptr := psrc.widen none, aligned := true } (.own 1) v ty -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1 + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpsrc, Hk⟩; have hget_src := sm_get_of_perm_sorted hsorted hperm hsrc_mem
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ tmp ty sz al entries) <;> (first | exact hbb | rfl | exact hne1 | exact hstmt1 | exact hftmp | exact hlay | exact hsz | exact hsorted | exact hperm | exact hfresh | skip)
  inext; iintro %pt %id %locs' %⟨hprov, _, _, _⟩ %⟨hsorted', hperm'⟩ Htok Hun; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ tmp src ty pt psrc (.own 1) v) <;> (first | exact hbb | rfl | exact hne2 | exact hstmt2 | exact hftmp | exact hfsrc | exact hget_src | exact sm_get_of_perm_sorted hsorted' hperm' (by simp [hsrc_mem]) | exact hwf | exact hno | skip)
  inext; isplitl [Hun]; { iexact Hun }; isplitl [Hpsrc]; { iexact Hpsrc }; iintro Hpt Hpsrc; iapply Hk $$ %pt %id %locs' %⟨hprov, hsorted', hperm'⟩ Htok Hpt Hpsrc

private theorem step_opt_validate_local_noSafe
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind) (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩) (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hd : val_valid T env v ty ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, val_valid T env v ty }} := by
    iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv; iapply IrisITree.wpi_wand $$ Hdf; iintro %_ _; iexact Hv
  iintro ⟨Hp, Hk⟩; icases live_place_pts_extract_val_valid env { ptr := p.widen none, aligned := true } (.own 1) v ty $$ Hp with ⟨Hp, #Hv⟩
  iapply (step_opt_validate_local_ptr hwide env TermPost tid exits callers fr up retag pre post term kind loc ty p v (val_valid T env v ty) hblk hn hfloc hloc hwf hd)
  isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp _; iapply Hk $$ Hp

private theorem step_call_0arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (dstLoc : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (dstTy : Ty) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [] (.Local dstLoc) (some ba) bu) (hfdst : func.locals.get dstLoc = some dstTy) (hgdst : locs.get dstLoc = some pdst) (hwf_dst : dstTy.Wf T env.prog) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = []) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ Pre [] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [] dstLoc ba bu calleeFn calleePtr pdst dstTy dstTy Pre Post (Pargs := Pre []) (Qargs := iprop(emp)) (evalArgs := [])) <;> (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro Hpre; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; iempintro }; isplitl [Hpre]; { iexact Hpre }; iempintro
  · simp [hCArgs]
  · intro loc cval cty hm; simp [hCArgs] at hm
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hpre]; { iexact Hpre }; isplitr; { iexact Hcal }; iintro %rv _ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hpdst

private theorem step_call_1arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (argLoc dstLoc c0 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (argTy dstTy c0Ty : Ty) (argVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu) (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst)
    (hwf_arg : argTy.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno_arg : argTy.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗
        live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy -∗
          live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hparg, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local argLoc)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy)) (evalArgs := [(argVal, argTy)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hparg, Hpre⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ argLoc [] _ _ up argTy parg argVal) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hno_arg | skip); isplitl [Hparg]; { iexact Hparg }; iintro Hunarg' #Hv'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { simp [listSep]; isplitr; { iexact Hv' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; iexact Hunarg'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hpre]; { iframe Hparg Hpre }; isplitr; { iexact Hcal }; iintro %rv Hunarg' Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst

private theorem step_call_1arg_pre_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int)
    (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (argLoc dstLoc c0 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (argTy dstTy c0Ty : Ty) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu) (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst)
    (hwf_arg : argTy.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno_dst : dstTy.hasNoSafePtrs = true) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true)
    (hd_pre : Pre [(argVal, argTy)] ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal argTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Pre [(argVal, argTy)] }})
    (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗
        Pre [(argVal, argTy)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hparg, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local argLoc)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)])) (Qargs := iprop(live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy)) (evalArgs := [(argVal, argTy)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hparg, Hpre⟩; iapply (evalArgsWP_inPlace_local_ptr env TermPost _ argLoc [] _ _ up argTy parg argVal (Pre [(argVal, argTy)])) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hd_pre | skip)
    isplitl [Hparg]; { iexact Hparg }; isplitl [Hpre]; { iexact Hpre }; iintro Hunarg' #Hv' Hpre'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv' }; iempintro }; isplitl [Hpre']; { iexact Hpre' }; iexact Hunarg'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hpre]; { iframe Hparg Hpre }; isplitr; { iexact Hcal }; iintro %rv Hunarg' Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst

private theorem step_call_3arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr p0 p1 p2 pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (arg0 arg1 arg2 dstLoc c0 c1 c2 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement)
    (ty0 ty1 ty2 dstTy c0Ty c1Ty c2Ty : Ty) (v0 v1 v2 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1), .InPlace (.Local arg2)] (.Local dstLoc) (some ba) bu)
    (hf0 : func.locals.get arg0 = some ty0) (hf1 : func.locals.get arg1 = some ty1) (hf2 : func.locals.get arg2 = some ty2) (hfdst : func.locals.get dstLoc = some dstTy) (hg0 : locs.get arg0 = some p0) (hg1 : locs.get arg1 = some p1) (hg2 : locs.get arg2 = some p2) (hgdst : locs.get dstLoc = some pdst)
    (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf2 : ty2.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno0 : ty0.hasNoSafePtrs = true) (hno1 : ty1.hasNoSafePtrs = true) (hno2 : ty2.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0, c1, c2]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty) (hCA2 : calleeFn.locals.get c2 = some c2Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat0 : checkAbiCompatibility ty0 c0Ty = .ret true) (hcompat1 : checkAbiCompatibility ty1 c1Ty = .ret true) (hcompat2 : checkAbiCompatibility ty2 c2Ty = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗
        live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        Pre [(v0, ty0), (v1, ty1), (v2, ty2)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗ live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2 -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hp0, Hp1, Hp2, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention
    [.InPlace (.Local arg0), .InPlace (.Local arg1), .InPlace (.Local arg2)] dstLoc ba bu calleeFn calleePtr pdst dstTy dstTy Pre Post
    (Pargs := iprop(live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗ Pre [(v0, ty0), (v1, ty1), (v2, ty2)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 ∗ live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 ∗ live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2))
    (evalArgs := [(v0, ty0), (v1, ty1), (v2, ty2)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hp0, Hp1, Hp2, Hpre⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg0 [.InPlace (.Local arg1), .InPlace (.Local arg2)] _ _ up ty0 p0 v0) <;> (first | exact hf0 | exact hg0 | exact hwf0 | exact hno0 | skip); isplitl [Hp0]; { iexact Hp0 }; iintro Hun0' #Hv0'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg1 [.InPlace (.Local arg2)] _ _ up ty1 p1 v1) <;> (first | exact hf1 | exact hg1 | exact hwf1 | exact hno1 | skip); isplitl [Hp1]; { iexact Hp1 }; iintro Hun1' #Hv1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg2 [] _ _ up ty2 p2 v2) <;> (first | exact hf2 | exact hg2 | exact hwf2 | exact hno2 | skip); isplitl [Hp2]; { iexact Hp2 }; iintro Hun2' #Hv2'
    iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv0' }; isplitr; { iexact Hv1' }; isplitr; { iexact Hv2' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; isplitl [Hun0']; { iexact Hun0' }; isplitl [Hun1']; { iexact Hun1' }; iexact Hun2'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c0Ty, hCA0, hcompat0, hwf0⟩
    · exact ⟨c1Ty, hCA1, hcompat1, hwf1⟩
    · exact ⟨c2Ty, hCA2, hcompat2, hwf2⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hp0 Hp1 Hp2 Hpre]; { iframe Hp0 Hp1 Hp2 Hpre }; isplitr; { iexact Hcal }; iintro %rv ⟨Hun0', Hun1', Hun2'⟩ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hun2' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hun2' Hpdst

private theorem step_ret_1arg {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ret a0 : LocalName) (ret_ptr p0 caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (a0Ty retTy : Ty) (inVal outVal : MrValue) (id_ret id0 : AllocId) (asz rsz : Size) (aal ral : Align) (b_cur : BbName) (next_stmt : Int) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hret : func.ret = ret) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_r : retTy.hasNoSafePtrs = true) (hwf_r : retTy.Wf T env.prog) (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries [(ret, ret_ptr), (a0, p0)]) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (heq_ret : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) :
    stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy ∗
    stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = outVal⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok_r, Hpr, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr retTy outVal id_ret rsz ral [(a0, p0)] (fun ret_val => iprop(⌜ret_val = outVal⌝))) <;> (first | exact hbb | exact heq_ret | exact hterm | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted hperm (by simp)) | (rw [hret]; exact hperm) | exact hprov_ret | exact hlay_r | exact hwf_r | exact hno_r | skip)
  iframe Htok_r Hpr HdstU Hcont; isplitl [Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts env func a0 p0 id0 asz aal inVal a0Ty hfa0 hlay_a hprov0); iframe Htok0 Hp0
    iempintro
  · ipureintro; rfl

private theorem step_ret_1arg_post {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ret : LocalName) (ret_ptr caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (retTy : Ty) (outVal : MrValue) (id_ret : AllocId) (rsz : Size) (ral : Align) (b_cur : BbName) (next_stmt : Int)
    (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (Post : MrValue → IProp GF)
    (hret : func.ret = ret) (hfret : func.locals.get ret = some retTy) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_r : retTy.hasNoSafePtrs = true) (hwf_r : retTy.Wf T env.prog)
    (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((ret, ret_ptr) :: rest)) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (heq_ret : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) :
    stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ∗
    listSep (live_local_slot_res T env func) rest ∗ Post outVal ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok_r, Hpr, HdstU, Hcont, Hrest, Hpost⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr retTy outVal id_ret rsz ral rest Post) <;>
    (first | exact hbb | exact heq_ret | exact hterm | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted hperm (by simp)) | (rw [hret]; exact hperm) | exact hprov_ret | exact hlay_r | exact hwf_r | exact hno_r | skip)
  iframe Htok_r Hpr HdstU Hcont Hrest Hpost

private theorem live_wp_assign_tuple1_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (innerTy wrapTy : Ty) (headLay : TupleHeadLayout)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (v : MrValue) (D : IProp GF) (hwrap : wrapTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local src)] wrapTy)))
    (hfdst : fr.func.locals.get dst = some wrapTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some innerTy) (hsrc : fr.locals.get src = some src_ptr) (hwf_dst : wrapTy.Wf T env.prog) (hwf_src : innerTy.Wf T env.prog) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) wrapTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) wrapTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hwrap; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local src)] (.Tuple [(Size.ZERO, innerTy)] headLay none)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Tuple [(Size.ZERO, innerTy)] headLay none) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨Hdst, Hsrc⟩, HD⟩, Hk⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src innerTy src_ptr dq_src v D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd $$ [Hsrc HD]
  · iframe Hsrc HD
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []; · itrivial
  iapply IrisITree.wpi_wand $$ Hnil; iintro %res3 %hres3; rcases res3 with ⟨vs, th3⟩; rcases Prod.mk.inj hres3.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only; icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy $$ Hsrc' with ⟨Hsrc', #Hv⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iunfold val_valid; dsimp only; isplitr; { ipureintro; rfl }; iunfold tuple_fields_valid; isplitr; { iexact Hv }; iunfold tuple_fields_valid; iempintro }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'

/-! ### 1B. Mask-Opening Inbounds & Dereference View-Shift Helpers -/

/-- `checkPtrDerefLang` backed by any mask-opening `ptr_inbounds_alive` view-shift
    (e.g. direct `live_place_pts ∗ live_place_inbounds`, or `arcInv`-protected `arcHandle`). -/
theorem iwp_checkPtrDerefLang_inbounds_vs {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms E : CoPset}
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (P Q : IProp GF)
    (hsp : ptr_ty.safePointee = some pointee) (hsz : env.computeSize pointee.layout ptr.metadata = .ret size)
    (hvs : P ⊢ |={Ms, E}=> ∃ dq : DFrac, ptr_inbounds_alive T ptr.thin_pointer size.bytes dq ∗ (ptr_inbounds_alive T ptr.thin_pointer size.bytes dq ={E, Ms}=∗ Q)) :
    P ⊢ WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @> langH T SpawnOblig TermPost; Ms {{ fun () => Q }} := by
  have hrun : (env.checkPtrDerefLang ptr ptr_ty).run =
      (triggerMem (.isDereferenceable ptr.thin_pointer size) >>= fun b =>
        ensureElseUb b "Value::Ptr: non-dereferenceable safe pointer").run := by
    conv => lhs; arg 1; unfold GlobalEnv.checkPtrDerefLang; rw [hsp]; dsimp only
    have hsz_l : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure size := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz]; rfl
    rw [hsz_l, pure_bind]
  rw [hrun]
  iintro HP; ihave Hopen := hvs $$ HP; imod Hopen with ⟨%dq, Halive, Hclose⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms (triggerMem (.isDereferenceable ptr.thin_pointer size)))
  rw [embedLangStep_triggerMem]
  have hens : (ExceptT.run (ensureElseUb true "Value::Ptr: non-dereferenceable safe pointer") : ITree _ _) =
      (Pure.pure () : LangStepM (BasicMem T) Unit).run := rfl
  by_cases hz : size.isZero = true
  · iapply (wpi_mem_isDereferenceable_zero (T := T) (H := langH T SpawnOblig NoErrPost) E Ms ptr.thin_pointer size hz
      (fun b => WPi embedLangStep tid (ExceptT.run (ensureElseUb b "Value::Ptr: non-dereferenceable safe pointer")) @> langH T SpawnOblig TermPost; Ms {{ fun () => Q }}))
    ihave Hcq := Hclose $$ Halive; imod Hcq with HQ; imodintro; rw [hens, embedLangStep_pure]; iapply wpi_pure; iexact HQ
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    have hne0 : size.bytes ≠ 0 := by simp [Size.isZero, Size.bytes] at hz ⊢; omega
    have hpos : size.bytes > 0 := by simp [Size.isZero, Size.bytes] at hz ⊢; omega
    have hpi_unpack : ptr_inbounds_alive T ptr.thin_pointer size.bytes dq ⊢@{IProp GF}
        ∃ id kind ba asz aal, ⌜ptr.thin_pointer.provenance = some (id, ()) ∧ 0 ≤ ptr.thin_pointer.addr - ba ∧ ptr.thin_pointer.addr - ba + ↑size.bytes.natAbs ≤ asz.bytes⌝ ∗
          alloc_info id kind ba asz aal ∗ alloc_alive id kind asz dq := by
      unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]; iintro H; iexact H
    icases hpi_unpack $$ Halive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo, Hal⟩
    iapply (wpi_mem_isDereferenceable_alive (T := T) (H := langH T SpawnOblig NoErrPost) E Ms ptr.thin_pointer size id kind ba asz aal dq hnz hprov hge (by simpa [Size.bytes] using hle)
      (fun b => WPi embedLangStep tid (ExceptT.run (ensureElseUb b "Value::Ptr: non-dereferenceable safe pointer")) @> langH T SpawnOblig TermPost; Ms {{ fun () => Q }})) $$ Hinfo Hal
    iintro Hal'
    have hpi_mk : alloc_info (T := T) id kind ba asz aal ∗ alloc_alive (T := T) id kind asz dq ⊢@{IProp GF}
        ptr_inbounds_alive T ptr.thin_pointer size.bytes dq := by
      iintro ⟨#Hi, Hal_⟩; unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]
      iexists id, kind, ba, asz, aal; isplitr; { ipureintro; exact ⟨hprov, hge, hle⟩ }; isplitr; { iexact Hi }; iexact Hal_
    ihave Hpi := hpi_mk $$ [Hal']; · iframe Hinfo Hal'
    ihave Hcq := Hclose $$ Hpi
    imod Hcq with HQ; imodintro; rw [hens, embedLangStep_pure]; iapply wpi_pure; iexact HQ

/-- `checkValueDerefLang` for `.Ptr ptr` backed by any mask-opening `ptr_inbounds_alive` view-shift. -/
theorem iwp_checkValueDerefLang_ptr_inbounds_vs {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms E : CoPset}
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (P Q : IProp GF)
    (hsp : ptr_ty.safePointee = some pointee) (hsz : env.computeSize pointee.layout ptr.metadata = .ret size)
    (hvs : P ⊢ |={Ms, E}=> ∃ dq : DFrac, ptr_inbounds_alive T ptr.thin_pointer size.bytes dq ∗ (ptr_inbounds_alive T ptr.thin_pointer size.bytes dq ={E, Ms}=∗ Q)) :
    P ⊢ WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr ptr) (.Ptr ptr_ty)).run) @> langH T SpawnOblig TermPost; Ms {{ fun () => Q }} := by
  refine iwp_checkValueDerefLang_ptr SpawnOblig TermPost tid env ptr ptr_ty P (fun () => Q) ?_
  exact iwp_checkPtrDerefLang_inbounds_vs SpawnOblig TermPost tid (Ms := Ms) (E := E) env ptr ptr_ty pointee size P Q hsp hsz hvs

/-- `PlaceExpr.Deref` (safe pointer) WP rule backed by any mask-opening `ptr_inbounds_alive` view-shift. -/
theorem iwp_evalPlace_deref_safe_inbounds_vs {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : (MrPlace × Ty) × Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @> langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, opTy), th1) => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign E R,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
          env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧ pAlign.isAligned ptr.thin_pointer.addr = true ∧
          env.computeSize pointee.layout ptr.metadata = .ret pSize ∧ ty.layout T = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign ∧
          (R ⊢ |={Ms, E}=> ∃ dq : DFrac, ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ∗ (ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ={E, Ms}=∗ Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1)))⌝ ∗ R) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Deref operand ty)).run) @> langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP; unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalValueLang env operand))
  ihave H1 := hval $$ HP; iapply wpi_wand $$ H1
  iintro %res ⟨%ptr, %ptr_type, %pointee, %pAlign, %pSize, %tyLay, %tyAlign, %E, %R, ⟨%hv, %ho, %hsafe, %hpal, %hpal_ok, %hpsz, %hlay, %hal, %hvs⟩, HR⟩
  rcases res with ⟨⟨val, opTy⟩, th1⟩; subst hv ho
  have h1 : (liftM (env.computeAlign pointee.layout ptr.metadata) : LangStepM (BasicMem T) Align) = pure pAlign := by change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hpal]; rfl
  have h2 : (liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr) "evalPlace Deref: unaligned safe pointer") : LangStepM (BasicMem T) Unit) = pure () := by simp [hpal_ok, assertM]
  have h3 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure pSize := by change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hpsz]; rfl
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have hl2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM (BasicMem T) Align) = pure tyAlign := by change Specr.ITree.liftPanic (Functor.map Except.ok (env.computeAlign tyLay ptr.metadata)) = _; rw [hal]; rfl
  dsimp only; rw [hsafe]; dsimp only; rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  have htail : ∀ (k : Unit → LangStepM (BasicMem T) ((Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T))),
      (k = fun _ => do
        let tyLay' ← liftM (ty.layout (Memory.T (BasicMem T)))
        let tyAlign' ← liftM (env.computeAlign tyLay' ptr.metadata)
        pure (({ ptr := ptr, aligned := tyAlign'.isAligned ptr.thin_pointer.addr }, ty), th1)) →
      (triggerMem (.dereferenceable ptr.thin_pointer pSize) >>= k : LangStepM (BasicMem T) _).run =
      (triggerMem (.dereferenceable ptr.thin_pointer pSize) >>= fun () =>
        pure (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1) : LangStepM (BasicMem T) _).run := by
    intro k hk; subst hk; congr 2; funext _; rw [hl1, pure_bind, hl2, pure_bind]
  rw [htail _ rfl]
  ihave Hopen := hvs $$ HR; imod Hopen with ⟨%dq, Halive, Hclose⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms (triggerMem (.dereferenceable ptr.thin_pointer pSize))); rw [embedLangStep_triggerMem]
  by_cases hzp : pSize.isZero = true
  · iapply (wpi_mem_dereferenceable_zero (T := T) (H := langH T SpawnOblig NoErrPost) E Ms ptr.thin_pointer pSize hzp)
    ihave Hcφ := Hclose $$ Halive; imod Hcφ with Hφ; imodintro; rw [embedLangStep_pure]; iapply wpi_pure; iexact Hφ
  · have hnz : pSize.isZero = false := Bool.eq_false_iff.mpr hzp
    have hne0 : pSize.bytes ≠ 0 := by simp [Size.isZero, Size.bytes] at hzp ⊢; omega
    have hpos : pSize.bytes > 0 := by simp [Size.isZero, Size.bytes] at hzp ⊢; omega
    have hpi_unpack : ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ⊢@{IProp GF}
        ∃ id kind ba asz aal, ⌜ptr.thin_pointer.provenance = some (id, ()) ∧ 0 ≤ ptr.thin_pointer.addr - ba ∧ ptr.thin_pointer.addr - ba + ↑pSize.bytes.natAbs ≤ asz.bytes⌝ ∗
          alloc_info id kind ba asz aal ∗ alloc_alive id kind asz dq := by
      unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]; iintro H; iexact H
    icases hpi_unpack $$ Halive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo, Hal⟩
    iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T SpawnOblig NoErrPost) E Ms ptr.thin_pointer pSize id kind ba asz aal dq hnz hprov hge (by simpa [Size.bytes] using hle)) $$ Hinfo Hal
    iintro Hal'
    have hpi_mk : alloc_info (T := T) id kind ba asz aal ∗ alloc_alive (T := T) id kind asz dq ⊢@{IProp GF}
        ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq := by
      iintro ⟨#Hi, Hal_⟩; unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]
      iexists id, kind, ba, asz, aal; isplitr; { ipureintro; exact ⟨hprov, hge, hle⟩ }; isplitr; { iexact Hi }; iexact Hal_
    ihave Hpi := hpi_mk $$ [Hal']; · iframe Hinfo Hal'
    ihave Hcφ := Hclose $$ Hpi
    imod Hcφ with Hφ; imodintro; rw [embedLangStep_pure]; iapply wpi_pure; iexact Hφ

/-- Weaken `ptr_valid` from any pointer type `pt` to raw `.Raw pt.metaKind`. -/
theorem ptr_valid_weaken_raw {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (pt : PtrType) :
    ptr_valid T env ptr pt ⊢@{IProp GF} ptr_valid T env ptr (.Raw pt.metaKind) := by
  unfold ptr_valid; simp only [PtrType.metaKind, PtrType.safePointee]
  cases pt <;> dsimp only [PtrType.safePointee]
  · iintro ⟨H1, H2, _⟩; isplitl [H1]; { iexact H1 }; isplitl [H2]; { iexact H2 }; itrivial
  · iintro ⟨H1, H2, _⟩; isplitl [H1]; { iexact H1 }; isplitl [H2]; { iexact H2 }; itrivial
  · iintro H; iexact H
  · iintro ⟨H1, H2, _⟩; isplitl [H1]; { iexact H1 }; isplitl [H2]; { iexact H2 }; itrivial
  · iintro ⟨H1, H2, _⟩; isplitl [H1]; { iexact H1 }; isplitl [H2]; { iexact H2 }; itrivial

/-- Retag `ptr_valid` between two sized reference types sharing `(sz, al)` and `inhabited = true`. -/
theorem ptr_valid_ref_sized_same {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (m1 m2 : Mutability)
    (sz : Size) (al : Align) (uc1 uc2 : UnsafeCellStrategy) (frz1 unp1 frz2 unp2 : Bool) :
    ptr_valid T env ptr (.Ref m1 ⟨.Sized sz al, true, uc1, frz1, unp1⟩) ⊢@{IProp GF}
      ptr_valid T env ptr (.Ref m2 ⟨.Sized sz al, true, uc2, frz2, unp2⟩) := by
  unfold ptr_valid
  simp only [PtrType.metaKind, LayoutStrategy.metaKind, PtrType.safePointee, GlobalEnv.computeSize, GlobalEnv.computeAlign]
  iintro ⟨H1, H2, %sz', %al', %h⟩
  isplitl [H1]; { iexact H1 }; isplitl [H2]; { iexact H2 }
  iexists sz', al'; apply BI.pure_intro; exact h

/-- Direct `live_place_pts ∗ live_place_inbounds` instantiation of the mask-opening inbounds view-shift (`E = ⊤`). -/
theorem live_place_inbounds_vs_direct {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts T env p dq v ty ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      |={⊤, ⊤}=> ∃ dq_al : DFrac, ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_al ={⊤, ⊤}=∗
          live_place_pts T env p dq v ty ∗ live_place_inbounds T p sz) := by
  iintro ⟨Hpts, #Hinb⟩
  icases live_place_pts_to_ptr_inbounds_acc env p dq v ty sz al hlay $$ [Hpts] with ⟨%dq_al, Hpl, Hpi, Hclose⟩
  · iframe Hpts Hinb
  imodintro; iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro
  isplitr [Hinb]; { iapply Hclose $$ Hpl Hpi' }; iexact Hinb

/-- `CellAndArc` instantiation of the mask-opening inbounds view-shift for `arcHandle` (`E = ⊤ \ ↑N`),
    allowing `AtomicUsize::as_ptr` → `UnsafeCell::get` to dereference `&AtomicUsize` inside `arcInv`. -/
theorem arcHandle_count_inbounds_vs {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (sz : Size) (al : Align) (hlay : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al))
    (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw) :
    arcHandle N env ptr L id cap γ q v P ⊢@{IProp GF}
      |={⊤, ⊤ \ ↑N}=> ∃ dq_al : DFrac, ptr_inbounds_alive T (L.countPtr ptr) sz.bytes dq_al ∗
        (ptr_inbounds_alive T (L.countPtr ptr) sz.bytes dq_al ={⊤ \ ↑N, ⊤}=∗
          arcHandle N env ptr L id cap γ q v P) := by
  unfold arcHandle arcInv
  iintro ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩
  icases Hinv_full with ⟨%hmeta_inv, #HmaxCap, #Hinv⟩
  imod inv_acc (@CoPset.subseteq_top (↑N)) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold arcInvBody
  icases BI.later_or.mp $$ Hbody with (Hlive | Hzero)
  · imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive with ⟨%n, Hlive1⟩
    imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive2 with ⟨%q_vault?, Hlive3⟩
    imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive3 with ⟨%v_inv, Hlive4⟩
    icases BI.later_sep.mp $$ Hlive4 with ⟨Hcore_later, HP⟩
    imod Hcore_later with Hcore
    iunfold arcInvLiveCore at Hcore
    icases Hcore with ⟨%hcore_pure, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
    icases stackSlotTok_to_live_place_inbounds (GF := GF) id .Heap ptr.addr L.innerSize L.innerAlign $$ Hslot with ⟨Hslot, #Hinb_in⟩
    have hprov_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = L.innerPlace ptr := by
      cases ptr; cases hmeta_inv.1; rfl
    have h_off : live_place_inbounds T { ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } L.innerSize ⊢@{IProp GF}
        live_place_inbounds T (L.countPlace ptr) sz := by
      rw [hprov_eq]; exact live_place_inbounds_offset (T := T) (GF := GF) (L.innerPlace ptr) L.innerSize L.countOff sz hfit
    ihave Hinb_cnt_pre := h_off $$ Hinb_in
    icases Hinb_cnt_pre with #Hinb_cnt
    have hthin : (L.countPlace ptr).ptr.thin_pointer = L.countPtr ptr := by
      rw [L.countPlace_eq ptr]; cases L.countPtr ptr; rfl
    have hacc := live_place_pts_to_ptr_inbounds_acc (GF := GF) env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) sz al hlay
    rw [hthin] at hacc
    icases hacc $$ [Hcnt] with ⟨%dq_al, Hpl, Hpi, Hclose_cnt⟩
    · iframe Hcnt Hinb_cnt
    imodintro; iexists dq_al
    isplitl [Hpi]; { iexact Hpi }
    iintro Hpi'
    ihave Hcnt_back := Hclose_cnt $$ Hpl Hpi'
    imod Hclose $$ [Hauth HcredN Hcnt_back Hslot Hmeta Hpad Hvault HP] with _
    · have hbody_back : iprop(arcInvLiveCore env ptr L id γ n q_live q_vault? v_inv ∗ P v_inv) ⊢@{IProp GF}
          ((∃ n q_live q_vault? v, arcInvLiveCore env ptr L id γ n q_live q_vault? v ∗ P v) ∨ arcAuthZero γ) := by
        iintro H; ileft; iexists n, q_live, q_vault?, v_inv; iexact H
      iapply (BI.later_mono hbody_back); iapply BI.later_sep.mpr; isplitr [HP]
      · iapply BI.later_intro; unfold arcInvLiveCore; isplitr; { ipureintro; exact hcore_pure }; iframe Hauth HcredN HvalInv Hcnt_back Hslot Hmeta Hpad Hvault
      · iexact HP
    imodintro
    isplitr [Hfrag Hdata]; { isplitr; { ipureintro; exact hmeta_inv }; iframe HmaxCap Hinv }; iframe Hfrag Hval Hdata
  · imod Hzero with Hzero; iexfalso; iapply arcAuthZero_frag_false $$ Hzero Hfrag

/-- Step `dst = AddrOf (.Deref (.Load r) pt_ty) (.Raw .None)` backed by any mask-opening `ptr_inbounds_alive` resource `D`. -/
theorem live_wp_assign_addrOf_deref_raw_vs_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (in_ptr_ty out_ptr_ty : PtrType) (in_pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (E : CoPset) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) out_ptr_ty)))
    (hfdst : fr.func.locals.get dst = some (.Ptr out_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr in_ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (Ty.Ptr out_ptr_ty).Wf T env.prog) (hwf_in : (Ty.Ptr in_ptr_ty).Wf T env.prog)
    (hsafe_in : in_ptr_ty.safePointee = some in_pointee) (hsafe_out : out_ptr_ty.safePointee = none) (hnot_fn : out_ptr_ty ≠ .FnPtr) (hnot_vt : ∀ tn, out_ptr_ty ≠ .VTablePtr tn) (hmk_out : out_ptr_ty.metaKind = in_ptr_ty.metaKind) (hmeta : p_ptr.metadata = none)
    (hal_in : env.computeAlign in_pointee.layout p_ptr.metadata = .ret al) (hsz_in : env.computeSize in_pointee.layout p_ptr.metadata = .ret sz)
    (hlay : pt_ty.layout? T = some (.Sized sz al))
    (hvs : D ⊢ |={⊤, E}=> ∃ dq : DFrac, ptr_inbounds_alive T p_ptr.thin_pointer sz.bytes dq ∗ (ptr_inbounds_alive T p_ptr.thin_pointer sz.bytes dq ={E, ⊤}=∗ D)) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr out_ptr_ty) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr out_ptr_ty) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) out_ptr_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, HD, Hk⟩
  icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) in_ptr_ty $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv_in⟩
  cases heq_p
  icases (show ptr_valid T env p_ptr in_ptr_ty ⊢@{IProp GF} ∃ sz_pv al_pv, ⌜env.computeSize in_pointee.layout p_ptr.metadata = .ret sz_pv ∧ env.computeAlign in_pointee.layout p_ptr.metadata = .ret al_pv ∧ al_pv.isAligned p_ptr.thin_pointer.addr = true⌝ from by
    unfold ptr_valid; rw [hsafe_in]; iintro ⟨_, _, %sz_pv, %al_pv, %hp⟩; iexists sz_pv, al_pv; apply BI.pure_intro; exact ⟨hp.1, hp.2.1, hp.2.2.2.2.1⟩) $$ Hpv_in with ⟨%sz_pv, %al_pv, %⟨_, hal_pv, halign_pv⟩⟩
  have haligned : al.isAligned p_ptr.thin_pointer.addr = true := (ITree.ret.inj (hal_pv.symm.trans hal_in)) ▸ halign_pv
  have hpv_weaken : ptr_valid T env p_ptr in_ptr_ty ⊢@{IProp GF} ptr_valid T env p_ptr out_ptr_ty := by
    iintro Hpv
    have h1 := ptr_valid_weaken_raw (GF := GF) env p_ptr in_ptr_ty; rw [← hmk_out] at h1
    have h2 : ptr_valid T env p_ptr (.Raw out_ptr_ty.metaKind) ⊢@{IProp GF} ptr_valid T env p_ptr out_ptr_ty := by
      unfold ptr_valid; rw [hsafe_out]
      cases out_ptr_ty with
      | FnPtr => exact absurd rfl hnot_fn
      | VTablePtr tn => exact absurd rfl (hnot_vt tn)
      | Ref _ _ | Box _ => simp [PtrType.safePointee] at hsafe_out
      | Raw _ => dsimp only [PtrType.metaKind]; iintro ⟨H1, H2, _⟩; isplitl [H1]; { iexact H1 }; isplitl [H2]; { iexact H2 }; itrivial
    iapply h2; iapply h1; iexact Hpv
  icases hpv_weaken $$ Hpv_in with #Hpv_out
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr out_ptr_ty) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hd_val : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_ptr) (.Ptr in_ptr_ty))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env p_ptr in_ptr_ty in_pointee sz D D hsafe_in hsz_in hvs
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr r (.Ptr in_ptr_ty) r_ptr dq_r (.Ptr p_ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in hd_val $$ [Hr HD]
  · iframe Hr HD
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, #_⟩, #_⟩, #Hpv_out⟩, _⟩, Hld_r⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', HD'⟩; subst hres_r; dsimp only
  have hty_lay : pt_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  have hca_pt : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by rw [hmeta]; rfl
  iexists p_ptr, in_ptr_ty, in_pointee, al, sz, (.Sized sz al), al, E, iprop(□ ptr_valid T env p_ptr out_ptr_ty ∗ D ∗ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr out_ptr_ty) ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr out_ptr_ty) -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty)))
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, hsafe_in, hal_in, haligned, hsz_in, hty_lay, hca_pt, ?_⟩
    iintro ⟨#Hpv_out0, HD0, Hdst0, Hk0, Hr0⟩
    ihave Hopen := hvs $$ HD0; imod Hopen with ⟨%dq_al, Hpi, Hclose_vs⟩; imodintro; iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
    ihave Hhd := Hclose_vs $$ Hpi'; imod Hhd with HD1; imodintro
    iexists callers, fr, iprop(D ∗ live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr out_ptr_ty) ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr out_ptr_ty) -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty))
    isplitr
    · apply BI.pure_intro; refine ⟨rfl, ?_⟩
      iintro Hrest; unfold GlobalEnv.checkPtrDerefLang; rw [hsafe_out]; rw [embedLangStep_pure]; iapply IrisITree.wpi_pure; iexact Hrest
    isplitr; · iexact Hpv_out0
    isplitl [HD1 Hdst0 Hk0 Hr0]; · iframe HD1 Hdst0 Hk0 Hr0
    iintro ⟨#Hpv', ⟨HD2, Hdst2, Hk2, Hr2⟩⟩
    isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_out⟩
    isplitl [Hdst2]; · iexact Hdst2
    isplitr; · iapply live_val_valid_ptr $$ Hpv'
    iintro Hdst3; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
    iapply Hk2 $$ Hdst3 Hr2 HD2
  isplitr; { iexact Hpv_out }; iframe HD' Hdst Hk Hr'

/-- Step `dst = AddrOf (.Field (.Deref (.Load r) tup_ty) 0) (.Ref .Immutable out_pointee)` (field at offset `0`)
    backed by any mask-opening `ptr_inbounds_alive` resource `D` (used by `AtomicUsize::as_ptr`). -/
theorem live_wp_assign_addrOf_field0_deref_ref_vs_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (in_pointee out_pointee : PointeeInfo) (tup_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (field0_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (E : CoPset) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local r)) (.Tuple tup_fields headLay none)) 0) (.Ref .Immutable out_pointee))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable out_pointee))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr (.Ref .Immutable in_pointee))) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (Ty.Ptr (.Ref .Immutable out_pointee)).Wf T env.prog) (hwf_in : (Ty.Ptr (.Ref .Immutable in_pointee)).Wf T env.prog)
    (hmeta : p_ptr.metadata = none) (hin_lay : in_pointee.layout = .Sized sz al) (hout_lay : out_pointee.layout = .Sized sz al) (hout_inh : out_pointee.inhabited = true)
    (htup_lay : (Ty.Tuple tup_fields headLay none).layout? T = some (.Sized sz al)) (hfields_ne : tup_fields ≠ [])
    (hf0 : tup_fields.indexAtM 0 = .ret (Size.ZERO, field0_ty)) (hf0_lay : field0_ty.layout? T = some (.Sized sz al))
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hvs : D ⊢ |={⊤, E}=> ∃ dq : DFrac, ptr_inbounds_alive T p_ptr.thin_pointer sz.bytes dq ∗ (ptr_inbounds_alive T p_ptr.thin_pointer sz.bytes dq ={E, ⊤}=∗ D)) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable out_pointee)) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr (.Ref .Immutable in_pointee)) ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr (.Ref .Immutable out_pointee)) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr (.Ref .Immutable in_pointee)) -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let tupTy := Ty.Tuple tup_fields headLay none
  let in_ptr_ty := PtrType.Ref .Immutable in_pointee
  let out_ptr_ty := PtrType.Ref .Immutable out_pointee
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local r)) tupTy) 0) out_ptr_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, HD, Hk⟩
  icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) in_ptr_ty $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv_in⟩
  cases heq_p
  have hal_in : env.computeAlign in_pointee.layout p_ptr.metadata = .ret al := by rw [hin_lay, hmeta]; rfl
  have hsz_in : env.computeSize in_pointee.layout p_ptr.metadata = .ret sz := by rw [hin_lay, hmeta]; rfl
  have hsz_out : env.computeSize out_pointee.layout p_ptr.metadata = .ret sz := by rw [hout_lay, hmeta]; rfl
  have h_pv_info : ptr_valid T env p_ptr in_ptr_ty ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ al.isAligned p_ptr.thin_pointer.addr = true ∧ in_pointee.inhabited = true⌝ := by
    unfold ptr_valid; dsimp only [in_ptr_ty, PtrType.safePointee]
    iintro ⟨%h1, _, %sz', %al', %⟨hsz', hal', _, _, hok, hinh⟩⟩
    rw [hsz_in] at hsz'; rw [hal_in] at hal'; cases hsz'; cases hal'; ipureintro; exact ⟨h1, hok, hinh⟩
  icases h_pv_info $$ Hpv_in with %⟨hinb_addr, halign, hinh1⟩
  have hmk_out : out_ptr_ty.metaKind = .None := by simp [out_ptr_ty, PtrType.metaKind, LayoutStrategy.metaKind, hout_lay]
  have hmk_in : in_ptr_ty.metaKind = .None := by simp [in_ptr_ty, PtrType.metaKind, LayoutStrategy.metaKind, hin_lay]
  have hpv_out_lem : ptr_valid T env p_ptr in_ptr_ty ⊢@{IProp GF} ptr_valid T env p_ptr out_ptr_ty := by
    unfold out_ptr_ty in_ptr_ty; rcases in_pointee with ⟨lay1, inh1, uc1, frz1, unp1⟩; rcases out_pointee with ⟨lay2, inh2, uc2, frz2, unp2⟩
    dsimp only at hin_lay hout_lay hout_inh hinh1; subst hin_lay hout_lay hout_inh hinh1
    exact ptr_valid_ref_sized_same env p_ptr .Immutable .Immutable sz al uc1 uc2 frz1 unp1 frz2 unp2
  icases hpv_out_lem $$ Hpv_in with #Hpv_out
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr out_ptr_ty) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hd_val : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_ptr) (.Ptr in_ptr_ty))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env p_ptr in_ptr_ty in_pointee sz D D rfl hsz_in hvs
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr r (.Ptr in_ptr_ty) r_ptr dq_r (.Ptr p_ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in hd_val $$ [Hr HD]
  · iframe Hr HD
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, #_⟩, #_⟩, #Hpv_out⟩, _⟩, Hld_r⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', HD'⟩; subst hres_r; dsimp only
  have hty_lay : tupTy.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T tupTy (.Sized sz al) htup_lay
  have hca_t : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by rw [hmeta]; rfl
  have hcs_t : env.computeSize (.Sized sz al) p_ptr.metadata = .ret sz := by rw [hmeta]; rfl
  have hf_lay : field0_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T field0_ty (.Sized sz al) hf0_lay
  have hlen_pos : 0 < SpecList.len tup_fields := by
    cases tup_fields with | nil => exact absurd rfl hfields_ne | cons _ _ => simp [SpecList.len]
  have hzero_le : Size.ZERO ≤ sz := Nat.zero_le _
  have hinb_p0 : SpecInt.inBounds (p_ptr.thin_pointer.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
    simpa [Size.ZERO, Size.bytes] using hinb_addr
  have hptr_eq : ({ aligned := true, ptr := p_ptr.thin_pointer.widen none } : MrPlace) = { ptr := p_ptr, aligned := true } := by
    cases p_ptr; simp only [ThinPointer.widen] at *; cases hmeta; rfl
  have hzero_alive : ⊢@{IProp GF} ptr_inbounds_alive T p_ptr.thin_pointer Size.ZERO.bytes .discard := by
    unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; iempintro
  iexists p_ptr, in_ptr_ty, in_pointee, al, sz, (.Sized sz al), al, E, iprop(□ ptr_valid T env p_ptr out_ptr_ty ∗ D ∗ live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr out_ptr_ty) ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr out_ptr_ty) -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty))
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, rfl, hal_in, halign, hsz_in, hty_lay, hca_t, ?_⟩
    iintro ⟨#Hpv_out0, HD0, Hdst0, Hk0, Hr0⟩
    ihave Hopen := hvs $$ HD0; imod Hopen with ⟨%dq_al, Hpi, Hclose_vs⟩; imodintro; iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
    ihave Hhd := Hclose_vs $$ Hpi'; imod Hhd with HD1; imodintro
    iexists tup_fields, headLay, none, Size.ZERO, field0_ty, (.Sized sz al), sz, (.Sized sz al), .discard
    isplitr; · apply BI.pure_intro; refine ⟨rfl, Int.le_refl 0, hlen_pos, hf0, hty_lay, hcs_t, hzero_le, hf_lay, hinb_z, hinb_p0⟩
    isplitr; { iapply hzero_alive }
    iintro _; dsimp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpo_eq : ({ addr := p_ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p_ptr.thin_pointer.provenance : ThinPointer (BasicProvenance Unit) }.widen none) = p_ptr := by
      cases p_ptr; simp [Size.ZERO, Size.bytes, ThinPointer.widen] at *; exact hmeta.symm
    simp only [hpo_eq]
    iexists callers, fr, D
    isplitr
    · apply BI.pure_intro; refine ⟨rfl, ?_⟩
      exact iwp_checkPtrDerefLang_inbounds_vs (threadWP env TermPost) NoErrPost tid env p_ptr out_ptr_ty out_pointee sz D D rfl hsz_out hvs
    isplitr; · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; iexact Hpv_out0
    isplitl [HD1]; · iexact HD1
    iintro ⟨#Hpv', HD2⟩
    isplitr; · apply BI.pure_intro; exact ⟨trivial, hwide, hwf_out⟩
    isplitl [Hdst0]; · iexact Hdst0
    isplitr; · iapply live_val_valid_ptr $$ Hpv'
    iintro Hdst2; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, trivial⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    iapply Hk0 $$ Hdst2 Hr0 HD2
  isplitr; { iexact Hpv_out }; iframe HD' Hdst Hk Hr'

/-- Step `dst = AddrOf (.Deref (.Load r) (.Slice elemTy)) (.Raw .ElementCount)` backed by `live_typed_slice_pts ∗ live_place_inbounds`. -/
theorem live_wp_assign_addrOf_deref_slice_raw_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (in_ptr_ty : PtrType) (in_pointee : PointeeInfo) (elemTy : Ty) (elemSz : Size) (elemAl : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_s : DFrac) (vals : List MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) (.Slice elemTy)) (.Raw .ElementCount))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .ElementCount))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr in_ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog) (hwf_in : (Ty.Ptr in_ptr_ty).Wf T env.prog)
    (hsafe_in : in_ptr_ty.safePointee = some in_pointee) (hlay_pt : in_pointee.layout = .Slice elemSz elemAl)
    (helay : elemTy.layout? T = some (.Sized elemSz elemAl)) (hslice_lay : (Ty.Slice elemTy).layout T = .ret (.Slice elemSz elemAl))
    (hmeta : p_ptr.metadata = some (.ElementCount (Int.ofNat vals.length))) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) ∗
      live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr (.Raw .ElementCount)) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗
        live_typed_slice_pts T env p dq_s vals elemTy -∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) (.Slice elemTy)) (.Raw .ElementCount)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hsl, #Hinb, Hk⟩
  icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) in_ptr_ty $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv_in⟩
  cases heq_p
  have hal_in : env.computeAlign in_pointee.layout p_ptr.metadata = .ret elemAl := by rw [hlay_pt, hmeta]; rfl
  have hsz_in : env.computeSize in_pointee.layout p_ptr.metadata = .ret ⟨vals.length * elemSz.raw⟩ := by
    have hmul : elemSz.mulM (Int.ofNat vals.length) = .ret ⟨vals.length * elemSz.raw⟩ := by
      unfold Size.mulM Size.fromBytes
      have hnn : ¬ (elemSz.bytes * Int.ofNat vals.length < 0) :=
        Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
      change ITree.ret ({ raw := (elemSz.bytes * Int.ofNat vals.length).toNat } : Size) = _
      congr 1; simp only [Size.bytes, Int.ofNat_eq_natCast]; rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
    rw [hlay_pt, hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; dsimp only; rw [hmul]; rfl
  have h_align_lem : ptr_valid T env p_ptr in_ptr_ty ⊢@{IProp GF} ⌜elemAl.isAligned p_ptr.thin_pointer.addr = true⌝ := by
    unfold ptr_valid; rw [hsafe_in]
    iintro ⟨_, _, %sz', %al', %⟨_, hal', _, _, hok, _⟩⟩
    rw [hal_in] at hal'; cases hal'; ipureintro; exact hok
  icases h_align_lem $$ Hpv_in with %halign
  have hpv_out_lem : ptr_valid T env p_ptr in_ptr_ty ⊢@{IProp GF} ptr_valid T env p_ptr (.Raw .ElementCount) := by
    have hmk : in_ptr_ty.metaKind = .ElementCount := by
      cases in_ptr_ty with | Ref _ pt | Box pt => simp [PtrType.safePointee] at hsafe_in; subst hsafe_in; simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_pt] | Raw _ | FnPtr | VTablePtr _ => simp [PtrType.safePointee] at hsafe_in
    have h1 := ptr_valid_weaken_raw (GF := GF) env p_ptr in_ptr_ty; rw [hmk] at h1; exact h1
  icases hpv_out_lem $$ Hpv_in with #Hpv_out
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw .ElementCount)) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hd_val : iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩) ⊢
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_ptr) (.Ptr in_ptr_ty))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩) }} := by
    iintro ⟨Hsl0, #Hinb0⟩; apply (iwp_checkValueDerefLang_ptr (threadWP env TermPost) NoErrPost tid env p_ptr in_ptr_ty)
    · iintro ⟨Hsl0, #Hinb0⟩
      ihave Hchk := iwp_checkPtrDerefLang_slice_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env p dq_s vals elemTy elemSz elemAl in_ptr_ty in_pointee hsafe_in hsz_in helay $$ [Hsl0]
      · iframe Hsl0 Hinb0
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ Hsl1; iframe Hsl1 Hinb0
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr r (.Ptr in_ptr_ty) r_ptr dq_r (.Ptr p_ptr) iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in hd_val $$ [Hr Hsl]
  · iframe Hr Hsl Hinb
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨⟨Hdst, #_⟩, Hk⟩, #_⟩, #_⟩, #Hpv_out⟩, _⟩, Hld_r⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', Hsl', #Hinb'⟩; subst hres_r; dsimp only
  have hca_t : env.computeAlign (.Slice elemSz elemAl) p_ptr.metadata = .ret elemAl := by rw [hmeta]; rfl
  iexists p_ptr, in_ptr_ty, in_pointee, elemAl, ⟨vals.length * elemSz.raw⟩, (.Slice elemSz elemAl), elemAl, ⊤,
    iprop(□ ptr_valid T env p_ptr (.Raw .ElementCount) ∗ live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ ∗ live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr (.Raw .ElementCount)) -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗ live_typed_slice_pts T env p dq_s vals elemTy -∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty))
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, hsafe_in, hal_in, halign, hsz_in, hslice_lay, hca_t, ?_⟩
    iintro ⟨#Hpv_out0, Hsl0, #Hinb0, Hdst0, Hk0, Hr0⟩
    icases live_typed_slice_pts_to_ptr_inbounds_acc env p dq_s vals elemTy elemSz elemAl helay $$ [Hsl0] with ⟨%dq_al, Hsl_raw, Hpi, Hclose_sl⟩
    · iframe Hsl0 Hinb0
    imodintro; iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
    ihave Hsl1 := Hclose_sl $$ Hsl_raw Hpi'; imodintro
    iexists callers, fr, iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ ∗ live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr (.Raw .ElementCount)) -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗ live_typed_slice_pts T env p dq_s vals elemTy -∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty))
    isplitr
    · apply BI.pure_intro; refine ⟨rfl, ?_⟩
      iintro Hrest; unfold GlobalEnv.checkPtrDerefLang; dsimp only [PtrType.safePointee]; rw [embedLangStep_pure]; iapply IrisITree.wpi_pure; iexact Hrest
    isplitr; · iexact Hpv_out0
    isplitl [Hsl1 Hdst0 Hk0 Hr0]; · iframe Hsl1 Hinb0 Hdst0 Hk0 Hr0
    iintro ⟨#Hpv', ⟨Hsl2, #Hinb2, Hdst2, Hk2, Hr2⟩⟩
    isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_out⟩
    isplitl [Hdst2]; · iexact Hdst2
    isplitr; · iapply live_val_valid_ptr $$ Hpv'
    iintro Hdst3; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
    iapply Hk2 $$ Hdst3 Hr2 Hsl2 Hinb2
  isplitr; { iexact Hpv_out }; iframe Hsl' Hinb' Hdst Hk Hr'

/-- Step `Assign (.Local dst) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src)))` into uninitialized `dst`. -/
theorem live_wp_assign_intToInt_getDiscriminant_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (size : Size) (align : Align) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (d : Int) (data : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Int discr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Enum variants discr_ty disc size align)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Int discr_ty).Wf T env.prog) (hwf_src : (Ty.Enum variants discr_ty disc size align).Wf T env.prog)
    (hrep : discr_ty.canRepresent d = true) (hsz_s : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (haddr_u : SpecInt.inBounds src_ptr.addr .Unsigned (Target.ptrSize T) = true) (hend_u : SpecInt.inBounds (src_ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    let src_p : MrPlace := { ptr := src_ptr.widen none, aligned := true }
    let enumTy := Ty.Enum variants discr_ty disc size align
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int discr_ty) ∗
      live_place_pts T env src_p dq (.Variant d data) enumTy ∗ live_place_inbounds T src_p size ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int d) (.Int discr_ty) -∗
        live_place_pts T env src_p dq (.Variant d data) enumTy -∗ live_place_inbounds T src_p size -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro src_p enumTy; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, #Hinb, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int discr_ty) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hgd : (live_place_pts T env src_p dq (.Variant d data) enumTy ∗ live_place_inbounds T src_p size ⊢ WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src)))).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun ((val, th') : (Value (Memory.Provenance (BasicMem T)) × Ty) × Thread (BasicMem T)) => iprop(⌜val.1 = .Int d ∧ val.2 = .Int discr_ty ∧ th' = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗ live_place_pts T env src_p dq (.Variant d data) enumTy) }}) := by
    apply (iwp_evalValue_unOp_cast_intToInt (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValue_getDiscriminant_live (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hsrc, #Hinb⟩; ihave Hpl_s := wpi_evalPlace_local_pure env TermPost tid callers fr up src enumTy src_ptr hfsrc hsrc; iapply IrisITree.wpi_wand $$ Hpl_s; iintro %res_s %hres_s; subst hres_s; dsimp only
    iexists variants, discr_ty, disc, size, align, dq, d, data; isplitr; { apply BI.pure_intro; exact ⟨rfl, hwf_src, hsz_s, by simpa [src_p, ThinPointer.widen] using haddr_u, by simpa [src_p, ThinPointer.widen] using hend_u⟩ }
    isplitl [Hsrc]; { iexact Hsrc }; isplitr; { iexact Hinb }; iintro Hsrc'; iexists d; isplitr; { apply BI.pure_intro; rfl }
    rw [bringInBounds_eq_of_canRepresent discr_ty d hrep]; isplitr; { apply BI.pure_intro; simp }; iexact Hsrc'
  ihave Hld := hgd $$ [Hsrc]; { iframe Hsrc Hinb }; iapply IrisITree.wpi_wand $$ Hld; iintro %⟨⟨res_v, res_ty⟩, res_th⟩ ⟨%⟨hres_v, hres_ty, hres_th⟩, Hsrc'⟩; dsimp only at hres_v hres_ty hres_th ⊢; subst hres_v hres_ty hres_th
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr
  · unfold val_valid IntType.canRepresent; ipureintro; exact hrep
  · iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' Hinb

end CoreAtomicHelpers

/-! ## Section 2: `containers.llbc` Slice & Metadata Shims (`ptr::metadata`, `slice::len`) -/

section SliceAndMetadataShims

/-- `ptr::metadata` (`containers mono #26`, `bbs=1`): extracts `ElementCount` metadata from `*const [elem]`. -/
theorem live_fn_spec_ptr_metadata {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (in_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty)) (hftmp : func.locals.get tmp = some (.Ptr in_ptr_ty))
    (hmk : in_ptr_ty.metaKind = .ElementCount) (hsafe : in_ptr_ty.safePointee = none) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hcnt : (IntType.usizeTy T).canRepresent count = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.UnOp .GetMetadata (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩) :
    let pVal : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount count)));
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(pVal, .Ptr in_ptr_ty)]⌝)) (fun rv => iprop(⌜rv = .Int count⌝)) := by
  intro pVal
  have hwf_p := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfret).1
  have hno_p : (Ty.Ptr in_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hlay_p : (Ty.Ptr in_ptr_ty).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hmk]; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists hwf_u
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr in_ptr_ty) _ _ hwf_p hlay_p
  iapply (enter_1arg_ctx env TermPost func ret a0 b0 (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) ((Target.ptrSize T).mulNat 2) (Target.ptrSize T) (Target.ptrAlign T) ual pVal _ _ iprop(emp) iprop(emp) hargs hret hstart hfret hfa0 hlay_p hlay_u (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr in_ptr_ty) p0 pVal) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_p | exact hno_p | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 (.Ptr in_ptr_ty) pVal ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_p | exact hsz_p | exact hwf_p | exact hno_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
    have hd_gm : iprop(emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang pVal (.Ptr in_ptr_ty))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, emp }} := by
      iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env pVal (.Ptr in_ptr_ty) hno_p)
      unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; rw [hmk]; exact hcnt }; rw [hsafe]; cases in_ptr_ty <;> (simp [PtrType.safePointee, PtrType.metaKind] at hsafe hmk ⊢; try itrivial)
    iapply (live_wp_assign_getMetadata_local_uninit hwide env TermPost _ _ _ _ up _ ret tmp in_ptr_ty ret_ptr ptmp (thin_ptr.widen (some (.ElementCount count))) count (.own 1) iprop(emp)) <;>
      (first | exact hbb0 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_u | exact hwf_p | exact hmk | rfl | exact hcnt | exact hd_gm | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitr; { iempintro }; iintro Hpret Hptmp _; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp (.Ptr in_ptr_ty) pVal idtmp ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hlay_p | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) pVal (.Int count) id_ret id0 ((Target.ptrSize T).mulNat 2) (Target.ptrSize T) (Target.ptrAlign T) ual b0 _ locs2 hret hfret hfa0 hlay_p hlay_u hno_u hwf_u hprov_ret hprov0 hsorted2 hperm2 _ hbb0 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `slice::len` (`containers mono #16`, `bbs=4`): computes the element count of `&[elemTy]` by converting to `*const [elemTy]` and calling `ptr::metadata`. -/
theorem live_fn_spec_slice_len {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func metaFn : Function) (metaName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b3 : BbName) (bu : Option BbName) (b3_stmts : List Statement)
    (in_pointee : PointeeInfo) (elemTy : Ty) (elemSz : Size) (elemAl : Align) (thin_ptr : ThinPointer (BasicProvenance Unit)) (dq_s : DFrac) (vals : List MrValue)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable in_pointee))) (hftmp : func.locals.get tmp = some (.Ptr (.Raw .ElementCount)))
    (hlay_pt : in_pointee.layout = .Slice elemSz elemAl) (helay : elemTy.layout? T = some (.Sized elemSz elemAl)) (hslice_lay : (Ty.Slice elemTy).layout T = .ret (.Slice elemSz elemAl))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.AddrOf (.Deref (.Load (.Local a0)) (.Slice elemTy)) (.Raw .ElementCount))],
      .Call (.Constant (.FnPointer metaName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) bu, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩) (metaPtr : ThinPointer (BasicProvenance Unit))
    (hMPtr : env.fn_ptrs.get metaName = some metaPtr) (hMFrom : (env.fnFromPtr (.Ptr (metaPtr.widen none))).run = .ret (.ok metaFn)) (hMWf : Function.Wf T metaFn env.prog) (hMLoc : metaFn.localsValidSize T = true) (hMConv : func.calling_convention = metaFn.calling_convention)
    (hMRet : metaFn.locals.get metaFn.ret = some (.Int (IntType.usizeTy T))) (hMArgs : metaFn.args = [c0]) (hMA0 : metaFn.locals.get c0 = some (.Ptr (.Raw .ElementCount))) :
    let p_ptr : Pointer (BasicProvenance Unit) := thin_ptr.widen (some (.ElementCount (Int.ofNat vals.length)));
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    let refTy := Ty.Ptr (.Ref .Immutable in_pointee);
    live_fn_spec env TermPost metaFn (fun args => iprop(⌜args = [(.Ptr p_ptr, .Ptr (.Raw .ElementCount))]⌝)) (fun rv => iprop(⌜rv = .Int (Int.ofNat vals.length)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_ptr, refTy)]⌝ ∗ live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩))
        (fun rv => iprop(⌜rv = .Int (Int.ofNat vals.length)⌝ ∗ live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩)) := by
  intro p_ptr p refTy
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfret).1; have hwf_raw := (Function.wf_locals_get hwf hftmp).1
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_raw : (Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hmk_ref : (PtrType.Ref .Immutable in_pointee).metaKind = .ElementCount := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_pt]
  have hlay_a : refTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
    dsimp only [refTy]; unfold Ty.layout?; rw [hmk_ref]; rfl
  have hlay_raw : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_right (by intro h; cases h)]
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists hwf_u
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .ElementCount)) _ _ hwf_raw hlay_raw
  iapply (enter_1arg_ctx env TermPost func ret a0 b0 refTy (.Int (IntType.usizeTy T)) ((Target.ptrSize T).mulNat 2) (Target.ptrSize T) (Target.ptrAlign T) ual (.Ptr p_ptr) _ _
    (live_fn_spec env TermPost metaFn (fun args => iprop(⌜args = [(.Ptr p_ptr, .Ptr (.Raw .ElementCount))]⌝)) (fun rv => iprop(⌜rv = .Int (Int.ofNat vals.length)⌝)))
    iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩) hargs hret hstart hfret hfa0 hlay_a hlay_u
    (fun _ => by iintro ⟨%h0, Hsl, #Hinb⟩; subst h0; isplitr; { ipureintro; rfl }; iframe Hsl Hinb))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨#Hmeta, ⟨Hsl, #Hinb⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  have hsz_sl : env.computeSize in_pointee.layout p_ptr.metadata = .ret ⟨vals.length * elemSz.raw⟩ := by
    have hmul : elemSz.mulM (Int.ofNat vals.length) = .ret ⟨vals.length * elemSz.raw⟩ := by
      unfold Size.mulM Size.fromBytes
      have hnn : ¬ (elemSz.bytes * Int.ofNat vals.length < 0) :=
        Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
      change ITree.ret ({ raw := (elemSz.bytes * Int.ofNat vals.length).toNat } : Size) = _
      congr 1; simp only [Size.bytes, Int.ofNat_eq_natCast]; rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
    rw [hlay_pt]; dsimp only [p_ptr]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign ThinPointer.widen; dsimp only; rw [hmul]; rfl
  have hd_val : iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩) ⊢
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_ptr) refTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩) }} := by
    iintro ⟨Hsl0, #Hinb0⟩; apply (iwp_checkValueDerefLang_ptr (threadWP env TermPost) NoErrPost tid env p_ptr (.Ref .Immutable in_pointee))
    · iintro ⟨Hsl0, #Hinb0⟩; ihave Hchk := iwp_checkPtrDerefLang_slice_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env p dq_s vals elemTy elemSz elemAl (.Ref .Immutable in_pointee) in_pointee rfl hsz_sl helay $$ [Hsl0]
      · iframe Hsl0 Hinb0
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ Hsl1; iframe Hsl1 Hinb0
  iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ a0 true refTy p0 (.Ptr p_ptr) iprop(live_typed_slice_pts T env p dq_s vals elemTy ∗ live_place_inbounds T p ⟨vals.length * elemSz.raw⟩)) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hd_val | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hsl]; { iframe Hsl Hinb }; iintro Hp0 ⟨Hsl, #Hinb⟩; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ tmp (.Ptr (.Raw .ElementCount)) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hftmp | exact hlay_raw | exact hsz_raw | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2] at hm) | skip)
  inext; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok_tmp Hun_tmp; dsimp only
  iapply (live_wp_assign_addrOf_deref_slice_raw_local_uninit hwide env TermPost _ _ _ _ up _ tmp a0 (.Ref .Immutable in_pointee) in_pointee elemTy elemSz elemAl ptmp p0 p_ptr (.own 1) dq_s vals) <;>
    (first | exact hbb0 | rfl | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_raw | exact hwf_a | rfl | exact hlay_pt | exact helay | exact hslice_lay | rfl | skip)
  inext; isplitl [Hun_tmp]; { iexact Hun_tmp }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hsl]; { iexact Hsl }; isplitr; { iexact Hinb }; iintro Hptmp Hp0 Hsl #Hinb; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr ptmp ret_ptr nb ub b0 _ metaFn metaName metaPtr tmp ret c0 b3 b1 bu b3_stmts (.Ptr (.Raw .ElementCount)) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount)) (.Ptr p_ptr)
    (fun args => iprop(⌜args = [(.Ptr p_ptr, .Ptr (.Raw .ElementCount))]⌝)) (fun rv => iprop(⌜rv = .Int (Int.ofNat vals.length)⌝))) <;>
    (first | exact hbb0 | rfl | exact hftmp | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_raw | exact hwf_u | exact hno_raw | exact hno_u | exact hMPtr | exact hMFrom | exact hMWf | exact hMLoc | exact hMConv | exact hMRet | exact hMArgs | exact hMA0 | exact checkAbiCompat_usize_self T | exact checkAbiCompat_raw_self .ElementCount (Or.inr rfl) | exact hbb3 | exact hb3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitr; { ipureintro; rfl }; isplitr; { iexact Hmeta }; iintro %rv %hrv Huntmp' Hpret; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp (.Ptr (.Raw .ElementCount)) idtmp ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hftmp | exact hlay_raw | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
  isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Huntmp']; { iexact Huntmp' }; iintro %locs2 %⟨hsorted2, hperm2⟩
  iapply (step_ret_1arg_post hwide env TermPost tid caller_fr func callers up ret ret_ptr caller_ret_ptr nb ub (.Int (IntType.usizeTy T)) (.Int (Int.ofNat vals.length)) id_ret (Target.ptrSize T) ual b1 _ locs2 [(a0, p0)] _ hret hfret hlay_u hno_u hwf_u hprov_ret hsorted2 hperm2 _ hbb1 rfl rfl)
  iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) (.Ptr p_ptr) refTy hfa0 hlay_a hprov0); iframe Htok0 Hp0 }; iempintro
  · isplitr; { ipureintro; rfl }; iframe Hsl Hinb

end SliceAndMetadataShims

/-! ## Section 3: `UnsafeCell::{new, get}` & `AtomicUsize::{new, as_ptr}` (`arc.llbc`) -/

section UnsafeCellAndAtomicUsizeShims

/-- `UnsafeCell::new` (`arc FN[14]`, `bbs=1`): wraps `inVal : innerTy` in 1-field tuple `ucTy` (with optional `.Validate (.Local ret) false`). -/
theorem live_fn_spec_unsafeCell_new {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (innerTy ucTy : Ty) (headLay : TupleHeadLayout) (sz : Size) (al_i al_u : Align) (inVal : MrValue) (retagRet : Bool)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hfret : func.locals.get ret = some ucTy) (hfa0 : func.locals.get a0 = some innerTy) (hftmp : func.locals.get tmp = some innerTy) (huc : ucTy = .Tuple [(Size.ZERO, innerTy)] headLay none)
    (hlay_i : innerTy.layout? T = some (.Sized sz al_i)) (hlay_u : ucTy.layout? T = some (.Sized sz al_u)) (hno_i : innerTy.hasNoSafePtrs = true) (hno_u : ucTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.Tuple [.Load (.Local tmp)] ucTy)] ++ (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(inVal, innerTy)]⌝)) (fun rv => iprop(⌜rv = .Tuple [inVal]⌝)) := by
  have hwf_i := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfret).1; have hsz_i := ty_wf_layout_sized_validSize T env.prog innerTy sz al_i hwf_i hlay_i
  iapply (enter_1arg_ctx env TermPost func ret a0 b0 innerTy ucTy sz sz al_i al_u inVal _ _ iprop(emp) iprop(emp) hargs hret hstart hfret hfa0 hlay_i hlay_u (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true innerTy p0 inVal) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_i | exact hno_i | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 innerTy inVal sz al_i b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_i | exact hsz_i | exact hwf_i | exact hno_i | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
    icases live_place_pts_extract_val_valid env { ptr := ptmp.widen none, aligned := true } (.own 1) inVal innerTy $$ Hptmp with ⟨Hptmp, #Hv_i⟩
    have hd_i : val_valid T env inVal innerTy ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang inVal innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, val_valid T env inVal innerTy }} := by
      iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env inVal innerTy hno_i $$ Hv; iapply IrisITree.wpi_wand $$ Hdf; iintro %_ _; iexact Hv
    iapply (live_wp_assign_tuple1_uninit hwide env TermPost _ _ _ _ up _ ret tmp innerTy ucTy headLay ret_ptr ptmp (.own 1) inVal (val_valid T env inVal innerTy)) <;>
      (first | exact huc | exact hbb0 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_u | exact hwf_i | exact hd_i | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitr; { iexact Hv_i }; iintro Hpret Hptmp #_; dsimp only
    let preStmts : SpecList Statement := [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.Tuple [.Load (.Local tmp)] ucTy)]
    iapply (step_opt_validate_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagRet preStmts [.StorageDead tmp] .Return .Regular ret ucTy ret_ptr (.Tuple [inVal])
      (by dsimp only [preStmts]; exact hbb0) rfl hfret (sm_get_of_perm_sorted hsorted1 hperm1 (by simp)) hwf_u hno_u)
    isplitl [Hpret]; { iexact Hpret }; iintro Hpret; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp innerTy inVal idtmp sz al_i b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | cases retagRet <;> rfl | exact hftmp | exact hlay_i | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub innerTy ucTy inVal (.Tuple [inVal]) id_ret id0 sz sz al_i al_u b0 _ locs2 hret hfret hfa0 hlay_i hlay_u hno_u hwf_u hprov_ret hprov0 hsorted2 hperm2 _ hbb0 (by cases retagRet <;> rfl) rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `UnsafeCell::get` (`arc mono #12`, `bbs=1`, exact 17-statement `b0`): takes `&UnsafeCell<T>` and returns `*mut T`,
    parameterized over any mask-opening `ptr_inbounds_alive` view-shift resource `D` (working uniformly for both local `live_place_pts` and `arcHandle`). -/
theorem live_fn_spec_unsafeCell_get {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 t2 t3 t4 t5 t6 : LocalName) (b0 : BbName) (in_pointee : PointeeInfo) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (E : CoPset) (D : IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2) (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2 ∧ t4 ≠ t3)
    (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ t2 ∧ t5 ≠ t3 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ t2 ∧ t6 ≠ t3 ∧ t6 ≠ t4 ∧ t6 ≠ t5)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable in_pointee)))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Raw .None))) (hft6 : func.locals.get t6 = some (.Ptr (.Raw .None)))
    (hlay_in : in_pointee.layout = .Sized sz al) (hlay_uc : ucTupleTy.layout? T = some (.Sized sz al))
    (hvs : D ⊢ |={⊤, E}=> ∃ dq : DFrac, ptr_inbounds_alive T thin_ptr sz.bytes dq ∗ (ptr_inbounds_alive T thin_ptr sz.bytes dq ={E, ⊤}=∗ D))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6,
       .Assign (.Local t6) (.AddrOf (.Deref (.Load (.Local a0)) ucTupleTy) (.Raw .None)),
       .Assign (.Local t5) (.Load (.Local t6)),
       .Assign (.Local t4) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t5))),
       .Assign (.Local t3) (.Load (.Local t4)),
       .StorageDead t5,
       .Assign (.Local t2) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t3))),
       .Assign (.Local ret) (.Load (.Local t2)),
       .StorageDead t6, .StorageDead t4, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩) :
    let refTy := Ty.Ptr (.Ref .Immutable in_pointee);
    let pVal : MrValue := .Ptr (thin_ptr.widen none);
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(pVal, refTy)]⌝ ∗ D)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D)) := by
  intro refTy pVal
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_raw := (Function.wf_locals_get hwf hfret).1
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hmk_ref : (PtrType.Ref .Immutable in_pointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_in]
  have hlay_a : refTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by dsimp only [refTy]; unfold Ty.layout?; rw [hmk_ref]; rfl
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_raw hlay_raw
  have hal_in : env.computeAlign in_pointee.layout (thin_ptr.widen none).metadata = .ret al := by rw [hlay_in]; rfl
  have hsz_in : env.computeSize in_pointee.layout (thin_ptr.widen none).metadata = .ret sz := by rw [hlay_in]; rfl
  iapply (enter_1arg_ctx env TermPost func ret a0 b0 refTy (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) pVal _ _
    iprop(emp) D hargs hret hstart hfret hfa0 hlay_a hlay_raw (fun _ => by iintro ⟨%h0, HD⟩; subst h0; isplitr; { ipureintro; rfl }; iexact HD))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
    iintro ⟨_, HD, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    icases live_place_pts_extract_val_valid env { ptr := p0.widen none, aligned := true } (.own 1) pVal refTy $$ Hp0 with ⟨Hp0, #Hv0⟩
    have h_addr_lem : val_valid T env pVal refTy ⊢@{IProp GF} ⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝ := by
      unfold val_valid ptr_valid; iintro ⟨%h1, _⟩; ipureintro; exact h1
    icases h_addr_lem $$ Hv0 with %haddr
    have hd_val : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang pVal refTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} :=
      iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env (thin_ptr.widen none) (.Ref .Immutable in_pointee) in_pointee sz D D rfl hsz_in hvs
    iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ a0 true refTy p0 pVal D) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hd_val | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hp0 HD; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_raw | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist2.1, hdist2.2] at hm) | skip)
    inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_raw | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist3.1, hdist3.2.1, hdist3.2.2] at hm) | skip)
    inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw | exact hsz_p | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist4.1, hdist4.2.1, hdist4.2.2.1, hdist4.2.2.2] at hm) | skip)
    inext; iintro %pt4 %id4 %locs3 %⟨hprov4, _, _, _⟩ %⟨hsorted3, hperm3⟩ Htok4 Hun4; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t5 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft5 | exact hlay_raw | exact hsz_p | exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist5.1, hdist5.2.1, hdist5.2.2.1, hdist5.2.2.2.1, hdist5.2.2.2.2] at hm) | skip)
    inext; iintro %pt5 %id5 %locs4 %⟨hprov5, _, _, _⟩ %⟨hsorted4, hperm4⟩ Htok5 Hun5; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t6 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t5, pt5), (t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft6 | exact hlay_raw | exact hsz_p | exact hsorted4 | exact hperm4 | (intro _ hm; simp [hdist6.1, hdist6.2.1, hdist6.2.2.1, hdist6.2.2.2.1, hdist6.2.2.2.2.1, hdist6.2.2.2.2.2] at hm) | skip)
    inext; iintro %pt6 %id6 %locs5 %⟨hprov6, _, _, _⟩ %⟨hsorted5, hperm5⟩ Htok6 Hun6; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 : Int) = 6 from rfl]
    iapply (live_wp_assign_addrOf_deref_raw_vs_local_uninit hwide env TermPost _ _ _ _ up _ t6 a0 (.Ref .Immutable in_pointee) (.Raw .None) in_pointee ucTupleTy sz al pt6 p0 (thin_ptr.widen none) (.own 1) E D) <;>
      (first | exact hbb0 | rfl | exact hft6 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact hwf_a | rfl | exact PtrType.noConfusion | (intro _; exact PtrType.noConfusion) | exact hmk_ref.symm | exact hal_in | exact hsz_in | exact hlay_uc | exact hvs | skip)
    inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hpt6 Hp0 HD; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t5 t6 (.Ptr (.Raw .None)) pt5 pt6 (.own 1) pVal) <;> (first | exact hbb0 | rfl | exact hft5 | exact hft6 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact hno_raw | (simp; done) | skip)
    inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro Hpt5 Hpt6; dsimp only
    iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t4 t5 (.Raw .None) (.Raw .None) pt4 pt5 thin_ptr (.own 1)) <;>
      (first | exact hbb0 | rfl | exact hft4 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hft5 | exact hwf_raw | rfl | (intro _; exact PtrType.noConfusion) | exact PtrType.noConfusion | exact haddr | skip)
    inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt4 Hpt5; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t3 t4 (.Ptr (.Raw .None)) pt3 pt4 (.own 1) pVal) <;> (first | exact hbb0 | rfl | exact hft3 | exact hft4 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact hno_raw | (simp; done) | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt3 Hpt4; dsimp only
    have hperm5_t5 : List.Perm locs5.entries ((t5, pt5) :: [(t6, pt6), (t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) :=
      hperm5.trans (by apply List.Perm.swap)
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 (.Ptr (.Raw .None)) pVal id5 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t6, pt6), (t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft5 | exact hlay_raw | exact hprov5 | exact hsorted5 | exact hperm5_t5 | skip)
    isplitl [Htok5]; { iexact Htok5 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro %locs6 %⟨hsorted6, hperm6⟩
    iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t2 t3 (.Raw .None) (.Raw .None) pt2 pt3 thin_ptr (.own 1)) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted6 hperm6 (by simp) | exact hft3 | exact hwf_raw | rfl | (intro _; exact PtrType.noConfusion) | exact PtrType.noConfusion | exact haddr | skip)
    inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ ret t2 (.Ptr (.Raw .None)) ret_ptr pt2 (.own 1) pVal) <;> (first | exact hbb0 | rfl | exact hfret | exact hft2 | exact sm_get_of_perm_sorted hsorted6 hperm6 (by simp) | exact hwf_raw | exact hno_raw | (simp; done) | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpret Hpt2; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 (.Ptr (.Raw .None)) pVal id6 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft6 | exact hlay_raw | exact hprov6 | exact hsorted6 | exact hperm6 | skip)
    isplitl [Htok6]; { iexact Htok6 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro %locs7 %⟨hsorted7, hperm7⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) pVal id4 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw | exact hprov4 | exact hsorted7 | exact hperm7 | skip)
    isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro %locs8 %⟨hsorted8, hperm8⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs8 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr (.Raw .None)) pVal id3 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact hlay_raw | exact hprov3 | exact hsorted8 | exact hperm8 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs9 %⟨hsorted9, hperm9⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs9 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr (.Raw .None)) pVal id2 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hlay_raw | exact hprov2 | exact hsorted9 | exact hperm9 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs10 %⟨hsorted10, hperm10⟩
    iapply (step_ret_1arg_post hwide env TermPost tid caller_fr func callers up ret ret_ptr caller_ret_ptr nb ub (.Ptr (.Raw .None)) pVal id_ret (Target.ptrSize T) (Target.ptrAlign T) b0 _ locs10 [(a0, p0)] _ hret hfret hlay_raw hno_raw hwf_raw hprov_ret hsorted10 hperm10 _ hbb0 rfl rfl)
    iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok0 Hp0]
    · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) pVal refTy hfa0 hlay_a hprov0); iframe Htok0 Hp0 }; iempintro
    · isplitr; { ipureintro; rfl }; iexact HD
  · iempintro

/-- Direct `live_place_pts ∗ live_place_inbounds` corollary of `live_fn_spec_unsafeCell_get`. -/
theorem live_fn_spec_unsafeCell_get_direct {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 t2 t3 t4 t5 t6 : LocalName) (b0 : BbName) (in_pointee : PointeeInfo) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2) (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2 ∧ t4 ≠ t3)
    (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ t2 ∧ t5 ≠ t3 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ t2 ∧ t6 ≠ t3 ∧ t6 ≠ t4 ∧ t6 ≠ t5)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable in_pointee)))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Raw .None))) (hft6 : func.locals.get t6 = some (.Ptr (.Raw .None)))
    (hlay_in : in_pointee.layout = .Sized sz al) (hlay_uc : ucTupleTy.layout? T = some (.Sized sz al))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6,
       .Assign (.Local t6) (.AddrOf (.Deref (.Load (.Local a0)) ucTupleTy) (.Raw .None)),
       .Assign (.Local t5) (.Load (.Local t6)),
       .Assign (.Local t4) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t5))),
       .Assign (.Local t3) (.Load (.Local t4)),
       .StorageDead t5,
       .Assign (.Local t2) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t3))),
       .Assign (.Local ret) (.Load (.Local t2)),
       .StorageDead t6, .StorageDead t4, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩) :
    let pl : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
    let refTy := Ty.Ptr (.Ref .Immutable in_pointee);
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), refTy)]⌝ ∗ live_place_pts T env pl dq v ucTupleTy ∗ live_place_inbounds T pl sz))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗ live_place_pts T env pl dq v ucTupleTy ∗ live_place_inbounds T pl sz)) :=
  live_fn_spec_unsafeCell_get hwide env TermPost func ret a0 t2 t3 t4 t5 t6 b0 in_pointee ucTupleTy sz al thin_ptr ⊤
    iprop(live_place_pts T env { ptr := thin_ptr.widen none, aligned := true } dq v ucTupleTy ∗ live_place_inbounds T { ptr := thin_ptr.widen none, aligned := true } sz)
    hwf hargs hret hstart hdist2 hdist3 hdist4 hdist5 hdist6 hfret hfa0 hft2 hft3 hft4 hft5 hft6 hlay_in hlay_uc
    (live_place_inbounds_vs_direct env { ptr := thin_ptr.widen none, aligned := true } dq v ucTupleTy sz al hlay_uc) hbb0

/-- `CellAndArc` (`arcHandle`) corollary of `live_fn_spec_unsafeCell_get`. -/
theorem live_fn_spec_unsafeCell_get_arc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T)
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 t2 t3 t4 t5 t6 : LocalName) (b0 : BbName) (in_pointee : PointeeInfo) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2) (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2 ∧ t4 ≠ t3)
    (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ t2 ∧ t5 ≠ t3 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ t2 ∧ t6 ≠ t3 ∧ t6 ≠ t4 ∧ t6 ≠ t5)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable in_pointee)))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Raw .None))) (hft6 : func.locals.get t6 = some (.Ptr (.Raw .None)))
    (hlay_in : in_pointee.layout = .Sized sz al) (hlay_uc : ucTupleTy.layout? T = some (.Sized sz al))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6,
       .Assign (.Local t6) (.AddrOf (.Deref (.Load (.Local a0)) ucTupleTy) (.Raw .None)),
       .Assign (.Local t5) (.Load (.Local t6)),
       .Assign (.Local t4) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t5))),
       .Assign (.Local t3) (.Load (.Local t4)),
       .StorageDead t5,
       .Assign (.Local t2) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t3))),
       .Assign (.Local ret) (.Load (.Local t2)),
       .StorageDead t6, .StorageDead t4, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩) :
    let refTy := Ty.Ptr (.Ref .Immutable in_pointee);
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), refTy)]⌝ ∗ arcHandle N env ptr L id cap γ q v P))
        (fun rv => iprop(⌜rv = .Ptr ((L.countPtr ptr).widen none)⌝ ∗ arcHandle N env ptr L id cap γ q v P)) :=
  live_fn_spec_unsafeCell_get hwide env TermPost func ret a0 t2 t3 t4 t5 t6 b0 in_pointee ucTupleTy sz al (L.countPtr ptr) (⊤ \ ↑N)
    (arcHandle N env ptr L id cap γ q v P)
    hwf hargs hret hstart hdist2 hdist3 hdist4 hdist5 hdist6 hfret hfa0 hft2 hft3 hft4 hft5 hft6 hlay_in hlay_uc
    (arcHandle_count_inbounds_vs N env ptr L id cap γ q v P sz al hlay_u hfit) hbb0

private theorem beq_eq_of_lawful_atom {α : Type} (b1 b2 : BEq α) (l1 : @LawfulBEq α b1) (l2 : @LawfulBEq α b2) : b1 = b2 := by
  have hfn : b1.beq = b2.beq := by
    funext x y; apply Bool.eq_iff_iff.mpr; constructor
    · intro h; have heq := @eq_of_beq α b1 l1 x y h; subst heq; exact @beq_self_eq_true α b2 l2.toReflBEq x
    · intro h; have heq := @eq_of_beq α b2 l2 x y h; subst heq; exact @beq_self_eq_true α b1 l1.toReflBEq x
  cases b1; cases b2; cases hfn; rfl

private theorem ty_decode_basicProv_to_mem_atom {T : Type} [Target T] (ty : Ty) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (v : MrValue)
    (h : @OptionT.run _ _ (@Ty.decode T _ (BasicProvenance Unit) instBEqProd ty bytes) = .ret (some v)) :
    @OptionT.run _ _ (@Ty.decode T _ (Memory.Provenance (BasicMem T)) (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) ty bytes) = .ret (some v) := by
  have l2 : @LawfulBEq (BasicProvenance Unit) instBEqProd :=
    { rfl := fun {a} => by rcases a with ⟨⟨x⟩, ⟨⟩⟩; change (x == x && (() == ())) = true; simp
      eq_of_beq := fun {a b} h => by
        rcases a with ⟨⟨x⟩, ⟨⟩⟩; rcases b with ⟨⟨y⟩, ⟨⟩⟩; change (x == y && (() == ())) = true at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, _⟩; rfl }
  have l1 : @LawfulBEq (Memory.Provenance (BasicMem T)) (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) :=
    { rfl := fun {_} => @decide_eq_true _ _ rfl, eq_of_beq := fun {_ _} h => @of_decide_eq_true _ _ h }
  rw [beq_eq_of_lawful_atom _ _ l1 l2]; exact h

private theorem live_wp_assign_transmute_local_generic
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (srcTy dstTy : Ty) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (sz : Size) (al_s al_d : Align) (dq_src : DFrac)
    (inVal outVal : MrValue) (bs : List (AbstractByte (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf T env.prog) (hwf_src : srcTy.Wf T env.prog) (hno_src : srcTy.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hlay_s : srcTy.layout? T = some (.Sized sz al_s)) (hlay_d : dstTy.layout? T = some (.Sized sz al_d))
    (henc : srcTy.encode T inVal = .ret bs) (hdec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd dstTy bs) = .ret (some outVal)) (hval_out : ⊢@{IProp GF} val_valid T env outVal dstTy) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dstTy (.Load (.Local src)) _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src srcTy src_ptr dq_src inVal (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
    have hd_a : (emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang outVal dstTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, emp }} := by
      iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env outVal dstTy hno_dst); iapply hval_out
    iexists al_s, al_d, sz, bs, outVal, iprop(emp : IProp GF); isplitr
    · ipureintro; exact ⟨Ty.layout_eq_ret_of_layout? T srcTy (.Sized sz al_s) hlay_s, Ty.layout_eq_ret_of_layout? T dstTy (.Sized sz al_d) hlay_d, henc, ty_decode_basicProv_to_mem_atom _ _ _ hdec, hd_a⟩
    isplitr; · iapply hval_out
    isplitr; · iempintro
    iintro ⟨#Hv_out, Hemp⟩; iclear Hemp; isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
    isplitl [Hdst]; · iexact Hdst
    isplitr; · iexact Hv_out
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- `AtomicUsize::new` (`arc mono #13`, `bbs=1`): transmutes `usize` into `AtomicUsize` (with optional `.Validate (.Local ret) false`). -/
theorem live_fn_spec_atomicUsize_new {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (usizeTy atomTy : Ty) (sz : Size) (al_u al_a : Align)
    (n : Int) (outVal : MrValue) (bs : List (AbstractByte (BasicProvenance Unit))) (retagRet : Bool)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hfret : func.locals.get ret = some atomTy) (hfa0 : func.locals.get a0 = some usizeTy) (hftmp : func.locals.get tmp = some usizeTy)
    (hlay_u : usizeTy.layout? T = some (.Sized sz al_u)) (hlay_a : atomTy.layout? T = some (.Sized sz al_a)) (hno_u : usizeTy.hasNoSafePtrs = true) (hno_a : atomTy.hasNoSafePtrs = true)
    (henc : usizeTy.encode T (.Int n) = .ret bs) (hdec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd atomTy bs) = .ret (some outVal)) (hval_out : ⊢@{IProp GF} val_valid T env outVal atomTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.UnOp (.Cast (.Transmute atomTy)) (.Load (.Local tmp)))] ++ (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Int n, usizeTy)]⌝)) (fun rv => iprop(⌜rv = outVal⌝)) := by
  have hwf_u := (Function.wf_locals_get hwf hfa0).1; have hwf_a := (Function.wf_locals_get hwf hfret).1; have hsz_u := ty_wf_layout_sized_validSize T env.prog usizeTy sz al_u hwf_u hlay_u
  iapply (enter_1arg_ctx env TermPost func ret a0 b0 usizeTy atomTy sz sz al_u al_a (.Int n) _ _ iprop(emp) iprop(emp) hargs hret hstart hfret hfa0 hlay_u hlay_a (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true usizeTy p0 (.Int n)) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 usizeTy (.Int n) sz al_u b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_u | exact hsz_u | exact hwf_u | exact hno_u | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
    iapply (live_wp_assign_transmute_local_generic hwide env TermPost _ _ _ _ up _ ret tmp usizeTy atomTy ret_ptr ptmp sz al_u al_a (.own 1) (.Int n) outVal bs) <;>
      (first | exact hbb0 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hftmp | exact hwf_a | exact hwf_u | exact hno_u | exact hno_a | exact hlay_u | exact hlay_a | exact henc | exact hdec | exact hval_out | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hpret Hptmp; dsimp only
    let preStmts : SpecList Statement := [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.UnOp (.Cast (.Transmute atomTy)) (.Load (.Local tmp)))]
    iapply (step_opt_validate_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagRet preStmts [.StorageDead tmp] .Return .Regular ret atomTy ret_ptr outVal
      (by dsimp only [preStmts]; exact hbb0) rfl hfret (sm_get_of_perm_sorted hsorted1 hperm1 (by simp)) hwf_a hno_a)
    isplitl [Hpret]; { iexact Hpret }; iintro Hpret; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp usizeTy (.Int n) idtmp sz al_u b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | cases retagRet <;> rfl | exact hftmp | exact hlay_u | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub usizeTy atomTy (.Int n) outVal id_ret id0 sz sz al_u al_a b0 _ locs2 hret hfret hfa0 hlay_u hlay_a hno_a hwf_a hprov_ret hprov0 hsorted2 hperm2 _ hbb0 (by cases retagRet <;> rfl) rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `AtomicUsize::as_ptr` (`arc mono #25`, `bbs=7`): projects `&AtomicUsize → &UnsafeCell<usize>`, calls `UnsafeCell::get`, and casts `*mut UnsafeCell<usize> → *mut usize`.
    Parameterized over any mask-opening `ptr_inbounds_alive` resource `D`. -/
theorem live_fn_spec_atomicUsize_as_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func ucGetFn castFn : Function) (ucGetName castName : FnName) (ret a0 t2 t3 ug0 mc0 : LocalName) (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee uc_pointee : PointeeInfo) (atom_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (E : CoPset) (D : IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_uc : uc_pointee.layout = .Sized sz al) (hinh_uc : uc_pointee.inhabited = true)
    (htup_lay : (Ty.Tuple atom_fields headLay none).layout? T = some (.Sized sz al)) (hfields_ne : atom_fields ≠ [])
    (hf0 : atom_fields.indexAtM 0 = .ret (Size.ZERO, ucTupleTy)) (hf0_lay : ucTupleTy.layout? T = some (.Sized sz al))
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hvs : D ⊢ |={⊤, E}=> ∃ dq : DFrac, ptr_inbounds_alive T thin_ptr sz.bytes dq ∗ (ptr_inbounds_alive T thin_ptr sz.bytes dq ={E, ⊤}=∗ D))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.AddrOf (.Field (.Deref (.Load (.Local a0)) (.Tuple atom_fields headLay none)) 0) (.Ref .Immutable uc_pointee))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3], .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (ugPtr mcPtr : ThinPointer (BasicProvenance Unit))
    (hUgPtr : env.fn_ptrs.get ucGetName = some ugPtr) (hUgFrom : (env.fnFromPtr (.Ptr (ugPtr.widen none))).run = .ret (.ok ucGetFn)) (hUgWf : Function.Wf T ucGetFn env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [ug0]) (hUgA0 : ucGetFn.locals.get ug0 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hMcPtr : env.fn_ptrs.get castName = some mcPtr) (hMcFrom : (env.fnFromPtr (.Ptr (mcPtr.widen none))).run = .ret (.ok castFn)) (hMcWf : Function.Wf T castFn env.prog) (hMcLoc : castFn.localsValidSize T = true) (hMcConv : func.calling_convention = castFn.calling_convention)
    (hMcRet : castFn.locals.get castFn.ret = some (.Ptr (.Raw .None))) (hMcArgs : castFn.args = [mc0]) (hMcA0 : castFn.locals.get mc0 = some (.Ptr (.Raw .None))) :
    let atomRefTy := Ty.Ptr (.Ref .Immutable atom_pointee);
    let ucRefTy := Ty.Ptr (.Ref .Immutable uc_pointee);
    let pVal : MrValue := .Ptr (thin_ptr.widen none);
    (live_fn_spec env TermPost ucGetFn (fun args => iprop(⌜args = [(pVal, ucRefTy)]⌝ ∗ D)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D)) ∗
      live_fn_spec env TermPost castFn (fun args => iprop(⌜args = [(pVal, .Ptr (.Raw .None))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = pVal⌝))) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = [(pVal, atomRefTy)]⌝ ∗ D)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D)) := by
  intro atomRefTy ucRefTy pVal
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_raw := (Function.wf_locals_get hwf hfret).1; have hwf_uc := (Function.wf_locals_get hwf hft3).1
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hmk_at : (PtrType.Ref .Immutable atom_pointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_at]
  have hmk_uc : (PtrType.Ref .Immutable uc_pointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_uc]
  have hlay_a : atomRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by dsimp only [atomRefTy]; unfold Ty.layout?; rw [hmk_at]; rfl
  have hlay_ucref : ucRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by dsimp only [ucRefTy]; unfold Ty.layout?; rw [hmk_uc]; rfl
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_raw hlay_raw
  have hsz_in : env.computeSize atom_pointee.layout (thin_ptr.widen none).metadata = .ret sz := by rw [hlay_at]; rfl
  have hsz_uc : env.computeSize uc_pointee.layout (thin_ptr.widen none).metadata = .ret sz := by rw [hlay_uc]; rfl
  have hcompat_uc : checkAbiCompatibility ucRefTy ucRefTy = .ret true := by
    dsimp only [ucRefTy]; rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_uc]; rfl
  iapply (enter_1arg_ctx env TermPost func ret a0 b0 atomRefTy (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) pVal _ _
    _ D hargs hret hstart hfret hfa0 hlay_a hlay_raw (fun _ => by iintro ⟨%h0, HD⟩; subst h0; isplitr; { ipureintro; rfl }; iexact HD))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
    iintro ⟨⟨#Hug, #Hmc⟩, HD, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    icases live_place_pts_extract_val_valid env { ptr := p0.widen none, aligned := true } (.own 1) pVal atomRefTy $$ Hp0 with ⟨Hp0, #Hv0⟩
    have h_addr_lem : val_valid T env pVal atomRefTy ⊢@{IProp GF} ⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝ := by
      unfold val_valid ptr_valid; iintro ⟨%h1, _⟩; ipureintro; exact h1
    icases h_addr_lem $$ Hv0 with %haddr
    have hd_at : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang pVal atomRefTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} :=
      iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env (thin_ptr.widen none) (.Ref .Immutable atom_pointee) atom_pointee sz D D rfl hsz_in hvs
    have hd_uc : iprop(⌜[(pVal, ucRefTy)] = [(pVal, ucRefTy)]⌝ ∗ D) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang pVal ucRefTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜[(pVal, ucRefTy)] = [(pVal, ucRefTy)]⌝ ∗ D) }} := by
      iintro ⟨_, HD0⟩; ihave Hw := iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env (thin_ptr.widen none) (.Ref .Immutable uc_pointee) uc_pointee sz D D rfl hsz_uc hvs $$ HD0
      iapply IrisITree.wpi_wand $$ Hw; iintro %_ HD1; isplitr; { ipureintro; rfl }; iexact HD1
    iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ a0 true atomRefTy p0 pVal D) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hd_at | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hp0 HD; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_raw | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist2.1, hdist2.2] at hm) | skip)
    inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 ucRefTy (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_ucref | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist3.1, hdist3.2.1, hdist3.2.2] at hm) | skip)
    inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
    iapply (live_wp_assign_addrOf_field0_deref_ref_vs_local_uninit hwide env TermPost _ _ _ _ up _ t3 a0 atom_pointee uc_pointee atom_fields headLay ucTupleTy sz al pt3 p0 (thin_ptr.widen none) (.own 1) E D) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_uc | exact hwf_a | rfl | exact hlay_at | exact hlay_uc | exact hinh_uc | exact htup_lay | exact hfields_ne | exact hf0 | exact hf0_lay | exact hinb_z | exact hvs | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hpt3 Hp0 HD; dsimp only
    iapply (step_call_1arg_pre_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt3 pt2 nb ub b0 _ ucGetFn ucGetName ugPtr t3 t2 ug0 b5 b1 (some bu1) b5_stmts ucRefTy (.Ptr (.Raw .None)) ucRefTy pVal
      (fun args => iprop(⌜args = [(pVal, ucRefTy)]⌝ ∗ D)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D))) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact hft2 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_uc | exact hwf_raw | exact hno_raw | exact hUgPtr | exact hUgFrom | exact hUgWf | exact hUgLoc | exact hUgConv | exact hUgRet | exact hUgArgs | exact hUgA0 | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact hcompat_uc | exact hd_uc | exact hbb5 | exact hb5 | skip)
    inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [HD]; { isplitr; { ipureintro; rfl }; iexact HD }; isplitr; { iexact Hug }; iintro %rv1 ⟨%hrv1, HD⟩ Hun3' Hpt2; subst rv1
    iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 ucRefTy id3 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb1 | rfl | exact hft3 | exact hlay_ucref | exact hprov3 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3']; { iexact Hun3' }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs3 caller_ret_ptr pt2 ret_ptr nb ub b1 _ castFn castName mcPtr t2 ret mc0 b6 b3 (some bu2) b6_stmts (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) pVal
      (fun args => iprop(⌜args = [(pVal, .Ptr (.Raw .None))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = pVal⌝))) <;>
      (first | exact hbb1 | rfl | exact hft2 | exact hfret | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_raw | exact hno_raw | exact hMcPtr | exact hMcFrom | exact hMcWf | exact hMcLoc | exact hMcConv | exact hMcRet | exact hMcArgs | exact hMcA0 | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact hbb6 | exact hb6 | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { ipureintro; exact ⟨rfl, haddr⟩ }; isplitr; { iexact Hmc }; iintro %rv2 %hrv2 Hun2' Hpret; subst rv2
    iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr (.Raw .None)) id2 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb3 | rfl | exact hft2 | exact hlay_raw | exact hprov2 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hun2']; { iexact Hun2' }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_ret_1arg_post hwide env TermPost tid caller_fr func callers up ret ret_ptr caller_ret_ptr nb ub (.Ptr (.Raw .None)) pVal id_ret (Target.ptrSize T) (Target.ptrAlign T) b3 _ locs4 [(a0, p0)] _ hret hfret hlay_raw hno_raw hwf_raw hprov_ret hsorted4 hperm4 _ hbb3 rfl rfl)
    iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok0 Hp0]
    · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) pVal atomRefTy hfa0 hlay_a hprov0); iframe Htok0 Hp0 }; iempintro
    · isplitr; { ipureintro; rfl }; iexact HD

/-- Direct `live_place_pts ∗ live_place_inbounds` corollary of `live_fn_spec_atomicUsize_as_ptr`. -/
theorem live_fn_spec_atomicUsize_as_ptr_direct {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func ucGetFn castFn : Function) (ucGetName castName : FnName) (ret a0 t2 t3 ug0 mc0 : LocalName) (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee uc_pointee : PointeeInfo) (atom_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_uc : uc_pointee.layout = .Sized sz al) (hinh_uc : uc_pointee.inhabited = true)
    (htup_lay : (Ty.Tuple atom_fields headLay none).layout? T = some (.Sized sz al)) (hfields_ne : atom_fields ≠ [])
    (hf0 : atom_fields.indexAtM 0 = .ret (Size.ZERO, ucTupleTy)) (hf0_lay : ucTupleTy.layout? T = some (.Sized sz al))
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.AddrOf (.Field (.Deref (.Load (.Local a0)) (.Tuple atom_fields headLay none)) 0) (.Ref .Immutable uc_pointee))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3], .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (ugPtr mcPtr : ThinPointer (BasicProvenance Unit))
    (hUgPtr : env.fn_ptrs.get ucGetName = some ugPtr) (hUgFrom : (env.fnFromPtr (.Ptr (ugPtr.widen none))).run = .ret (.ok ucGetFn)) (hUgWf : Function.Wf T ucGetFn env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [ug0]) (hUgA0 : ucGetFn.locals.get ug0 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hMcPtr : env.fn_ptrs.get castName = some mcPtr) (hMcFrom : (env.fnFromPtr (.Ptr (mcPtr.widen none))).run = .ret (.ok castFn)) (hMcWf : Function.Wf T castFn env.prog) (hMcLoc : castFn.localsValidSize T = true) (hMcConv : func.calling_convention = castFn.calling_convention)
    (hMcRet : castFn.locals.get castFn.ret = some (.Ptr (.Raw .None))) (hMcArgs : castFn.args = [mc0]) (hMcA0 : castFn.locals.get mc0 = some (.Ptr (.Raw .None))) :
    let pl : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
    let D_dir : IProp GF := iprop(live_place_pts T env pl dq v ucTupleTy ∗ live_place_inbounds T pl sz);
    (live_fn_spec env TermPost ucGetFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Ref .Immutable uc_pointee))]⌝ ∗ D_dir)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗ D_dir)) ∗
      live_fn_spec env TermPost castFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Ref .Immutable atom_pointee))]⌝ ∗ D_dir))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗ D_dir)) :=
  live_fn_spec_atomicUsize_as_ptr hwide env TermPost func ucGetFn castFn ucGetName castName ret a0 t2 t3 ug0 mc0 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee uc_pointee atom_fields headLay ucTupleTy sz al thin_ptr ⊤ _ hwf hargs hret hstart hdist2 hdist3 hfret hfa0 hft2 hft3 hlay_at hlay_uc hinh_uc
    htup_lay hfields_ne hf0 hf0_lay hinb_z (live_place_inbounds_vs_direct env { ptr := thin_ptr.widen none, aligned := true } dq v ucTupleTy sz al hf0_lay)
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 ugPtr mcPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 hMcPtr hMcFrom hMcWf hMcLoc hMcConv hMcRet hMcArgs hMcA0

/-- `CellAndArc` (`arcHandle`) corollary of `live_fn_spec_atomicUsize_as_ptr`. -/
theorem live_fn_spec_atomicUsize_as_ptr_arc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T)
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func ucGetFn castFn : Function) (ucGetName castName : FnName) (ret a0 t2 t3 ug0 mc0 : LocalName) (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee uc_pointee : PointeeInfo) (atom_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_uc : uc_pointee.layout = .Sized sz al) (hinh_uc : uc_pointee.inhabited = true)
    (htup_lay : (Ty.Tuple atom_fields headLay none).layout? T = some (.Sized sz al)) (hfields_ne : atom_fields ≠ [])
    (hf0 : atom_fields.indexAtM 0 = .ret (Size.ZERO, ucTupleTy)) (hf0_lay : ucTupleTy.layout? T = some (.Sized sz al))
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.AddrOf (.Field (.Deref (.Load (.Local a0)) (.Tuple atom_fields headLay none)) 0) (.Ref .Immutable uc_pointee))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3], .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (ugPtr mcPtr : ThinPointer (BasicProvenance Unit))
    (hUgPtr : env.fn_ptrs.get ucGetName = some ugPtr) (hUgFrom : (env.fnFromPtr (.Ptr (ugPtr.widen none))).run = .ret (.ok ucGetFn)) (hUgWf : Function.Wf T ucGetFn env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [ug0]) (hUgA0 : ucGetFn.locals.get ug0 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hMcPtr : env.fn_ptrs.get castName = some mcPtr) (hMcFrom : (env.fnFromPtr (.Ptr (mcPtr.widen none))).run = .ret (.ok castFn)) (hMcWf : Function.Wf T castFn env.prog) (hMcLoc : castFn.localsValidSize T = true) (hMcConv : func.calling_convention = castFn.calling_convention)
    (hMcRet : castFn.locals.get castFn.ret = some (.Ptr (.Raw .None))) (hMcArgs : castFn.args = [mc0]) (hMcA0 : castFn.locals.get mc0 = some (.Ptr (.Raw .None))) :
    let D_arc := arcHandle N env ptr L id cap γ q v P;
    (live_fn_spec env TermPost ucGetFn (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Ref .Immutable uc_pointee))]⌝ ∗ D_arc)) (fun rv => iprop(⌜rv = .Ptr ((L.countPtr ptr).widen none)⌝ ∗ D_arc)) ∗
      live_fn_spec env TermPost castFn (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None))] ∧ SpecInt.inBounds (L.countPtr ptr).addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = .Ptr ((L.countPtr ptr).widen none)⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Ref .Immutable atom_pointee))]⌝ ∗ D_arc))
        (fun rv => iprop(⌜rv = .Ptr ((L.countPtr ptr).widen none)⌝ ∗ D_arc)) :=
  live_fn_spec_atomicUsize_as_ptr hwide env TermPost func ucGetFn castFn ucGetName castName ret a0 t2 t3 ug0 mc0 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee uc_pointee atom_fields headLay ucTupleTy sz al (L.countPtr ptr) (⊤ \ ↑N) (arcHandle N env ptr L id cap γ q v P)
    hwf hargs hret hstart hdist2 hdist3 hfret hfa0 hft2 hft3 hlay_at hlay_uc hinh_uc htup_lay hfields_ne hf0 hf0_lay hinb_z
    (arcHandle_count_inbounds_vs N env ptr L id cap γ q v P sz al hlay_u hfit)
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 ugPtr mcPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 hMcPtr hMcFrom hMcWf hMcLoc hMcConv hMcRet hMcArgs hMcA0

/-- Closed end-to-end `CellAndArc` (`arcHandle`) corollary for `AtomicUsize::as_ptr`,
    discharging `UnsafeCell::get` via `live_fn_spec_unsafeCell_get_arc` and `mut_ptr::cast` via
    `StdCoreShimsWP.live_fn_spec_mutPtr_cast_2tmp`. -/
theorem live_fn_spec_atomicUsize_as_ptr_arc_closed {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T) (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func ucGetFn castFn : Function) (ucGetName castName : FnName) (ret a0 t2 t3 ug0 ugRet ug2 ug3 ug4 ug5 ug6 mc0 mcRet mc1 mc2 : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 ugB0 mcB0 : BbName) (b5_stmts b6_stmts : List Statement) (atom_pointee uc_pointee : PointeeInfo) (atom_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (ucTupleTy : Ty) (sz : Size) (al : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist2 : t2 ≠ ret ∧ t2 ≠ a0) (hdist3 : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_uc : uc_pointee.layout = .Sized sz al) (hinh_uc : uc_pointee.inhabited = true) (htup_lay : (Ty.Tuple atom_fields headLay none).layout? T = some (.Sized sz al)) (hfields_ne : atom_fields ≠ [])
    (hf0 : atom_fields.indexAtM 0 = .ret (Size.ZERO, ucTupleTy)) (hf0_lay : ucTupleTy.layout? T = some (.Sized sz al)) (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.AddrOf (.Field (.Deref (.Load (.Local a0)) (.Tuple atom_fields headLay none)) 0) (.Ref .Immutable uc_pointee))], .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3], .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false]) (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (ugPtr mcPtr : ThinPointer (BasicProvenance Unit))
    (hUgPtr : env.fn_ptrs.get ucGetName = some ugPtr) (hUgFrom : (env.fnFromPtr (.Ptr (ugPtr.widen none))).run = .ret (.ok ucGetFn)) (hUgWf : Function.Wf T ucGetFn env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRetLoc : ucGetFn.ret = ugRet) (hUgStart : ucGetFn.start = ugB0) (hUgRet : ucGetFn.locals.get ugRet = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [ug0]) (hUgA0 : ucGetFn.locals.get ug0 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hUgDist2 : ug2 ≠ ugRet ∧ ug2 ≠ ug0) (hUgDist3 : ug3 ≠ ugRet ∧ ug3 ≠ ug0 ∧ ug3 ≠ ug2) (hUgDist4 : ug4 ≠ ugRet ∧ ug4 ≠ ug0 ∧ ug4 ≠ ug2 ∧ ug4 ≠ ug3) (hUgDist5 : ug5 ≠ ugRet ∧ ug5 ≠ ug0 ∧ ug5 ≠ ug2 ∧ ug5 ≠ ug3 ∧ ug5 ≠ ug4) (hUgDist6 : ug6 ≠ ugRet ∧ ug6 ≠ ug0 ∧ ug6 ≠ ug2 ∧ ug6 ≠ ug3 ∧ ug6 ≠ ug4 ∧ ug6 ≠ ug5)
    (hUgFt2 : ucGetFn.locals.get ug2 = some (.Ptr (.Raw .None))) (hUgFt3 : ucGetFn.locals.get ug3 = some (.Ptr (.Raw .None))) (hUgFt4 : ucGetFn.locals.get ug4 = some (.Ptr (.Raw .None))) (hUgFt5 : ucGetFn.locals.get ug5 = some (.Ptr (.Raw .None))) (hUgFt6 : ucGetFn.locals.get ug6 = some (.Ptr (.Raw .None)))
    (hUgBb0 : ucGetFn.blocks.get ugB0 = some ⟨[.Validate (.Local ug0) true, .StorageLive ug2, .StorageLive ug3, .StorageLive ug4, .StorageLive ug5, .StorageLive ug6, .Assign (.Local ug6) (.AddrOf (.Deref (.Load (.Local ug0)) ucTupleTy) (.Raw .None)), .Assign (.Local ug5) (.Load (.Local ug6)), .Assign (.Local ug4) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local ug5))), .Assign (.Local ug3) (.Load (.Local ug4)), .StorageDead ug5, .Assign (.Local ug2) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local ug3))), .Assign (.Local ugRet) (.Load (.Local ug2)), .StorageDead ug6, .StorageDead ug4, .StorageDead ug3, .StorageDead ug2], .Return, .Regular⟩)
    (hMcPtr : env.fn_ptrs.get castName = some mcPtr) (hMcFrom : (env.fnFromPtr (.Ptr (mcPtr.widen none))).run = .ret (.ok castFn)) (hMcWf : Function.Wf T castFn env.prog) (hMcLoc : castFn.localsValidSize T = true) (hMcConv : func.calling_convention = castFn.calling_convention)
    (hMcRetLoc : castFn.ret = mcRet) (hMcStart : castFn.start = mcB0) (hMcDist_ar : mc0 ≠ mcRet) (hMcDist_1r : mc1 ≠ mcRet) (hMcDist_1a : mc1 ≠ mc0) (hMcDist_2r : mc2 ≠ mcRet) (hMcDist_2a : mc2 ≠ mc0) (hMcDist_21 : mc2 ≠ mc1)
    (hMcRet : castFn.locals.get mcRet = some (.Ptr (.Raw .None))) (hMcArgs : castFn.args = [mc0]) (hMcA0 : castFn.locals.get mc0 = some (.Ptr (.Raw .None))) (hMcFt1 : castFn.locals.get mc1 = some (.Ptr (.Raw .None))) (hMcFt2 : castFn.locals.get mc2 = some (.Ptr (.Raw .None)))
    (hMcBb0 : castFn.blocks.get mcB0 = some ⟨[.Validate (.Local mc0) true, .StorageLive mc1, .StorageLive mc2, .Assign (.Local mc2) (.Load (.Local mc0)), .Assign (.Local mc1) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local mc2))), .Assign (.Local mcRet) (.Load (.Local mc1)), .StorageDead mc2, .StorageDead mc1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Ref .Immutable atom_pointee))]⌝ ∗ arcHandle N env ptr L id cap γ q v P))
        (fun rv => iprop(⌜rv = .Ptr ((L.countPtr ptr).widen none)⌝ ∗ arcHandle N env ptr L id cap γ q v P)) := by
  iapply (live_fn_spec_atomicUsize_as_ptr_arc hwide N env TermPost func ucGetFn castFn ucGetName castName ret a0 t2 t3 ug0 mc0 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee uc_pointee atom_fields headLay ucTupleTy sz al ptr L id cap γ q v P
    hwf hargs hret hstart hdist2 hdist3 hfret hfa0 hft2 hft3 hlay_at hlay_uc hinh_uc htup_lay hfields_ne hf0 hf0_lay hinb_z hlay_u hfit
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 ugPtr mcPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv (by rw [hUgRetLoc]; exact hUgRet) hUgArgs hUgA0
    hMcPtr hMcFrom hMcWf hMcLoc hMcConv (by rw [hMcRetLoc]; exact hMcRet) hMcArgs hMcA0)
  isplitr
  · exact live_fn_spec_unsafeCell_get_arc hwide N env TermPost ucGetFn ugRet ug0 ug2 ug3 ug4 ug5 ug6 ugB0 uc_pointee ucTupleTy sz al ptr L id cap γ q v P
      hUgWf hUgArgs hUgRetLoc hUgStart hUgDist2 hUgDist3 hUgDist4 hUgDist5 hUgDist6 hUgRet hUgA0 hUgFt2 hUgFt3 hUgFt4 hUgFt5 hUgFt6 hlay_uc hf0_lay hlay_u hfit hUgBb0
  · exact live_fn_spec_mutPtr_cast_2tmp hwide env TermPost castFn mcRet mc0 mc1 mc2 mcB0 (.Raw .None) (.Raw .None) (L.countPtr ptr)
      rfl rfl rfl rfl (fun _ h => PtrType.noConfusion h) (fun h => PtrType.noConfusion h) hMcWf hMcArgs hMcRetLoc hMcStart hMcDist_ar hMcDist_1r hMcDist_1a hMcDist_2r hMcDist_2a hMcDist_21 hMcRet hMcA0 hMcFt1 hMcFt2 hMcBb0

end UnsafeCellAndAtomicUsizeShims

/-! ## Section 4: `fence`, `atomic_add`/`atomic_sub`, and `AtomicUsize::{fetch_add, fetch_sub}` (`arc.llbc`) -/

section AtomicFenceAndFetchShims

private theorem enter_1arg_aligned_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align)
    (inVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (id_ret id0 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) →
      (0 < p0.addr ∧ aal.isAligned p0.addr = true ∧ SpecInt.inBounds (p0.addr + asz.bytes) .Unsigned (Target.ptrSize T) = true) →
      specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] →
        (Δ ∗ Extra ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, hpos0, hal0, hinb0⟩, Htok0, Hp0⟩
    dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted (by simpa [hret, hargs] using hperm)); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem enter_3arg_aligned_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 a1 a2 : LocalName) (b0 : BbName) (a0Ty a1Ty a2Ty retTy : Ty) (sz0 sz1 sz2 rsz : Size) (al0 al1 al2 ral : Align)
    (v0 v1 v2 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty) (hfa2 : func.locals.get a2 = some a2Ty) (hlay0 : a0Ty.layout? T = some (.Sized sz0 al0)) (hlay1 : a1Ty.layout? T = some (.Sized sz1 al1)) (hlay2 : a2Ty.layout? T = some (.Sized sz2 al2)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(v0, a0Ty), (v1, a1Ty), (v2, a2Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 p1 p2 : ThinPointer (BasicProvenance Unit)) (id_ret id0 id1 id2 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) → p1.provenance = some (id1, ()) → p2.provenance = some (id2, ()) →
      (0 < p2.addr ∧ al2.isAligned p2.addr = true ∧ SpecInt.inBounds (p2.addr + sz2.bytes) .Unsigned (Target.ptrSize T) = true) →
      specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)] →
        (Δ ∗ Extra ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr sz0 al0 ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 a0Ty ∗
          stackSlotTok T id1 .Stack p1.addr sz1 al1 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 a1Ty ∗
          stackSlotTok T id2 .Stack p2.addr sz2 al2 ∗ live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 a2Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
  · cases hlen2
  · cases hlen2
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [a1, a2] hargs p0 [p1, p2] (v0, a0Ty) [(v1, a1Ty), (v2, a2Ty)] $$ Hargs_fr with ⟨Harg0, Hrest1⟩
    icases live_frame_args_pts_cons env callee_fr [a1, a2] a1 [a2] rfl p1 [p2] (v1, a1Ty) [(v2, a2Ty)] $$ Hrest1 with ⟨Harg1, Hrest2⟩
    icases live_frame_args_pts_cons env callee_fr [a2] a2 [] rfl p2 [] (v2, a2Ty) [] $$ Hrest2 with ⟨Harg2, _⟩
    icases live_frame_arg_pts_unpack env callee_fr a0 p0 v0 a0Ty a0Ty sz0 al0 hfa0 hlay0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    icases live_frame_arg_pts_unpack env callee_fr a1 p1 v1 a1Ty a1Ty sz1 al1 hfa1 hlay1 $$ Harg1 with ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
    icases live_frame_arg_pts_unpack env callee_fr a2 p2 v2 a2Ty a2Ty sz2 al2 hfa2 hlay2 $$ Harg2 with ⟨%id2, %⟨_, _, hprov2, hpos2, hal2, hinb2⟩, Htok2, Hp2⟩
    dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 p2 id_ret id0 id1 id2 hprov_ret hprov0 hprov1 hprov2 ⟨hpos2, hal2, hinb2⟩ hsorted (by simpa [hret, hargs] using hperm)); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem step_call_2arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr p0 p1 pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (arg0 arg1 dstLoc c0 c1 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement)
    (ty0 ty1 dstTy c0Ty c1Ty : Ty) (v0 v1 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1)] (.Local dstLoc) (some ba) bu)
    (hf0 : func.locals.get arg0 = some ty0) (hf1 : func.locals.get arg1 = some ty1) (hfdst : func.locals.get dstLoc = some dstTy) (hg0 : locs.get arg0 = some p0) (hg1 : locs.get arg1 = some p1) (hgdst : locs.get dstLoc = some pdst)
    (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno0 : ty0.hasNoSafePtrs = true) (hno1 : ty1.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat0 : checkAbiCompatibility ty0 c0Ty = .ret true) (hcompat1 : checkAbiCompatibility ty1 c1Ty = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗
        live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        Pre [(v0, ty0), (v1, ty1)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hp0, Hp1, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention
    [.InPlace (.Local arg0), .InPlace (.Local arg1)] dstLoc ba bu calleeFn calleePtr pdst dstTy dstTy Pre Post
    (Pargs := iprop(live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ Pre [(v0, ty0), (v1, ty1)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 ∗ live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1))
    (evalArgs := [(v0, ty0), (v1, ty1)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hp0, Hp1, Hpre⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg0 [.InPlace (.Local arg1)] _ _ up ty0 p0 v0) <;> (first | exact hf0 | exact hg0 | exact hwf0 | exact hno0 | skip); isplitl [Hp0]; { iexact Hp0 }; iintro Hun0' #Hv0'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg1 [] _ _ up ty1 p1 v1) <;> (first | exact hf1 | exact hg1 | exact hwf1 | exact hno1 | skip); isplitl [Hp1]; { iexact Hp1 }; iintro Hun1' #Hv1'
    iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv0' }; isplitr; { iexact Hv1' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; isplitl [Hun0']; { iexact Hun0' }; iexact Hun1'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c0Ty, hCA0, hcompat0, hwf0⟩
    · exact ⟨c1Ty, hCA1, hcompat1, hwf1⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hp0 Hp1 Hpre]; { iframe Hp0 Hp1 Hpre }; isplitr; { iexact Hcal }; iintro %rv ⟨Hun0', Hun1'⟩ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hpdst

/-- Step `dst = AddrOf (.Deref (.Load r) pt_ty) (.Ref .Immutable pointee)` backed by any mask-opening `ptr_inbounds_alive` resource `D`. -/
theorem live_wp_assign_addrOf_deref_ref_vs_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (E : CoPset) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Immutable pointee))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable pointee))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr (.Ref .Immutable pointee))) (hr : fr.locals.get r = some r_ptr)
    (hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf T env.prog)
    (hmeta : p_ptr.metadata = none) (hlay_pt : pointee.layout = .Sized sz al) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (hvs : D ⊢ |={⊤, E}=> ∃ dq : DFrac, ptr_inbounds_alive T p_ptr.thin_pointer sz.bytes dq ∗ (ptr_inbounds_alive T p_ptr.thin_pointer sz.bytes dq ={E, ⊤}=∗ D)) :
    let refTy := Ty.Ptr (.Ref .Immutable pointee);
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) refTy ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) refTy -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro refTy
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Immutable pointee)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, HD, Hk⟩
  icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) (.Ref .Immutable pointee) $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv_in⟩
  cases heq_p
  have hal_in : env.computeAlign pointee.layout p_ptr.metadata = .ret al := by rw [hlay_pt, hmeta]; rfl
  have hsz_in : env.computeSize pointee.layout p_ptr.metadata = .ret sz := by rw [hlay_pt, hmeta]; rfl
  have h_pv_info : ptr_valid T env p_ptr (.Ref .Immutable pointee) ⊢@{IProp GF} ⌜al.isAligned p_ptr.thin_pointer.addr = true⌝ := by
    unfold ptr_valid; dsimp only [PtrType.safePointee]
    iintro ⟨_, _, %sz', %al', %⟨_, hal', _, _, hok, _⟩⟩
    rw [hal_in] at hal'; cases hal'; ipureintro; exact hok
  icases h_pv_info $$ Hpv_in with %haligned
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst refTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hd_val : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_ptr) refTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env p_ptr (.Ref .Immutable pointee) pointee sz D D rfl hsz_in hvs
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr r refTy r_ptr dq_r (.Ptr p_ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_ref hd_val $$ [Hr HD]
  · iframe Hr HD
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨Hdst, Hk⟩, #_⟩, #Hpv_in⟩, _⟩, Hld_r⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', HD'⟩; subst hres_r; dsimp only
  have hty_lay : pt_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  have hca_pt : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by rw [hmeta]; rfl
  iexists p_ptr, (.Ref .Immutable pointee), pointee, al, sz, (.Sized sz al), al, E, iprop(□ ptr_valid T env p_ptr (.Ref .Immutable pointee) ∗ D ∗ live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) refTy ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) refTy -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy)
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, rfl, hal_in, haligned, hsz_in, hty_lay, hca_pt, ?_⟩
    iintro ⟨#Hpv_out0, HD0, Hdst0, Hk0, Hr0⟩
    ihave Hopen := hvs $$ HD0; imod Hopen with ⟨%dq_al, Hpi, Hclose_vs⟩; imodintro; iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
    ihave Hhd := Hclose_vs $$ Hpi'; imod Hhd with HD1; imodintro
    iexists callers, fr, iprop(D ∗ live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) refTy ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) refTy -∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) refTy)
    isplitr
    · apply BI.pure_intro; refine ⟨rfl, ?_⟩
      iintro ⟨HD2, Hrest2⟩
      ihave Hchk := iwp_checkPtrDerefLang_inbounds_vs (threadWP env TermPost) NoErrPost tid env p_ptr (.Ref .Immutable pointee) pointee sz D D rfl hsz_in hvs $$ HD2
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ HD3; iframe HD3 Hrest2
    isplitr; · iexact Hpv_out0
    isplitl [HD1 Hdst0 Hk0 Hr0]; · iframe HD1 Hdst0 Hk0 Hr0
    iintro ⟨#Hpv', ⟨HD2, Hdst2, Hk2, Hr2⟩⟩
    isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_ref⟩
    isplitl [Hdst2]; · iexact Hdst2
    isplitr; · iapply live_val_valid_ptr $$ Hpv'
    iintro Hdst3; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
    iapply Hk2 $$ Hdst3 Hr2 HD2
  isplitr; { iexact Hpv_in }; iframe HD' Hdst Hk Hr'

/-- `core::sync::atomic::fence` (`arc mono #18`, `bbs=28`): parametric over taken Ordering discriminant `ordDisc`
    and `atomic_fence` callee, handling `IntToInt (GetDiscriminant a0)`, `Switch` over ordering cases, optional `Goto` wrapper,
    `Call atomic_fence`, optional `.Validate ret false`, optional `Goto b_ret`, and live `t2` at `Return`. -/
theorem live_fn_spec_fence_arm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func fenceFn : Function) (fenceName : FnName) (ret a0 t2 : LocalName)
    (b0 b1 b_case b_call b_after b_arm_end b_ret b_ub : BbName) (bu : Option BbName)
    (b_after_stmts : List Statement) (cases : SpecMap Int BbName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz dsz : Size) (ordAl dal : Align)
    (ordDisc : Int) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0)
    (hfret : func.locals.get ret = some unitTy) (hfa0 : func.locals.get a0 = some (.Enum variants discr_ty disc ordSz ordAl)) (hft2 : func.locals.get t2 = some (.Int discr_ty))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true)
    (hlay_d : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal)) (hrep : discr_ty.canRepresent ordDisc = true) (hsz_s : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t2, .Assign (.Local t2) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local a0)))], .Switch (.Load (.Local t2)) cases b_ub, .Regular⟩)
    (hcases : cases.get ordDisc = some b_case) (hcase_goto : b_case = b_call ∨ func.blocks.get b_case = some ⟨[], .Goto b_call, .Regular⟩)
    (hbb_call : func.blocks.get b_call = some ⟨[], .Call (.Constant (.FnPointer fenceName) (.Ptr .FnPtr)) func.calling_convention [] (.Local ret) (some b_after) bu, .Regular⟩)
    (hbb_after : func.blocks.get b_after = some ⟨b_after_stmts, .Goto b_arm_end, .Regular⟩) (hba : b_after_stmts = [] ∨ b_after_stmts = [.Validate (.Local ret) false])
    (harm_end : b_arm_end = b_ret ∨ func.blocks.get b_arm_end = some ⟨[], .Goto b_ret, .Regular⟩)
    (hbb_ret : func.blocks.get b_ret = some ⟨[], .Return, .Regular⟩)
    (fencePtr : ThinPointer (BasicProvenance Unit))
    (hFPtr : env.fn_ptrs.get fenceName = some fencePtr) (hFFrom : (env.fnFromPtr (.Ptr (fencePtr.widen none))).run = .ret (.ok fenceFn))
    (hFWf : Function.Wf T fenceFn env.prog) (hFLoc : fenceFn.localsValidSize T = true) (hFConv : func.calling_convention = fenceFn.calling_convention)
    (hFRet : fenceFn.locals.get fenceFn.ret = some unitTy) (hFArgs : fenceFn.args = []) :
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    live_fn_spec env TermPost fenceFn (fun _ => iprop(emp)) (fun rv => iprop(⌜rv = unitValue⌝)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Variant ordDisc (.Tuple []), ordTy)]⌝)) (fun rv => iprop(⌜rv = unitValue⌝)) := by
  intro ordTy
  have hwf_e := (Function.wf_locals_get hwf hfa0).1; have hwf_d := (Function.wf_locals_get hwf hft2).1; have hwf_u := (Function.wf_locals_get hwf hfret).1
  have hsz_d := ty_wf_layout_sized_validSize T env.prog (.Int discr_ty) dsz dal hwf_d hlay_d
  have hlay_u : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [unitTy, checkFieldsAbi, assertM]; rfl
  iapply (enter_1arg_aligned_ctx env TermPost func ret a0 b0 ordTy unitTy ordSz Size.ZERO ordAl Align.ONE (.Variant ordDisc (.Tuple [])) _ _ _ iprop(emp) hargs hret hstart hfret hfa0 rfl hlay_u (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, _, hinb0⟩ hsorted hperm0
  iintro ⟨#Hfence, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true ordTy p0 _) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_e | exact hno_e | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply live_wp_goto <;> (first | exact hbb0 | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Int discr_ty) dsz dal [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hft2 | exact hlay_d | exact hsz_d | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  have hpl_eq : ({ ptr := ({ addr := p0.addr, provenance := some (id0, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p0.widen none, aligned := true } := by cases p0; cases hprov0; rfl
  have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id0 .Stack p0.addr ordSz ordAl; rw [hpl_eq] at hst_inb; icases hst_inb $$ Htok0 with ⟨Htok0, #Hinb0_slot⟩
  have haddr_u : SpecInt.inBounds p0.addr .Unsigned (Target.ptrSize T) = true := by simpa [ThinPointer.widen] using @live_place_inbounds_of_stack T _ { ptr := p0.widen none, aligned := true } ordSz hpos0 hinb0
  have hend_u : SpecInt.inBounds (p0.addr + ordSz.bytes) .Unsigned (Target.ptrSize T) = true := hinb0
  iapply (live_wp_assign_intToInt_getDiscriminant_local_uninit hwide env TermPost _ _ _ _ up _ t2 a0 variants discr_ty disc ordSz ordAl pt2 p0 (.own 1) ordDisc (.Tuple [])) <;>
    (first | exact hbb1 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_d | exact hwf_e | exact hrep | exact hsz_s | exact haddr_u | exact hend_u | skip)
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hinb0_slot }; iintro Hpt2 Hp0 #_; dsimp only; rw [show (0 + 1 + 1 : Int) = 2 from rfl]
  iapply (live_wp_switch_int env TermPost _ _ (callers ++ [caller_fr]) _ up _ t2 discr_ty pt2 cases b_ub (.own 1) ordDisc) <;>
    (first | exact hbb1 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_d | skip)
  inext; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { iempintro }; iintro Hpt2 _; dsimp only [StackFrame.jumpToBlock]; rw [hcases, Option.getD_some]
  have hstep_call : cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [⟨func, locs1, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_call, 0, ()⟩], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [⟨func, locs1, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_case, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
    iintro Hk; rcases hcase_goto with rfl | hbb_c
    · iexact Hk
    · iapply live_wp_goto <;> (first | exact hbb_c | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iexact Hk
  iapply hstep_call
  iapply (step_call_0arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr ret_ptr nb ub b_call _ fenceFn fenceName fencePtr ret b_after b_arm_end bu b_after_stmts unitTy (fun _ => iprop(emp)) (fun rv => iprop(⌜rv = unitValue⌝))) <;>
    (first | exact hbb_call | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_u | exact hno_u | exact hFPtr | exact hFFrom | exact hFWf | exact hFLoc | exact hFConv | exact hFRet | exact hFArgs | exact hcompat_u | exact hbb_after | exact hba | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitr; { iempintro }; isplitr; { iexact Hfence }; iintro %rv %hrv Hpret; subst rv
  have hstep_ret : cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [⟨func, locs1, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_ret, 0, ()⟩], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [⟨func, locs1, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_arm_end, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
    iintro Hk; rcases harm_end with rfl | hbb_ae
    · iexact Hk
    · iapply live_wp_goto <;> (first | exact hbb_ae | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iexact Hk
  iapply hstep_ret
  have hperm1_ret : List.Perm locs1.entries ((ret, ret_ptr) :: [(t2, pt2), (a0, p0)]) := hperm1.trans (by apply List.Perm.swap)
  iapply (step_ret_1arg_post hwide env TermPost tid caller_fr func callers up ret ret_ptr caller_ret_ptr nb ub unitTy unitValue id_ret Size.ZERO Align.ONE b_ret _ locs1 [(t2, pt2), (a0, p0)] (fun rv => iprop(⌜rv = unitValue⌝)) hret hfret hlay_u hno_u hwf_u hprov_ret hsorted1 hperm1_ret _ hbb_ret rfl rfl)
  iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok2 Hpt2 Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok2 Hpt2]
    · iapply (live_local_slot_res_of_pts env func t2 pt2 id2 dsz dal (.Int ordDisc) (.Int discr_ty) hft2 hlay_d hprov2); iframe Htok2 Hpt2
    isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts env func a0 p0 id0 ordSz ordAl (.Variant ordDisc (.Tuple [])) ordTy hfa0 rfl hprov0); iframe Htok0 Hp0
    iempintro
  · ipureintro; rfl

/-- `core::sync::atomic::fence(Ordering::Acquire)` (`ordDisc = 2`), discharging `atomic_fence` via `live_fn_spec_specialOp_atomicFence`. -/
theorem live_fn_spec_fence_acquire {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func fenceFn : Function) (fenceName : FnName) (ret a0 t2 : LocalName)
    (b0 b1 b_case b_call b_after b_arm_end b_ret b_ub : BbName) (bu : Option BbName)
    (b_after_stmts : List Statement) (cases : SpecMap Int BbName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz dsz : Size) (ordAl dal : Align)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0)
    (hfret : func.locals.get ret = some unitTy) (hfa0 : func.locals.get a0 = some (.Enum variants discr_ty disc ordSz ordAl)) (hft2 : func.locals.get t2 = some (.Int discr_ty))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true)
    (hlay_d : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal)) (hrep : discr_ty.canRepresent 2 = true) (hsz_s : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t2, .Assign (.Local t2) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local a0)))], .Switch (.Load (.Local t2)) cases b_ub, .Regular⟩)
    (hcases : cases.get 2 = some b_case) (hcase_goto : b_case = b_call ∨ func.blocks.get b_case = some ⟨[], .Goto b_call, .Regular⟩)
    (hbb_call : func.blocks.get b_call = some ⟨[], .Call (.Constant (.FnPointer fenceName) (.Ptr .FnPtr)) func.calling_convention [] (.Local ret) (some b_after) bu, .Regular⟩)
    (hbb_after : func.blocks.get b_after = some ⟨b_after_stmts, .Goto b_arm_end, .Regular⟩) (hba : b_after_stmts = [] ∨ b_after_stmts = [.Validate (.Local ret) false])
    (harm_end : b_arm_end = b_ret ∨ func.blocks.get b_arm_end = some ⟨[], .Goto b_ret, .Regular⟩)
    (hbb_ret : func.blocks.get b_ret = some ⟨[], .Return, .Regular⟩)
    (fencePtr : ThinPointer (BasicProvenance Unit))
    (hFPtr : env.fn_ptrs.get fenceName = some fencePtr) (hFFrom : (env.fnFromPtr (.Ptr (fencePtr.widen none))).run = .ret (.ok fenceFn))
    (hFWf : Function.Wf T fenceFn env.prog) (hFLoc : fenceFn.localsValidSize T = true) (hFConv : func.calling_convention = fenceFn.calling_convention)
    (hFRet : fenceFn.locals.get fenceFn.ret = some unitTy) (hFArgs : fenceFn.args = [])
    (fValStmts : List Statement) (fBlk0 : BasicBlock) (hFBlk0 : fenceFn.blocks.get fenceFn.start = some fBlk0)
    (hFStmts : fBlk0.statements = fValStmts ++ [.Assign (.Local fenceFn.ret) (.Tuple [] unitTy)])
    (hFTerm : fBlk0.terminator = .Return) (hFVal : ValidatableThinSpecialArgs fenceFn fValStmts) :
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Variant 2 (.Tuple []), ordTy)]⌝)) (fun rv => iprop(⌜rv = unitValue⌝)) := by
  intro ordTy
  iapply (live_fn_spec_fence_arm hwide env TermPost func fenceFn fenceName ret a0 t2 b0 b1 b_case b_call b_after b_arm_end b_ret b_ub bu b_after_stmts cases variants discr_ty disc ordSz dsz ordAl dal 2
    hwf hargs hret hstart hdist hfret hfa0 hft2 hno_e hlay_d hrep hsz_s hbb0 hbb1 hcases hcase_goto hbb_call hbb_after hba harm_end hbb_ret fencePtr hFPtr hFFrom hFWf hFLoc hFConv hFRet hFArgs)
  exact live_fn_spec_specialOp_atomicFence hwide env TermPost fenceFn unitTy fValStmts fBlk0 hFWf rfl hFRet hFBlk0 hFStmts hFTerm hFVal

/-- `core::sync::atomic::{atomic_add, atomic_sub}` (`arc mono #26, #27`): parametric over taken Ordering discriminant `ordDisc`,
    intrinsic wrapper `xopFn` (`atomic_xadd` / `atomic_xsub`), and arbitrary `Pre_x / Post_x` (working for both CAS loops and `CellAndArc`!). -/
theorem live_fn_spec_atomicOp_branch {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func xopFn : Function) (xopName : FnName) (ret a0 a1 a2 t4 tp tv xc0 xc1 : LocalName)
    (b0 b1 b_case b_call b_after b_dead b_ret b_ub : BbName) (bu : Option BbName) (b_after_stmts : List Statement) (cases : SpecMap Int BbName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz dsz usz : Size) (ordAl dal ual : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (deltaVal ordDisc : Int) (Pre_x : SpecList (MrValue × Ty) → IProp GF) (Post_x : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2)
    (hdistp : tp ≠ ret ∧ tp ≠ a0 ∧ tp ≠ a1 ∧ tp ≠ a2 ∧ tp ≠ t4)
    (hdistv : tv ≠ ret ∧ tv ≠ a0 ∧ tv ≠ a1 ∧ tv ≠ a2 ∧ tv ≠ t4 ∧ tv ≠ tp)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Int discr_ty)) (hftp : func.locals.get tp = some (.Ptr (.Raw .None))) (hftv : func.locals.get tv = some (.Int (IntType.usizeTy T)))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized usz ual)) (hlay_d : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal))
    (hrep : discr_ty.canRepresent ordDisc = true) (hsz_s : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t4, .Assign (.Local t4) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local a2)))], .Switch (.Load (.Local t4)) cases b_ub, .Regular⟩)
    (hcases : cases.get ordDisc = some b_case) (hcase_goto : b_case = b_call ∨ func.blocks.get b_case = some ⟨[], .Goto b_call, .Regular⟩)
    (hbb_call : func.blocks.get b_call = some ⟨[.StorageLive tp, .Assign (.Local tp) (.Load (.Local a0)), .StorageLive tv, .Assign (.Local tv) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer xopName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tp), .InPlace (.Local tv)] (.Local ret) (some b_after) bu, .Regular⟩)
    (hbb_after : func.blocks.get b_after = some ⟨b_after_stmts, .Goto b_dead, .Regular⟩) (hba : b_after_stmts = [] ∨ b_after_stmts = [.Validate (.Local ret) false])
    (hbb_dead : func.blocks.get b_dead = some ⟨[.StorageDead tv, .StorageDead tp], .Goto b_ret, .Regular⟩)
    (hbb_ret : func.blocks.get b_ret = some ⟨[], .Return, .Regular⟩)
    (xopPtr : ThinPointer (BasicProvenance Unit))
    (hXPtr : env.fn_ptrs.get xopName = some xopPtr) (hXFrom : (env.fnFromPtr (.Ptr (xopPtr.widen none))).run = .ret (.ok xopFn))
    (hXWf : Function.Wf T xopFn env.prog) (hXLoc : xopFn.localsValidSize T = true) (hXConv : func.calling_convention = xopFn.calling_convention)
    (hXRet : xopFn.locals.get xopFn.ret = some (.Int (IntType.usizeTy T))) (hXArgs : xopFn.args = [xc0, xc1])
    (hXA0 : xopFn.locals.get xc0 = some (.Ptr (.Raw .None))) (hXA1 : xopFn.locals.get xc1 = some (.Int (IntType.usizeTy T))) :
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    let xArgs := [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, usizeTy)];
    live_fn_spec env TermPost xopFn Pre_x Post_x ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, usizeTy), (.Variant ordDisc (.Tuple []), ordTy)]⌝ ∗ Pre_x xArgs))
        Post_x := by
  intro usizeTy ordTy xArgs
  have hwf_raw := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfa1).1
  have hwf_e := (Function.wf_locals_get hwf hfa2).1; have hwf_d := (Function.wf_locals_get hwf hft4).1
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_raw hlay_raw
  have hsz_u := ty_wf_layout_sized_validSize T env.prog usizeTy usz ual hwf_u hlay_u
  have hsz_d := ty_wf_layout_sized_validSize T env.prog (.Int discr_ty) dsz dal hwf_d hlay_d
  iapply (enter_3arg_aligned_ctx env TermPost func ret a0 a1 a2 b0 (.Ptr (.Raw .None)) usizeTy ordTy usizeTy (Target.ptrSize T) usz ordSz usz (Target.ptrAlign T) ual ordAl ual
    (.Ptr (thin_ptr.widen none)) (.Int deltaVal) (.Variant ordDisc (.Tuple [])) _ _ _ (Pre_x xArgs) hargs hret hstart hfret hfa0 hfa1 hfa2 hlay_raw hlay_u rfl hlay_u (fun _ => by iintro ⟨%h0, Hpx⟩; subst h0; isplitr; { ipureintro; rfl }; iexact Hpx))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 p2 id_ret id0 id1 id2 hprov_ret hprov0 hprov1 hprov2 ⟨hpos2, _, hinb2⟩ hsorted hperm0
  iintro ⟨#Hxop, Hpx, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, Htok2, Hp2, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr (.Raw .None)) p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_raw | exact hno_raw | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true usizeTy p1 (.Int deltaVal)) <;> (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a2 true ordTy p2 _) <;> (first | exact hbb0 | rfl | exact hfa2 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_e | exact hno_e | skip)
  inext; isplitl [Hp2]; { iexact Hp2 }; iintro Hp2
  iapply live_wp_goto <;> (first | exact hbb0 | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Int discr_ty) dsz dal [(ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact hlay_d | exact hsz_d | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist4.1, hdist4.2.1, hdist4.2.2.1, hdist4.2.2.2] at hm) | skip)
  inext; iintro %pt4 %id4 %locs1 %⟨hprov4, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok4 Hun4; dsimp only
  have hpl_eq : ({ ptr := ({ addr := p2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p2.widen none, aligned := true } := by cases p2; cases hprov2; rfl
  have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id2 .Stack p2.addr ordSz ordAl; rw [hpl_eq] at hst_inb; icases hst_inb $$ Htok2 with ⟨Htok2, #Hinb2_slot⟩
  have haddr_u : SpecInt.inBounds p2.addr .Unsigned (Target.ptrSize T) = true := by simpa [ThinPointer.widen] using @live_place_inbounds_of_stack T _ { ptr := p2.widen none, aligned := true } ordSz hpos2 hinb2
  have hend_u : SpecInt.inBounds (p2.addr + ordSz.bytes) .Unsigned (Target.ptrSize T) = true := hinb2
  iapply (live_wp_assign_intToInt_getDiscriminant_local_uninit hwide env TermPost _ _ _ _ up _ t4 a2 variants discr_ty disc ordSz ordAl pt4 p2 (.own 1) ordDisc (.Tuple [])) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_d | exact hwf_e | exact hrep | exact hsz_s | exact haddr_u | exact hend_u | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp2]; { iexact Hp2 }; isplitr; { iexact Hinb2_slot }; iintro Hpt4 Hp2 #_; dsimp only; rw [show (0 + 1 + 1 : Int) = 2 from rfl]
  iapply (live_wp_switch_int env TermPost _ _ (callers ++ [caller_fr]) _ up _ t4 discr_ty pt4 cases b_ub (.own 1) ordDisc) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_d | skip)
  inext; isplitl [Hpt4]; { iexact Hpt4 }; isplitr; { iempintro }; iintro Hpt4 _; dsimp only [StackFrame.jumpToBlock]; rw [hcases, Option.getD_some]
  have hstep_call : cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [⟨func, locs1, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_call, 0, ()⟩], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [⟨func, locs1, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_case, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
    iintro Hk; rcases hcase_goto with rfl | hbb_c
    · iexact Hk
    · iapply live_wp_goto <;> (first | exact hbb_c | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iexact Hk
  iapply hstep_call
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tp a0 p0 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b_call _ [(t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb_call | rfl | exact hftp | exact hfa0 | exact hlay_raw | exact hsz_raw | exact hwf_raw | exact hno_raw | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdistp.1, hdistp.2.1, hdistp.2.2.1, hdistp.2.2.2.1, hdistp.2.2.2.2] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %ptp %idp %locs2 %⟨hprovp, hsorted2, hperm2⟩ Htokp Hptp Hp0
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up tv a1 p1 usizeTy (.Int deltaVal) usz ual b_call _ [(tp, ptp), (t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb_call | rfl | exact hftv | exact hfa1 | exact hlay_u | exact hsz_u | exact hwf_u | exact hno_u | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdistv.1, hdistv.2.1, hdistv.2.2.1, hdistv.2.2.2.1, hdistv.2.2.2.2.1, hdistv.2.2.2.2.2] at hm) | (simp; done) | skip)
  isplitl [Hp1]; { iexact Hp1 }; iintro %ptv %idv %locs3 %⟨hprovv, hsorted3, hperm3⟩ Htokv Hptv Hp1; rw [show (0 + 1 + 1 + 1 + 1 : Int) = 4 from rfl]
  iapply (step_call_2arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs3 caller_ret_ptr ptp ptv ret_ptr nb ub b_call _ xopFn xopName xopPtr tp tv ret xc0 xc1 b_after b_dead bu b_after_stmts (.Ptr (.Raw .None)) usizeTy usizeTy (.Ptr (.Raw .None)) usizeTy (.Ptr (thin_ptr.widen none)) (.Int deltaVal) Pre_x Post_x) <;>
    (first | exact hbb_call | rfl | exact hftp | exact hftv | exact hfret | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_raw | exact hwf_u | exact hno_raw | exact hno_u | exact hXPtr | exact hXFrom | exact hXWf | exact hXLoc | exact hXConv | exact hXRet | exact hXArgs | exact hXA0 | exact hXA1 | exact checkAbiCompat_usize_self T | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact hbb_after | exact hba | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptp]; { iexact Hptp }; isplitl [Hptv]; { iexact Hptv }; isplitl [Hpx]; { iexact Hpx }; isplitr; { iexact Hxop }; iintro %rv Hpost Huntp' Huntv' Hpret
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up tv ptv usizeTy idv usz ual b_dead _ [(tp, ptp), (t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb_dead | rfl | exact hftv | exact hlay_u | exact hprovv | exact hsorted3 | exact hperm3 | skip)
  isplitl [Htokv]; { iexact Htokv }; isplitl [Huntv']; { iexact Huntv' }; iintro %locs4 %⟨hsorted4, hperm4⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up tp ptp (.Ptr (.Raw .None)) idp (Target.ptrSize T) (Target.ptrAlign T) b_dead _ [(t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb_dead | rfl | exact hftp | exact hlay_raw | exact hprovp | exact hsorted4 | exact hperm4 | skip)
  isplitl [Htokp]; { iexact Htokp }; isplitl [Huntp']; { iexact Huntp' }; iintro %locs5 %⟨hsorted5, hperm5⟩
  iapply live_wp_goto <;> (first | exact hbb_dead | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
  have hperm5_ret : List.Perm locs5.entries ((ret, ret_ptr) :: [(t4, pt4), (a0, p0), (a1, p1), (a2, p2)]) := hperm5.trans (by apply List.Perm.swap)
  iapply (step_ret_1arg_post hwide env TermPost tid caller_fr func callers up ret ret_ptr caller_ret_ptr nb ub usizeTy rv id_ret usz ual b_ret _ locs5 [(t4, pt4), (a0, p0), (a1, p1), (a2, p2)] Post_x hret hfret hlay_u hno_u hwf_u hprov_ret hsorted5 hperm5_ret _ hbb_ret rfl rfl)
  iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok4 Hpt4 Htok0 Hp0 Htok1 Hp1 Htok2 Hp2]
  · simp only [listSep]; isplitl [Htok4 Hpt4]
    · iapply (live_local_slot_res_of_pts env func t4 pt4 id4 dsz dal (.Int ordDisc) (.Int discr_ty) hft4 hlay_d hprov4); iframe Htok4 Hpt4
    isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr (thin_ptr.widen none)) (.Ptr (.Raw .None)) hfa0 hlay_raw hprov0); iframe Htok0 Hp0
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env func a1 p1 id1 usz ual (.Int deltaVal) usizeTy hfa1 hlay_u hprov1); iframe Htok1 Hp1
    isplitl [Htok2 Hp2]
    · iapply (live_local_slot_res_of_pts env func a2 p2 id2 ordSz ordAl (.Variant ordDisc (.Tuple [])) ordTy hfa2 rfl hprov2); iframe Htok2 Hp2
    iempintro
  · iexact Hpost

/-- `core::sync::atomic::atomic_add` on `Ordering::Relaxed` (`ordDisc = 0`, `arc mono #26`). -/
theorem live_fn_spec_atomicAdd_relaxed {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func xopFn : Function) (xopName : FnName) (ret a0 a1 a2 t4 tp tv xc0 xc1 : LocalName)
    (b0 b1 b_case b_call b_after b_dead b_ret b_ub : BbName) (bu : Option BbName) (b_after_stmts : List Statement) (cases : SpecMap Int BbName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz dsz usz : Size) (ordAl dal ual : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int) (Pre_x : SpecList (MrValue × Ty) → IProp GF) (Post_x : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2) (hdistp : tp ≠ ret ∧ tp ≠ a0 ∧ tp ≠ a1 ∧ tp ≠ a2 ∧ tp ≠ t4) (hdistv : tv ≠ ret ∧ tv ≠ a0 ∧ tv ≠ a1 ∧ tv ≠ a2 ∧ tv ≠ t4 ∧ tv ≠ tp)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Int discr_ty)) (hftp : func.locals.get tp = some (.Ptr (.Raw .None))) (hftv : func.locals.get tv = some (.Int (IntType.usizeTy T)))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized usz ual)) (hlay_d : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal))
    (hrep : discr_ty.canRepresent 0 = true) (hsz_s : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t4, .Assign (.Local t4) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local a2)))], .Switch (.Load (.Local t4)) cases b_ub, .Regular⟩)
    (hcases : cases.get 0 = some b_case) (hcase_goto : b_case = b_call ∨ func.blocks.get b_case = some ⟨[], .Goto b_call, .Regular⟩)
    (hbb_call : func.blocks.get b_call = some ⟨[.StorageLive tp, .Assign (.Local tp) (.Load (.Local a0)), .StorageLive tv, .Assign (.Local tv) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer xopName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tp), .InPlace (.Local tv)] (.Local ret) (some b_after) bu, .Regular⟩)
    (hbb_after : func.blocks.get b_after = some ⟨b_after_stmts, .Goto b_dead, .Regular⟩) (hba : b_after_stmts = [] ∨ b_after_stmts = [.Validate (.Local ret) false])
    (hbb_dead : func.blocks.get b_dead = some ⟨[.StorageDead tv, .StorageDead tp], .Goto b_ret, .Regular⟩) (hbb_ret : func.blocks.get b_ret = some ⟨[], .Return, .Regular⟩)
    (xopPtr : ThinPointer (BasicProvenance Unit))
    (hXPtr : env.fn_ptrs.get xopName = some xopPtr) (hXFrom : (env.fnFromPtr (.Ptr (xopPtr.widen none))).run = .ret (.ok xopFn))
    (hXWf : Function.Wf T xopFn env.prog) (hXLoc : xopFn.localsValidSize T = true) (hXConv : func.calling_convention = xopFn.calling_convention)
    (hXRet : xopFn.locals.get xopFn.ret = some (.Int (IntType.usizeTy T))) (hXArgs : xopFn.args = [xc0, xc1])
    (hXA0 : xopFn.locals.get xc0 = some (.Ptr (.Raw .None))) (hXA1 : xopFn.locals.get xc1 = some (.Int (IntType.usizeTy T))) :
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    live_fn_spec env TermPost xopFn Pre_x Post_x ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, usizeTy), (.Variant 0 (.Tuple []), ordTy)]⌝ ∗ Pre_x [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, usizeTy)]))
        Post_x :=
  live_fn_spec_atomicOp_branch hwide env TermPost func xopFn xopName ret a0 a1 a2 t4 tp tv xc0 xc1 b0 b1 b_case b_call b_after b_dead b_ret b_ub bu b_after_stmts cases variants discr_ty disc ordSz dsz usz ordAl dal ual thin_ptr deltaVal 0 Pre_x Post_x
    hwf hargs hret hstart hdist4 hdistp hdistv hfret hfa0 hfa1 hfa2 hft4 hftp hftv hno_e hlay_u hlay_d hrep hsz_s hbb0 hbb1 hcases hcase_goto hbb_call hbb_after hba hbb_dead hbb_ret xopPtr hXPtr hXFrom hXWf hXLoc hXConv hXRet hXArgs hXA0 hXA1

/-- `core::sync::atomic::atomic_sub` on `Ordering::Release` (`ordDisc = 1`, `arc mono #27`). -/
theorem live_fn_spec_atomicSub_release {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func xopFn : Function) (xopName : FnName) (ret a0 a1 a2 t4 tp tv xc0 xc1 : LocalName)
    (b0 b1 b_case b_call b_after b_dead b_ret b_ub : BbName) (bu : Option BbName) (b_after_stmts : List Statement) (cases : SpecMap Int BbName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz dsz usz : Size) (ordAl dal ual : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int) (Pre_x : SpecList (MrValue × Ty) → IProp GF) (Post_x : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2) (hdistp : tp ≠ ret ∧ tp ≠ a0 ∧ tp ≠ a1 ∧ tp ≠ a2 ∧ tp ≠ t4) (hdistv : tv ≠ ret ∧ tv ≠ a0 ∧ tv ≠ a1 ∧ tv ≠ a2 ∧ tv ≠ t4 ∧ tv ≠ tp)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Int discr_ty)) (hftp : func.locals.get tp = some (.Ptr (.Raw .None))) (hftv : func.locals.get tv = some (.Int (IntType.usizeTy T)))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized usz ual)) (hlay_d : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal))
    (hrep : discr_ty.canRepresent 1 = true) (hsz_s : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t4, .Assign (.Local t4) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local a2)))], .Switch (.Load (.Local t4)) cases b_ub, .Regular⟩)
    (hcases : cases.get 1 = some b_case) (hcase_goto : b_case = b_call ∨ func.blocks.get b_case = some ⟨[], .Goto b_call, .Regular⟩)
    (hbb_call : func.blocks.get b_call = some ⟨[.StorageLive tp, .Assign (.Local tp) (.Load (.Local a0)), .StorageLive tv, .Assign (.Local tv) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer xopName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tp), .InPlace (.Local tv)] (.Local ret) (some b_after) bu, .Regular⟩)
    (hbb_after : func.blocks.get b_after = some ⟨b_after_stmts, .Goto b_dead, .Regular⟩) (hba : b_after_stmts = [] ∨ b_after_stmts = [.Validate (.Local ret) false])
    (hbb_dead : func.blocks.get b_dead = some ⟨[.StorageDead tv, .StorageDead tp], .Goto b_ret, .Regular⟩) (hbb_ret : func.blocks.get b_ret = some ⟨[], .Return, .Regular⟩)
    (xopPtr : ThinPointer (BasicProvenance Unit))
    (hXPtr : env.fn_ptrs.get xopName = some xopPtr) (hXFrom : (env.fnFromPtr (.Ptr (xopPtr.widen none))).run = .ret (.ok xopFn))
    (hXWf : Function.Wf T xopFn env.prog) (hXLoc : xopFn.localsValidSize T = true) (hXConv : func.calling_convention = xopFn.calling_convention)
    (hXRet : xopFn.locals.get xopFn.ret = some (.Int (IntType.usizeTy T))) (hXArgs : xopFn.args = [xc0, xc1])
    (hXA0 : xopFn.locals.get xc0 = some (.Ptr (.Raw .None))) (hXA1 : xopFn.locals.get xc1 = some (.Int (IntType.usizeTy T))) :
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    live_fn_spec env TermPost xopFn Pre_x Post_x ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, usizeTy), (.Variant 1 (.Tuple []), ordTy)]⌝ ∗ Pre_x [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, usizeTy)]))
        Post_x :=
  live_fn_spec_atomicOp_branch hwide env TermPost func xopFn xopName ret a0 a1 a2 t4 tp tv xc0 xc1 b0 b1 b_case b_call b_after b_dead b_ret b_ub bu b_after_stmts cases variants discr_ty disc ordSz dsz usz ordAl dal ual thin_ptr deltaVal 1 Pre_x Post_x
    hwf hargs hret hstart hdist4 hdistp hdistv hfret hfa0 hfa1 hfa2 hft4 hftp hftv hno_e hlay_u hlay_d hrep hsz_s hbb0 hbb1 hcases hcase_goto hbb_call hbb_after hba hbb_dead hbb_ret xopPtr hXPtr hXFrom hXWf hXLoc hXConv hXRet hXArgs hXA0 hXA1

/-- `AtomicUsize::{fetch_add, fetch_sub}` (`arc FN[20], mono #17`, `bbs=7`): projects `&AtomicUsize`, calls `as_ptr`,
    then delegates to `atomic_add`/`atomic_sub` with `D_as ∗ D_rest ⊢ Pre_op [...]`. -/
theorem live_fn_spec_atomicUsize_fetchOp {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn opFn : Function) (asPtrName opName : FnName) (ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee : PointeeInfo) (atomTy : Ty) (sz usz : Size) (al ual : Align)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz : Size) (ordAl : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (deltaVal ordDisc : Int)
    (E : CoPset) (D_as D_rest : IProp GF) (Pre_op : SpecList (MrValue × Ty) → IProp GF) (Post_op : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2)
    (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ a2 ∧ t5 ≠ t4)
    (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ a1 ∧ t6 ≠ a2 ∧ t6 ≠ t4 ∧ t6 ≠ t5)
    (hdist7 : t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ a1 ∧ t7 ≠ a2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T))) (hft7 : func.locals.get t7 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true)
    (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_atom : atomTy.layout? T = some (.Sized sz al))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized usz ual))
    (hcompat_ord : checkAbiCompatibility (.Enum variants discr_ty disc ordSz ordAl) (.Enum variants discr_ty disc ordSz ordAl) = .ret true)
    (hvs : D_as ⊢ |={⊤, E}=> ∃ dq : DFrac, ptr_inbounds_alive T thin_ptr sz.bytes dq ∗ (ptr_inbounds_alive T thin_ptr sz.bytes dq ={E, ⊤}=∗ D_as))
    (hlink : D_as ∗ D_rest ⊢ Pre_op [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, .Int (IntType.usizeTy T)), (.Variant ordDisc (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)])
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true,
        .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local a0)) atomTy) (.Ref .Immutable atom_pointee))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1)), .StorageLive t7, .Assign (.Local t7) (.Load (.Local a2))],
      .Call (.Constant (.FnPointer opName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6), .InPlace (.Local t7)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .StorageDead t6, .StorageDead t4], .Return, .Regular⟩)
    (asPtrPtr opPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hApFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention)
    (hApRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hOpPtr : env.fn_ptrs.get opName = some opPtr) (hOpFrom : (env.fnFromPtr (.Ptr (opPtr.widen none))).run = .ret (.ok opFn))
    (hOpWf : Function.Wf T opFn env.prog) (hOpLoc : opFn.localsValidSize T = true) (hOpConv : func.calling_convention = opFn.calling_convention)
    (hOpRet : opFn.locals.get opFn.ret = some (.Int (IntType.usizeTy T))) (hOpArgs : opFn.args = [op0, op1, op2])
    (hOpA0 : opFn.locals.get op0 = some (.Ptr (.Raw .None))) (hOpA1 : opFn.locals.get op1 = some (.Int (IntType.usizeTy T)))
    (hOpA2 : opFn.locals.get op2 = some (.Enum variants discr_ty disc ordSz ordAl)) :
    let atomRefTy := Ty.Ptr (.Ref .Immutable atom_pointee);
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    let pVal : MrValue := .Ptr (thin_ptr.widen none);
    (live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(pVal, atomRefTy)]⌝ ∗ D_as)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D_as)) ∗
      live_fn_spec env TermPost opFn Pre_op Post_op) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(pVal, atomRefTy), (.Int deltaVal, usizeTy), (.Variant ordDisc (.Tuple []), ordTy)]⌝ ∗ D_as ∗ D_rest))
        Post_op := by
  intro atomRefTy usizeTy ordTy pVal
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfa1).1
  have hwf_e := (Function.wf_locals_get hwf hfa2).1; have hwf_raw := (Function.wf_locals_get hwf hft4).1
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hmk_at : (PtrType.Ref .Immutable atom_pointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_at]
  have hlay_a : atomRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by dsimp only [atomRefTy]; unfold Ty.layout?; rw [hmk_at]; rfl
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_raw hlay_raw
  have hsz_a := ty_wf_layout_sized_validSize T env.prog atomRefTy _ _ hwf_a hlay_a
  have hsz_u := ty_wf_layout_sized_validSize T env.prog usizeTy usz ual hwf_u hlay_u
  have hsz_in : env.computeSize atom_pointee.layout (thin_ptr.widen none).metadata = .ret sz := by rw [hlay_at]; rfl
  have hcompat_a : checkAbiCompatibility atomRefTy atomRefTy = .ret true := by
    dsimp only [atomRefTy]; rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hlay_at]; rfl
  iapply (enter_3arg_aligned_ctx env TermPost func ret a0 a1 a2 b0 atomRefTy usizeTy ordTy usizeTy (Target.ptrSize T) usz ordSz usz (Target.ptrAlign T) ual ordAl ual
    pVal (.Int deltaVal) (.Variant ordDisc (.Tuple [])) _ _ _ iprop(D_as ∗ D_rest) hargs hret hstart hfret hfa0 hfa1 hfa2 hlay_a hlay_u rfl hlay_u (fun _ => by iintro ⟨%h0, HD⟩; subst h0; isplitr; { ipureintro; rfl }; iexact HD))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 p2 id_ret id0 id1 id2 hprov_ret hprov0 hprov1 hprov2 _ hsorted hperm0
  iintro ⟨⟨#HasPtr, #Hop⟩, ⟨HDas, HDrest⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, Htok2, Hp2, HdstU, Hcont⟩
  have hd_at : D_as ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang pVal atomRefTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_as }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env (thin_ptr.widen none) (.Ref .Immutable atom_pointee) atom_pointee sz D_as D_as rfl hsz_in hvs
  have hd_at_pre : iprop(⌜[(pVal, atomRefTy)] = [(pVal, atomRefTy)]⌝ ∗ D_as) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang pVal atomRefTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜[(pVal, atomRefTy)] = [(pVal, atomRefTy)]⌝ ∗ D_as) }} := by
    iintro ⟨_, HD0⟩; ihave Hw := hd_at $$ HD0; iapply IrisITree.wpi_wand $$ Hw; iintro %_ HD1; isplitr; { ipureintro; rfl }; iexact HD1
  iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ a0 true atomRefTy p0 pVal D_as) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hd_at | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [HDas]; { iexact HDas }; iintro Hp0 HDas; dsimp only
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true usizeTy p1 (.Int deltaVal)) <;>
    (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a2 true ordTy p2 _) <;>
    (first | exact hbb0 | rfl | exact hfa2 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_e | exact hno_e | skip)
  inext; isplitl [Hp2]; { iexact Hp2 }; iintro Hp2
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw | exact hsz_raw | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist4.1, hdist4.2.1, hdist4.2.2.1, hdist4.2.2.2] at hm) | skip)
  inext; iintro %pt4 %id4 %locs1 %⟨hprov4, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok4 Hun4; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t5 atomRefTy (Target.ptrSize T) (Target.ptrAlign T) [(t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hlay_a | exact hsz_a | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist5.1, hdist5.2.1, hdist5.2.2.1, hdist5.2.2.2.1, hdist5.2.2.2.2] at hm) | skip)
  inext; iintro %pt5 %id5 %locs2 %⟨hprov5, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok5 Hun5; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 + 1 : Int) = 5 from rfl]
  iapply (live_wp_assign_addrOf_deref_ref_vs_local_uninit hwide env TermPost _ _ _ _ up _ t5 a0 atom_pointee atomTy sz al pt5 p0 (thin_ptr.widen none) (.own 1) E D_as) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_a | rfl | exact hlay_at | exact hlay_atom | exact hvs | skip)
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HDas]; { iexact HDas }; iintro Hpt5 Hp0 HDas; dsimp only
  iapply (step_call_1arg_pre_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt5 pt4 nb ub b0 _ asPtrFn asPtrName asPtrPtr t5 t4 ap0 b5 b1 (some bu1) b5_stmts atomRefTy (.Ptr (.Raw .None)) atomRefTy pVal
    (fun args => iprop(⌜args = [(pVal, atomRefTy)]⌝ ∗ D_as)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D_as))) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hft4 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_a | exact hwf_raw | exact hno_raw | exact hApPtr | exact hApFrom | exact hApWf | exact hApLoc | exact hApConv | exact hApRet | exact hApArgs | exact hApA0 | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact hcompat_a | exact hd_at_pre | exact hbb5 | exact hb5 | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitl [HDas]; { isplitr; { ipureintro; rfl }; iexact HDas }; isplitr; { iexact HasPtr }; iintro %rv1 ⟨%hrv1, HDas⟩ Hun5' Hpt4; subst rv1
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 atomRefTy id5 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb1 | rfl | exact hft5 | exact hlay_a | exact hprov5 | exact hsorted2 | exact hperm2 | skip)
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5']; { iexact Hun5' }; iintro %locs3 %⟨hsorted3, hperm3⟩
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 a1 p1 usizeTy (.Int deltaVal) usz ual b1 _ [(t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb1 | rfl | exact hft6 | exact hfa1 | exact hlay_u | exact hsz_u | exact hwf_u | exact hno_u | exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist6.1, hdist6.2.1, hdist6.2.2.1, hdist6.2.2.2.1, hdist6.2.2.2.2.1] at hm) | (simp; done) | skip)
  isplitl [Hp1]; { iexact Hp1 }; iintro %pt6 %id6 %locs4 %⟨hprov6, hsorted4, hperm4⟩ Htok6 Hpt6 Hp1
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t7 a2 p2 ordTy (.Variant ordDisc (.Tuple [])) ordSz ordAl b1 _ [(t6, pt6), (t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb1 | rfl | exact hft7 | exact hfa2 | rfl | exact hsz_e | exact (by exact ty_wf_layout_sized_validSize T env.prog ordTy ordSz ordAl hwf_e rfl) | exact hwf_e | exact hno_e | exact hsorted4 | exact hperm4 | (intro _ hm; simp [hdist7.1, hdist7.2.1, hdist7.2.2.1, hdist7.2.2.2.1, hdist7.2.2.2.2.1, hdist7.2.2.2.2.2] at hm) | (simp; done) | skip)
  isplitl [Hp2]; { iexact Hp2 }; iintro %pt7 %id7 %locs5 %⟨hprov7, hsorted5, hperm5⟩ Htok7 Hpt7 Hp2; rw [show (0 + 1 + 1 + 1 + 1 + 1 : Int) = 5 from rfl]
  ihave Hpre_op := hlink $$ [HDas HDrest]; · iframe HDas HDrest
  iapply (step_call_3arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs5 caller_ret_ptr pt4 pt6 pt7 ret_ptr nb ub b1 _ opFn opName opPtr t4 t6 t7 ret op0 op1 op2 b6 b3 (some bu2) b6_stmts (.Ptr (.Raw .None)) usizeTy ordTy usizeTy (.Ptr (.Raw .None)) usizeTy ordTy pVal (.Int deltaVal) (.Variant ordDisc (.Tuple [])) Pre_op Post_op) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact hft6 | exact hft7 | exact hfret | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact hwf_u | exact hwf_e | exact hno_raw | exact hno_u | exact hno_e | exact hOpPtr | exact hOpFrom | exact hOpWf | exact hOpLoc | exact hOpConv | exact hOpRet | exact hOpArgs | exact hOpA0 | exact hOpA1 | exact hOpA2 | exact checkAbiCompat_usize_self T | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact hcompat_ord | exact hbb6 | exact hb6 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt4]; { iexact Hpt4 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitl [Hpt7]; { iexact Hpt7 }; isplitl [Hpre_op]; { iexact Hpre_op }; isplitr; { iexact Hop }; iintro %rv2 Hpost Hunt4' Hunt6' Hunt7' Hpret
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t7 pt7 ordTy id7 ordSz ordAl b3 _ [(t6, pt6), (t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb3 | rfl | exact hft7 | rfl | exact hprov7 | exact hsorted5 | exact hperm5 | skip)
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hunt7']; { iexact Hunt7' }; iintro %locs6 %⟨hsorted6, hperm6⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 usizeTy id6 usz ual b3 _ [(t4, pt4), (ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb3 | rfl | exact hft6 | exact hlay_u | exact hprov6 | exact hsorted6 | exact hperm6 | skip)
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hunt6']; { iexact Hunt6' }; iintro %locs7 %⟨hsorted7, hperm7⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) id4 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(ret, ret_ptr), (a0, p0), (a1, p1), (a2, p2)]) <;>
    (first | exact hbb3 | rfl | exact hft4 | exact hlay_raw | exact hprov4 | exact hsorted7 | exact hperm7 | skip)
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hunt4']; { iexact Hunt4' }; iintro %locs8 %⟨hsorted8, hperm8⟩
  iapply (step_ret_1arg_post hwide env TermPost tid caller_fr func callers up ret ret_ptr caller_ret_ptr nb ub usizeTy rv2 id_ret usz ual b3 _ locs8 [(a0, p0), (a1, p1), (a2, p2)] Post_op hret hfret hlay_u hno_u hwf_u hprov_ret hsorted8 hperm8 _ hbb3 rfl rfl)
  iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok0 Hp0 Htok1 Hp1 Htok2 Hp2]
  · simp only [listSep]; isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) pVal atomRefTy hfa0 hlay_a hprov0); iframe Htok0 Hp0
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env func a1 p1 id1 usz ual (.Int deltaVal) usizeTy hfa1 hlay_u hprov1); iframe Htok1 Hp1
    isplitl [Htok2 Hp2]
    · iapply (live_local_slot_res_of_pts env func a2 p2 id2 ordSz ordAl (.Variant ordDisc (.Tuple [])) ordTy hfa2 rfl hprov2); iframe Htok2 Hp2
    iempintro
  · iexact Hpost

private theorem live_fn_spec_wand_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre1 Pre2 : SpecList (MrValue × Ty) → IProp GF) (Post1 Post2 : MrValue → IProp GF)
    (hpre : ∀ args, Pre2 args ⊢ Pre1 args) (hpost : ∀ rv, Post1 rv ⊢ Post2 rv) :
    live_fn_spec env TermPost func Pre1 Post1 ⊢ live_fn_spec env TermPost func Pre2 Post2 := by
  iintro #H
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty Hmeta Hpre2 Hret Hargs HdstU Hcont
  iapply H $$ Hmeta [Hpre2] Hret Hargs HdstU [Hcont]
  · iapply hpre; iexact Hpre2
  · iintro %rv %th' %hj Hp1 Hpt; iapply Hcont $$ %rv %th' %hj [Hp1] Hpt; iapply hpost; iexact Hp1

/-- Direct `live_place_pts ∗ live_place_inbounds` corollary of `live_fn_spec_atomicUsize_fetchOp`. -/
theorem live_fn_spec_atomicUsize_fetchOp_direct {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn opFn : Function) (asPtrName opName : FnName) (ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee : PointeeInfo) (atomTy : Ty) (sz usz : Size) (al ual : Align)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz : Size) (ordAl : Align)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (oldVal : MrValue) (deltaVal ordDisc : Int)
    (Pre_op : SpecList (MrValue × Ty) → IProp GF) (Post_op : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2)
    (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ a2 ∧ t5 ≠ t4)
    (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ a1 ∧ t6 ≠ a2 ∧ t6 ≠ t4 ∧ t6 ≠ t5)
    (hdist7 : t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ a1 ∧ t7 ≠ a2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Ref .Immutable atom_pointee))) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T))) (hft7 : func.locals.get t7 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_atom : atomTy.layout? T = some (.Sized sz al)) (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized usz ual))
    (hcompat_ord : checkAbiCompatibility (.Enum variants discr_ty disc ordSz ordAl) (.Enum variants discr_ty disc ordSz ordAl) = .ret true)
    (hlink : iprop(live_place_pts T env { ptr := thin_ptr.widen none, aligned := true } dq oldVal atomTy ∗ live_place_inbounds T { ptr := thin_ptr.widen none, aligned := true } sz) ⊢
      Pre_op [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int deltaVal, .Int (IntType.usizeTy T)), (.Variant ordDisc (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)])
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local a0)) atomTy) (.Ref .Immutable atom_pointee))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1)), .StorageLive t7, .Assign (.Local t7) (.Load (.Local a2))],
      .Call (.Constant (.FnPointer opName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6), .InPlace (.Local t7)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .StorageDead t6, .StorageDead t4], .Return, .Regular⟩) (asPtrPtr opPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hApFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn)) (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention) (hApRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hOpPtr : env.fn_ptrs.get opName = some opPtr) (hOpFrom : (env.fnFromPtr (.Ptr (opPtr.widen none))).run = .ret (.ok opFn)) (hOpWf : Function.Wf T opFn env.prog) (hOpLoc : opFn.localsValidSize T = true) (hOpConv : func.calling_convention = opFn.calling_convention) (hOpRet : opFn.locals.get opFn.ret = some (.Int (IntType.usizeTy T))) (hOpArgs : opFn.args = [op0, op1, op2]) (hOpA0 : opFn.locals.get op0 = some (.Ptr (.Raw .None))) (hOpA1 : opFn.locals.get op1 = some (.Int (IntType.usizeTy T))) (hOpA2 : opFn.locals.get op2 = some (.Enum variants discr_ty disc ordSz ordAl)) :
    let pl : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
    let D_dir : IProp GF := iprop(live_place_pts T env pl dq oldVal atomTy ∗ live_place_inbounds T pl sz);
    let atomRefTy := Ty.Ptr (.Ref .Immutable atom_pointee);
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    (live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), atomRefTy)]⌝ ∗ D_dir)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗ D_dir)) ∗
      live_fn_spec env TermPost opFn Pre_op Post_op) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), atomRefTy), (.Int deltaVal, usizeTy), (.Variant ordDisc (.Tuple []), ordTy)]⌝ ∗ D_dir))
        Post_op := by
  intro pl D_dir atomRefTy usizeTy ordTy
  iintro Hfns
  ihave Hspec := live_fn_spec_atomicUsize_fetchOp hwide env TermPost func asPtrFn opFn asPtrName opName ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee atomTy sz usz al ual variants discr_ty disc ordSz ordAl thin_ptr deltaVal ordDisc ⊤ D_dir iprop(emp) Pre_op Post_op
    hwf hargs hret hstart hdist4 hdist5 hdist6 hdist7 hfret hfa0 hfa1 hfa2 hft4 hft5 hft6 hft7 hno_e hlay_at hlay_atom hlay_u hcompat_ord
    (live_place_inbounds_vs_direct env pl dq oldVal atomTy sz al hlay_atom) (by iintro ⟨H, _⟩; iapply hlink $$ H)
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 asPtrPtr opPtr hApPtr hApFrom hApWf hApLoc hApConv hApRet hApArgs hApA0 hOpPtr hOpFrom hOpWf hOpLoc hOpConv hOpRet hOpArgs hOpA0 hOpA1 hOpA2 $$ Hfns
  iapply (live_fn_spec_wand_ctx env TermPost func
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), atomRefTy), (.Int deltaVal, usizeTy), (.Variant ordDisc (.Tuple []), ordTy)]⌝ ∗ D_dir ∗ emp))
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), atomRefTy), (.Int deltaVal, usizeTy), (.Variant ordDisc (.Tuple []), ordTy)]⌝ ∗ D_dir))
    Post_op Post_op
    (fun args => by iintro ⟨%ha, HD⟩; isplitr; { ipureintro; exact ha }; isplitl [HD]; { iexact HD }; iempintro)
    (fun rv => by iintro H; iexact H))
  iexact Hspec

/-- `CellAndArc` (`Arc::clone`): `AtomicUsize::fetch_add(1, Ordering::Relaxed)` (`ordDisc = 0`, `deltaVal = 1`),
    consuming `arcHandle ... q v P ∗ arcCredit γ 1` and returning `oldCount` with two half-handles `arcHandle ... q.half v P`. -/
theorem live_fn_spec_atomicUsize_fetchAdd_arcClone {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T)
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn addFn : Function) (asPtrName addName : FnName) (ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee : PointeeInfo) (atomTy : Ty) (sz : Size) (al : Align)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz : Size) (ordAl : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2) (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ a2 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ a1 ∧ t6 ≠ a2 ∧ t6 ≠ t4 ∧ t6 ≠ t5) (hdist7 : t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ a1 ∧ t7 ≠ a2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Ref .Immutable atom_pointee))) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T))) (hft7 : func.locals.get t7 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_atom : atomTy.layout? T = some (.Sized sz al))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hcompat_ord : checkAbiCompatibility (.Enum variants discr_ty disc ordSz ordAl) (.Enum variants discr_ty disc ordSz ordAl) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local a0)) atomTy) (.Ref .Immutable atom_pointee))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1)), .StorageLive t7, .Assign (.Local t7) (.Load (.Local a2))],
      .Call (.Constant (.FnPointer addName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6), .InPlace (.Local t7)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .StorageDead t6, .StorageDead t4], .Return, .Regular⟩) (asPtrPtr opPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hApFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn)) (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention) (hApRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hOpPtr : env.fn_ptrs.get addName = some opPtr) (hOpFrom : (env.fnFromPtr (.Ptr (opPtr.widen none))).run = .ret (.ok addFn)) (hOpWf : Function.Wf T addFn env.prog) (hOpLoc : addFn.localsValidSize T = true) (hOpConv : func.calling_convention = addFn.calling_convention) (hOpRet : addFn.locals.get addFn.ret = some (.Int (IntType.usizeTy T))) (hOpArgs : addFn.args = [op0, op1, op2]) (hOpA0 : addFn.locals.get op0 = some (.Ptr (.Raw .None))) (hOpA1 : addFn.locals.get op1 = some (.Int (IntType.usizeTy T))) (hOpA2 : addFn.locals.get op2 = some (.Enum variants discr_ty disc ordSz ordAl)) :
    let atomRefTy := Ty.Ptr (.Ref .Immutable atom_pointee);
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    let pVal : MrValue := .Ptr ((L.countPtr ptr).widen none);
    let D_arc := arcHandle N env ptr L id cap γ q v P;
    let Post_clone : MrValue → IProp GF := fun rv => iprop(∃ oldCount : Nat,
      ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
      arcHandle N env ptr L id cap γ q.half v P ∗ arcHandle N env ptr L id cap γ q.half v P);
    (live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(pVal, atomRefTy)]⌝ ∗ D_arc)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D_arc)) ∗
      live_fn_spec env TermPost addFn (fun args => iprop(⌜args = [(pVal, .Ptr (.Raw .None)), (.Int 1, usizeTy), (.Variant 0 (.Tuple []), ordTy)]⌝ ∗ D_arc ∗ arcCredit γ 1)) Post_clone) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(pVal, atomRefTy), (.Int 1, usizeTy), (.Variant 0 (.Tuple []), ordTy)]⌝ ∗ D_arc ∗ arcCredit γ 1))
        Post_clone :=
  live_fn_spec_atomicUsize_fetchOp hwide env TermPost func asPtrFn addFn asPtrName addName ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee atomTy sz sz al al variants discr_ty disc ordSz ordAl (L.countPtr ptr) 1 0 (⊤ \ ↑N) (arcHandle N env ptr L id cap γ q v P) (arcCredit γ 1)
    (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 0 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1))
    _ hwf hargs hret hstart hdist4 hdist5 hdist6 hdist7 hfret hfa0 hfa1 hfa2 hft4 hft5 hft6 hft7 hno_e hlay_at hlay_atom hlay_u hcompat_ord
    (arcHandle_count_inbounds_vs N env ptr L id cap γ q v P sz al hlay_u hfit)
    (by iintro ⟨Ha, Hc⟩; isplitr; { ipureintro; rfl }; iframe Ha Hc)
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 asPtrPtr opPtr hApPtr hApFrom hApWf hApLoc hApConv hApRet hApArgs hApA0 hOpPtr hOpFrom hOpWf hOpLoc hOpConv hOpRet hOpArgs hOpA0 hOpA1 hOpA2

/-- `CellAndArc` (`Arc::drop`): `AtomicUsize::fetch_sub(1, Ordering::Release)` (`ordDisc = 1`, `deltaVal = 1`),
    consuming `arcHandle ... q v P` and returning either `arcCredit γ 1` (`prev > 1`) or full deallocation ownership (`prev = 1`). -/
theorem live_fn_spec_atomicUsize_fetchSub_arcDrop {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T)
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn subFn : Function) (asPtrName subName : FnName) (ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 : BbName) (b5_stmts b6_stmts : List Statement)
    (atom_pointee : PointeeInfo) (atomTy : Ty) (sz : Size) (al : Align)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz : Size) (ordAl : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2) (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ a2 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ a1 ∧ t6 ≠ a2 ∧ t6 ≠ t4 ∧ t6 ≠ t5) (hdist7 : t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ a1 ∧ t7 ≠ a2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Ref .Immutable atom_pointee))) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T))) (hft7 : func.locals.get t7 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_atom : atomTy.layout? T = some (.Sized sz al))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hcompat_ord : checkAbiCompatibility (.Enum variants discr_ty disc ordSz ordAl) (.Enum variants discr_ty disc ordSz ordAl) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local a0)) atomTy) (.Ref .Immutable atom_pointee))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1)), .StorageLive t7, .Assign (.Local t7) (.Load (.Local a2))],
      .Call (.Constant (.FnPointer subName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6), .InPlace (.Local t7)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .StorageDead t6, .StorageDead t4], .Return, .Regular⟩) (asPtrPtr opPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hApFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn)) (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention) (hApRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (.Ptr (.Ref .Immutable atom_pointee)))
    (hOpPtr : env.fn_ptrs.get subName = some opPtr) (hOpFrom : (env.fnFromPtr (.Ptr (opPtr.widen none))).run = .ret (.ok subFn)) (hOpWf : Function.Wf T subFn env.prog) (hOpLoc : subFn.localsValidSize T = true) (hOpConv : func.calling_convention = subFn.calling_convention) (hOpRet : subFn.locals.get subFn.ret = some (.Int (IntType.usizeTy T))) (hOpArgs : subFn.args = [op0, op1, op2]) (hOpA0 : subFn.locals.get op0 = some (.Ptr (.Raw .None))) (hOpA1 : subFn.locals.get op1 = some (.Int (IntType.usizeTy T))) (hOpA2 : subFn.locals.get op2 = some (.Enum variants discr_ty disc ordSz ordAl)) :
    let atomRefTy := Ty.Ptr (.Ref .Immutable atom_pointee);
    let usizeTy := Ty.Int (IntType.usizeTy T);
    let ordTy := Ty.Enum variants discr_ty disc ordSz ordAl;
    let pVal : MrValue := .Ptr ((L.countPtr ptr).widen none);
    let D_arc := arcHandle N env ptr L id cap γ q v P;
    let Post_drop : MrValue → IProp GF := fun rv => iprop(∃ prev : Nat,
      ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
      if prev = 1 then
        stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
        live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗ ▷ P v
      else arcCredit γ 1);
    (live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(pVal, atomRefTy)]⌝ ∗ D_arc)) (fun rv => iprop(⌜rv = pVal⌝ ∗ D_arc)) ∗
      live_fn_spec env TermPost subFn (fun args => iprop(⌜args = [(pVal, .Ptr (.Raw .None)), (.Int 1, usizeTy), (.Variant 1 (.Tuple []), ordTy)]⌝ ∗ D_arc)) Post_drop) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(pVal, atomRefTy), (.Int 1, usizeTy), (.Variant 1 (.Tuple []), ordTy)]⌝ ∗ D_arc))
        Post_drop := by
  intro atomRefTy usizeTy ordTy pVal D_arc Post_drop
  iintro Hfns
  ihave Hspec := live_fn_spec_atomicUsize_fetchOp hwide env TermPost func asPtrFn subFn asPtrName subName ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee atomTy sz sz al al variants discr_ty disc ordSz ordAl (L.countPtr ptr) 1 1 (⊤ \ ↑N) D_arc iprop(emp)
    (fun args => iprop(⌜args = [(pVal, .Ptr (.Raw .None)), (.Int 1, usizeTy), (.Variant 1 (.Tuple []), ordTy)]⌝ ∗ D_arc))
    Post_drop hwf hargs hret hstart hdist4 hdist5 hdist6 hdist7 hfret hfa0 hfa1 hfa2 hft4 hft5 hft6 hft7 hno_e hlay_at hlay_atom hlay_u hcompat_ord
    (arcHandle_count_inbounds_vs N env ptr L id cap γ q v P sz al hlay_u hfit) (by iintro ⟨Ha, _⟩; isplitr; { ipureintro; rfl }; iexact Ha)
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 asPtrPtr opPtr hApPtr hApFrom hApWf hApLoc hApConv hApRet hApArgs hApA0 hOpPtr hOpFrom hOpWf hOpLoc hOpConv hOpRet hOpArgs hOpA0 hOpA1 hOpA2 $$ Hfns
  iapply (live_fn_spec_wand_ctx env TermPost func
    (fun args => iprop(⌜args = [(pVal, atomRefTy), (.Int 1, usizeTy), (.Variant 1 (.Tuple []), ordTy)]⌝ ∗ D_arc ∗ emp))
    (fun args => iprop(⌜args = [(pVal, atomRefTy), (.Int 1, usizeTy), (.Variant 1 (.Tuple []), ordTy)]⌝ ∗ D_arc))
    Post_drop Post_drop
    (fun args => by iintro ⟨%ha, Ha⟩; isplitr; { ipureintro; exact ha }; isplitl [Ha]; { iexact Ha }; iempintro)
    (fun rv => by iintro H; iexact H))
  iexact Hspec

end AtomicFenceAndFetchShims

section MyArcCasLoopSpecs

private theorem usize_canRepresent_mono_nat_atom {T : Type} [Target T] {m cap : Nat}
    (hcap : (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true) (hm : m ≤ cap) :
    (IntType.usizeTy T).canRepresent (Int.ofNat m) = true := by
  rw [canRepresent_iff_bounds] at hcap ⊢
  obtain ⟨hpos, _, hlt⟩ := hcap
  have hle_int : Int.ofNat m ≤ Int.ofNat cap := Int.ofNat_le.mpr hm
  refine ⟨hpos, ?_, by omega⟩
  simp [IntType.usizeTy, intTypeBounds]

private theorem arcInv_close_live_atom {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (γ : GName) (P : MrValue → IProp GF)
    (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue)
    (hrep : (IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true)
    (hq : match q_vault? with | none => q_live = 1 | some qv => q_live + qv = 1) :
    (▷ arcInvBody env ptr L id γ P ={⊤ \ ↑N, ⊤}=∗ True) ∗
    arcAuthPos γ n q_live ∗ arcCredit γ n.val ∗ arcValAgree γ v ∗
    live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) ∗
    stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
    ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
      ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
    (match q_vault? with | none => emp | some qv => live_place_pts T env (L.dataPlace ptr) (.own qv) v L.dataTy) ∗
    ▷ P v ⊢@{IProp GF} |={⊤ \ ↑N, ⊤}=> True := by
  iintro ⟨Hclose, Hauth, Hcred, #Hval, Hcnt, Hslot, Hmeta, Hpad, Hvault, HP⟩
  have hbody_back : iprop(arcInvLiveCore env ptr L id γ n q_live q_vault? v ∗ P v) ⊢@{IProp GF} arcInvBody env ptr L id γ P := by
    unfold arcInvBody; iintro H; ileft; iexists n, q_live, q_vault?, v; iexact H
  iapply Hclose; iapply (BI.later_mono hbody_back); iapply BI.later_sep.mpr; isplitr [HP]
  · iapply BI.later_intro; unfold arcInvLiveCore; isplitr; { ipureintro; exact ⟨hrep, hq⟩ }
    isplitl [Hauth]; { iexact Hauth }; isplitl [Hcred]; { iexact Hcred }; isplitr; { iexact Hval }
    isplitl [Hcnt]; { iexact Hcnt }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
    isplitl [Hpad]; { iexact Hpad }; cases q_vault? <;> iexact Hvault
  · iexact HP

private theorem arcInv_open_live_atom {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (P : MrValue → IProp GF) :
    arcInv N env ptr L id cap γ P ∗ arcFrag γ q ⊢@{IProp GF}
      |={⊤, ⊤ \ ↑N}=> ∃ (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v_inv : MrValue),
        ⌜ptr.provenance = some (id, ()) ∧ L.innerTy.Wf T env.prog ∧
          (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
            fal.isAligned (ptr.addr + f.1.bytes) = true) ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true ∧
          (match q_vault? with | none => q_live = 1 | some qv => q_live + qv = 1)⌝ ∗
        arcCapMax γ cap ∗ arcAuthPos γ n q_live ∗ arcCredit γ n.val ∗ arcValAgree γ v_inv ∗
        live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) ∗
        stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
        place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
        ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
        (match q_vault? with | none => emp | some qv => live_place_pts T env (L.dataPlace ptr) (.own qv) v_inv L.dataTy) ∗
        ▷ P v_inv ∗ arcFrag γ q ∗ (▷ arcInvBody env ptr L id γ P ={⊤ \ ↑N, ⊤}=∗ True) := by
  unfold arcInv; iintro ⟨⟨%hmeta_inv, #HmaxCap, #Hinv⟩, Hfrag⟩
  imod inv_acc (@CoPset.subseteq_top (↑N)) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold arcInvBody; icases BI.later_or.mp $$ Hbody with (Hlive | Hzero)
  · imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive with ⟨%n, Hlive1⟩
    imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive2 with ⟨%q_vault?, Hlive3⟩
    imod (later_exists_fupd_here (E := ⊤ \ ↑N)) $$ Hlive3 with ⟨%v_inv, Hlive4⟩
    icases BI.later_sep.mp $$ Hlive4 with ⟨Hcore_later, HP⟩; imod Hcore_later with Hcore
    iunfold arcInvLiveCore at Hcore
    icases Hcore with ⟨%hcore_pure, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
    imodintro; iexists n, q_live, q_vault?, v_inv
    isplitr; { ipureintro; exact ⟨hmeta_inv.1, hmeta_inv.2.1, hmeta_inv.2.2.1, hmeta_inv.2.2.2, hcore_pure.1, hcore_pure.2⟩ }
    isplitr; { iexact HmaxCap }; isplitl [Hauth]; { iexact Hauth }; isplitl [HcredN]; { iexact HcredN }; isplitr; { iexact HvalInv }
    isplitl [Hcnt]; { iexact Hcnt }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
    isplitl [Hpad]; { iexact Hpad }; isplitl [Hvault]; { cases q_vault? <;> iexact Hvault }
    isplitl [HP]; { iexact HP }; isplitl [Hfrag]; { iexact Hfrag }; iexact Hclose
  · imod Hzero with Hzero; iexfalso; iapply arcAuthZero_frag_false $$ Hzero Hfrag

private theorem arcHandle_count_read_vs {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF) :
    arcHandle N env ptr L id cap γ q v P ⊢@{IProp GF}
      ∃ (E : CoPset), |={⊤, E}=> ∃ (dq : DFrac) (c0 : Int),
        live_place_pts T env { ptr := (L.countPtr ptr).widen none, aligned := true } dq (.Int c0) (.Int (IntType.usizeTy T)) ∗
        (live_place_pts T env { ptr := (L.countPtr ptr).widen none, aligned := true } dq (.Int c0) (.Int (IntType.usizeTy T))
          ={E, ⊤}=∗ arcHandle N env ptr L id cap γ q v P) := by
  unfold arcHandle; iintro ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩; iexists (⊤ \ ↑N)
  imod (arcInv_open_live_atom N env ptr L id cap γ q P) $$ [Hfrag] with
    ⟨%n, %q_live, %q_vault?, %v_inv, %⟨_, _, _, _, hnRep, hq_match⟩, #HmaxCap, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault, HP, Hfrag', Hclose⟩
  · isplitr; { iexact Hinv_full }; iexact Hfrag
  imodintro; iexists (.own 1), (Int.ofNat n.val); rw [← L.countPlace_eq ptr]; isplitl [Hcnt]; { iexact Hcnt }; iintro Hcnt'
  imod (arcInv_close_live_atom N env ptr L id γ P n q_live q_vault? v_inv hnRep hq_match) $$ [Hclose Hauth HcredN Hcnt' Hslot Hmeta Hpad Hvault HP] with _
  · isplitl [Hclose]; { iexact Hclose }; isplitl [Hauth]; { iexact Hauth }; isplitl [HcredN]; { iexact HcredN }; isplitr; { iexact HvalInv }
    isplitl [Hcnt']; { iexact Hcnt' }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
    isplitl [Hpad]; { iexact Hpad }; isplitl [Hvault]; { cases q_vault? <;> iexact Hvault }; iexact HP
  imodintro; isplitr; { iexact Hinv_full }; isplitl [Hfrag']; { iexact Hfrag' }; isplitr; { iexact Hval }; iexact Hdata

/-- End-to-end `live_fn_spec` for `arc.llbc`'s 5-block CAS-loop `atomic_xadd` (`mono #50`)
    implementing `MyArc<T>::clone` (`AtomicLoad` + `Add` + `AtomicCompareExchange` + `Switch` + `Return`). -/
theorem live_fn_spec_myArc_casLoop_add_clone {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc curLoc prevLoc nextLoc : LocalName) (ptrTy : Ty) (bb1 bb2 bb3 bb4 : BbName)
    (cases : SpecMap Int BbName) (valStmts : List Statement) (b0 b1 b2 b3 b4 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true) (hargs : func.args = [ptrLoc, valLoc]) (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int (IntType.usizeTy T))) (hret_ty : func.locals.get func.ret = some (.Int (IntType.usizeTy T))) (hcur_ty : func.locals.get curLoc = some (.Int (IntType.usizeTy T))) (hprev_ty : func.locals.get prevLoc = some (.Int (IntType.usizeTy T))) (hnext_ty : func.locals.get nextLoc = some (.Int (IntType.usizeTy T)))
    (hcp : curLoc ≠ prevLoc) (hcn : curLoc ≠ nextLoc) (hpn : prevLoc ≠ nextLoc) (hcr : curLoc ≠ func.ret) (hpr : prevLoc ≠ func.ret) (hnr : nextLoc ≠ func.ret) (hca : curLoc ∉ func.args) (hpa : prevLoc ∉ func.args) (hna : nextLoc ∉ func.args)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]) (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [.Assign (.Local nextLoc) (casLoopNextValExpr .Add curLoc valLoc)]) (hb1_term : b1.terminator = .Intrinsic .AtomicCompareExchange [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] (.Local prevLoc) (some bb2))
    (hblk2 : func.blocks.get bb2 = some b2) (hb2_stmts : b2.statements = []) (hb2_term : b2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))) cases bb3) (hcases0 : cases.get 0 = none) (hcases1 : cases.get 1 = some bb4)
    (hblk3 : func.blocks.get bb3 = some b3) (hb3_stmts : b3.statements = [.Assign (.Local curLoc) (.Load (.Local prevLoc))]) (hb3_term : b3.terminator = .Goto bb1)
    (hblk4 : func.blocks.get bb4 = some b4) (hb4_stmts : b4.statements = [.Assign (.Local func.ret) (.Load (.Local prevLoc)), .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc]) (hb4_term : b4.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧ (p.1 = valLoc → p.2.2 = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))) → ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign)) (hab : Align.fromBytes size.bytes = some atomicAlign) (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr ((L.countPtr ptr).widen none), argPtrTy), (.Int 1, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧ (argValTy = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))⌝ ∗
        arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1))
      (fun ret => iprop(∃ oldCount : Nat,
        ⌜ret = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
        arcHandle N env ptr L id cap γ q.half v P ∗ arcHandle N env ptr L id cap γ q.half v P)) := by
  let R : IProp GF := iprop(arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1)
  let Q : Int → IProp GF := fun oldVal => iprop(∃ oldCount : Nat,
    ⌜oldVal = Int.ofNat oldCount ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
    arcHandle N env ptr L id cap γ q.half v P ∗ arcHandle N env ptr L id cap γ q.half v P)
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicCasLoop hwide env TermPost func ptrLoc valLoc curLoc prevLoc nextLoc ptrTy (IntType.usizeTy T) .Add bb1 bb2 bb3 bb4 cases valStmts b0 b1 b2 b3 b4 (L.countPtr ptr) 1 size tyAlign atomicAlign R Q
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hcur_ty hprev_ty hnext_ty hcp hcn hpn hcr hpr hnr hca hpa hna hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hblk2 hb2_stmts hb2_term hcases0 hcases1 hblk3 hb3_stmts hb3_term hblk4 hb4_stmts hb4_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, HR⟩; iexists ap, av; isplitr; { ipureintro; exact h }; isplitl [HR]; { iexact HR }; isplitr
    · imodintro; iintro ⟨Harc, Hcred1⟩
      ihave Hrd := arcHandle_count_read_vs N env ptr L id cap γ q v P $$ Harc; icases Hrd with ⟨%E, Ho⟩; iexists E
      imod Ho with ⟨%dq, %c0, Hcnt, Hclose⟩; imodintro; iexists dq, c0; isplitl [Hcnt]; { iexact Hcnt }
      iintro Hcnt'; imod Hclose $$ Hcnt' with Harc'; imodintro; dsimp only [R]; isplitl [Harc']; { iexact Harc' }; iexact Hcred1
    · imodintro; iintro %curVal; dsimp only [R]; iintro ⟨Harc_in, Hcred1⟩
      iunfold arcHandle at Harc_in; icases Harc_in with ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩; iexists (⊤ \ ↑N)
      imod (arcInv_open_live_atom N env ptr L id cap γ q P) $$ [Hfrag] with
        ⟨%n, %q_live, %q_vault?, %v_inv, %⟨_, _, _, hcapRep, hnRep, hq_match⟩, #HmaxCap, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault, HP, Hfrag', Hclose⟩
      · isplitr; { iexact Hinv_full }; iexact Hfrag
      ihave %hv_eq := arcValAgree_agree $$ HvalInv Hval; subst hv_eq
      imodintro; iexists (.own 1), (Int.ofNat n.val); isplitr; { ipureintro; intro _; rfl }; rw [← L.countPlace_eq ptr]; isplitl [Hcnt]; { iexact Hcnt }
      iintro Hcnt'
      by_cases hhit : curVal = Int.ofNat n.val
      · simp only [hhit, ↓reduceIte]
        icombine HcredN Hcred1 as Hcred_sum; icases (arcCredit_op (GF := GF) γ n.val 1).mpr $$ Hcred_sum with Hcred_succ
        ihave %hle_cap := arcCap_valid $$ HmaxCap Hcred_succ
        have hsuccRep : (IntType.usizeTy T).canRepresent (Int.ofNat (n.val + 1)) = true := usize_canRepresent_mono_nat_atom hcapRep hle_cap
        have heval : evalCasLoopOp .Add (Int.ofNat n.val) 1 (IntType.usizeTy T) = Int.ofNat (n.val + 1) := by
          unfold evalCasLoopOp; have heq_int : Int.ofNat n.val + 1 = Int.ofNat (n.val + 1) := by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          rw [heq_int]; exact bringInBounds_eq_of_canRepresent (IntType.usizeTy T) (Int.ofNat (n.val + 1)) hsuccRep
        ihave Hcnt'' := (show live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (evalCasLoopOp .Add (Int.ofNat n.val) 1 (IntType.usizeTy T))) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
            live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (n.val + 1))) (.Int (IntType.usizeTy T)) from by rw [heval]) $$ Hcnt'
        imod (arc_clone_upd (GF := GF) (n := n) (q_live := q_live) (q := q)) $$ Hauth Hfrag' with ⟨Hauth', HfragA, HfragB⟩
        imod (arcInv_close_live_atom N env ptr L id γ P ⟨n.val + 1, Nat.succ_pos n.val⟩ q_live q_vault? v_inv hsuccRep hq_match) $$ [Hclose Hauth' Hcred_succ Hcnt'' Hslot Hmeta Hpad Hvault HP] with _
        · isplitl [Hclose]; { iexact Hclose }; isplitl [Hauth']; { iexact Hauth' }; isplitl [Hcred_succ]; { iexact Hcred_succ }; isplitr; { iexact HvalInv }
          isplitl [Hcnt'']; { iexact Hcnt'' }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
          isplitl [Hpad]; { iexact Hpad }; isplitl [Hvault]; { cases q_vault? <;> iexact Hvault }; iexact HP
        imodintro; have hq_split : q = q.half + q.half := (Qp.half_add_half q).symm
        have hsplit_data := live_place_pts_split (GF := GF) env (L.dataPlace ptr) q.half q.half v_inv L.dataTy
        rw [← hq_split] at hsplit_data; icases hsplit_data $$ Hdata with ⟨HdataA, HdataB⟩
        iexists n.val; isplitr; { ipureintro; exact ⟨rfl, n.pos, hle_cap, hnRep⟩ }
        isplitl [HfragA HdataA]
        · unfold arcHandle; isplitr; { iexact Hinv_full }; isplitl [HfragA]; { iexact HfragA }; isplitr; { iexact Hval }; iexact HdataA
        · unfold arcHandle; isplitr; { iexact Hinv_full }; isplitl [HfragB]; { iexact HfragB }; isplitr; { iexact Hval }; iexact HdataB
      · simp only [hhit, ↓reduceIte]
        imod (arcInv_close_live_atom N env ptr L id γ P n q_live q_vault? v_inv hnRep hq_match) $$ [Hclose Hauth HcredN Hcnt' Hslot Hmeta Hpad Hvault HP] with _
        · isplitl [Hclose]; { iexact Hclose }; isplitl [Hauth]; { iexact Hauth }; isplitl [HcredN]; { iexact HcredN }; isplitr; { iexact HvalInv }
          isplitl [Hcnt']; { iexact Hcnt' }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
          isplitl [Hpad]; { iexact Hpad }; isplitl [Hvault]; { cases q_vault? <;> iexact Hvault }; iexact HP
        imodintro; isplitr [Hcred1]
        · unfold arcHandle; isplitr; { iexact Hinv_full }; isplitl [Hfrag']; { iexact Hfrag' }; isplitr; { iexact Hval }; iexact Hdata
        · iexact Hcred1
  · intro ret; iintro ⟨%oldVal, %hret, %oldCount, %⟨hold_eq, hle1, hle_cap, hnRep⟩, Ha, Hb⟩
    subst hold_eq; iexists oldCount; isplitr; { ipureintro; exact ⟨hret, hle1, hle_cap, hnRep⟩ }; isplitl [Ha]; { iexact Ha }; iexact Hb

private theorem arc_drop_eq1_tuple_reassemble {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [ArcLibGS GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (q q_live : Qp) (q_vault? : Option Qp) (v_inv : MrValue)
    (hwf_in : L.innerTy.Wf T env.prog)
    (haligned : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (ptr.addr + f.1.bytes) = true)
    (hq_match : match q_vault? with | none => q_live = 1 | some qv => q_live + qv = 1) (hq_eq_live : q = q_live) :
    live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
    place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
    ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
      ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
    live_place_pts T env (L.dataPlace ptr) (.own q) v_inv L.dataTy ∗
    (match q_vault? with | none => emp | some qv => live_place_pts T env (L.dataPlace ptr) (.own qv) v_inv L.dataTy) ⊢@{IProp GF}
      live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple (if L.countIdx = 0 then [.Int 0, v_inv] else [v_inv, .Int 0])) L.innerTy := by
  iintro ⟨Hcnt0, Hmeta, Hpad, Hdata, Hvault⟩
  have hvault_combine : live_place_pts T env (L.dataPlace ptr) (.own q) v_inv L.dataTy ∗
      (match q_vault? with | none => emp | some qv => live_place_pts T env (L.dataPlace ptr) (.own qv) v_inv L.dataTy) ⊢@{IProp GF}
      live_place_pts T env (L.dataPlace ptr) (.own 1) v_inv L.dataTy := by
    cases q_vault? with
    | none => iintro ⟨Hd, _⟩; rw [show q = 1 from by rw [hq_eq_live]; exact hq_match]; iexact Hd
    | some qv =>
      iintro ⟨Hd, Hv⟩; have hq1 : q + qv = 1 := by rw [hq_eq_live]; exact hq_match
      icases live_place_pts_combine env (L.dataPlace ptr) (.own q) (.own qv) v_inv v_inv L.dataTy $$ Hd Hv with ⟨Hcomb, _⟩
      have hdq_eq : (DFrac.own q • DFrac.own qv) = DFrac.own (q + qv) := rfl
      ihave Hcomb' := (show live_place_pts T env (L.dataPlace ptr) (DFrac.own q • DFrac.own qv) v_inv L.dataTy ⊢@{IProp GF}
        live_place_pts T env (L.dataPlace ptr) (.own 1) v_inv L.dataTy from by rw [hdq_eq, hq1]) $$ Hcomb; iexact Hcomb'
  ihave Hdata_full := hvault_combine $$ [Hdata Hvault]; · iframe Hdata Hvault
  let vals := if L.countIdx = 0 then [.Int 0, v_inv] else [v_inv, .Int 0]
  have hlen_vals : vals.length = L.sizedFields.length := by
    rcases L.fields_cases with ⟨hc0, _, hsf⟩ | ⟨hc1, _, hsf⟩
    · simp [vals, hc0, hsf]
    · simp [vals, hc1, hsf]
  have hfields_tup :
      live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T env (L.dataPlace ptr) (.own 1) v_inv L.dataTy ⊢@{IProp GF}
      ([∗list] f; x ∈ L.sizedFields; vals, live_place_pts T env (placeOffset (L.innerPlace ptr) f.1) (.own 1) x f.2) := by
    iintro ⟨Hc, Hd⟩; rcases L.fields_cases with ⟨hc0, _, hsf⟩ | ⟨hc1, _, hsf⟩
    · simp only [vals, hc0, ↓reduceIte]; rw [hsf]
      iapply BigSepL2.bigSepL2_cons.mpr; isplitl [Hc]; { dsimp only [ArcInnerLayout.countPlace]; iexact Hc }
      iapply BigSepL2.bigSepL2_cons.mpr; isplitl [Hd]; { dsimp only [ArcInnerLayout.dataPlace]; iexact Hd }
      iapply BigSepL2.bigSepL2_nil.mpr; iempintro
    · simp only [vals, hc1, (by decide : (1 = 0) = False), ↓reduceIte]; rw [hsf]
      iapply BigSepL2.bigSepL2_cons.mpr; isplitl [Hd]; { dsimp only [ArcInnerLayout.dataPlace]; iexact Hd }
      iapply BigSepL2.bigSepL2_cons.mpr; isplitl [Hc]; { dsimp only [ArcInnerLayout.countPlace]; iexact Hc }
      iapply BigSepL2.bigSepL2_nil.mpr; iempintro
  have hpad_shift :
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ⊢@{IProp GF}
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) := by
    simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]; exact .rfl
  unfold ArcInnerLayout.innerTy
  iapply (live_place_pts_tuple_split env (L.innerPlace ptr) (.own 1) vals L.sizedFields L.headLay hwf_in haligned).mpr
  iexists id, Size.ZERO; isplitl [Hmeta]; { iexact Hmeta }; isplitr; { ipureintro; exact hlen_vals }
  isplitl [Hcnt0 Hdata_full]; { iapply hfields_tup; iframe Hcnt0 Hdata_full }; iapply hpad_shift; iexact Hpad

/-- End-to-end `live_fn_spec` for `arc.llbc`'s 5-block CAS-loop `atomic_xsub` (`mono #51`)
    implementing `MyArc<T>::drop` (`AtomicLoad` + `Sub` + `AtomicCompareExchange` + `Switch` + `Return`). -/
theorem live_fn_spec_myArc_casLoop_sub_drop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc curLoc prevLoc nextLoc : LocalName) (ptrTy : Ty) (bb1 bb2 bb3 bb4 : BbName)
    (cases : SpecMap Int BbName) (valStmts : List Statement) (b0 b1 b2 b3 b4 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true) (hargs : func.args = [ptrLoc, valLoc]) (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int (IntType.usizeTy T))) (hret_ty : func.locals.get func.ret = some (.Int (IntType.usizeTy T))) (hcur_ty : func.locals.get curLoc = some (.Int (IntType.usizeTy T))) (hprev_ty : func.locals.get prevLoc = some (.Int (IntType.usizeTy T))) (hnext_ty : func.locals.get nextLoc = some (.Int (IntType.usizeTy T)))
    (hcp : curLoc ≠ prevLoc) (hcn : curLoc ≠ nextLoc) (hpn : prevLoc ≠ nextLoc) (hcr : curLoc ≠ func.ret) (hpr : prevLoc ≠ func.ret) (hnr : nextLoc ≠ func.ret) (hca : curLoc ∉ func.args) (hpa : prevLoc ∉ func.args) (hna : nextLoc ∉ func.args)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]) (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [.Assign (.Local nextLoc) (casLoopNextValExpr .Sub curLoc valLoc)]) (hb1_term : b1.terminator = .Intrinsic .AtomicCompareExchange [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] (.Local prevLoc) (some bb2))
    (hblk2 : func.blocks.get bb2 = some b2) (hb2_stmts : b2.statements = []) (hb2_term : b2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))) cases bb3) (hcases0 : cases.get 0 = none) (hcases1 : cases.get 1 = some bb4)
    (hblk3 : func.blocks.get bb3 = some b3) (hb3_stmts : b3.statements = [.Assign (.Local curLoc) (.Load (.Local prevLoc))]) (hb3_term : b3.terminator = .Goto bb1)
    (hblk4 : func.blocks.get bb4 = some b4) (hb4_stmts : b4.statements = [.Assign (.Local func.ret) (.Load (.Local prevLoc)), .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc]) (hb4_term : b4.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧ (p.1 = valLoc → p.2.2 = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))) → ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign)) (hab : Align.fromBytes size.bytes = some atomicAlign) (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr ((L.countPtr ptr).widen none), argPtrTy), (.Int 1, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧ (argValTy = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))⌝ ∗
        arcHandle N env ptr L id cap γ q v P))
      (fun ret => iprop(∃ prev : Nat,
        ⌜ret = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
        if prev = 1 then
          stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
          live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗ ▷ P v
        else arcCredit γ 1)) := by
  let R : IProp GF := arcHandle N env ptr L id cap γ q v P
  let Q : Int → IProp GF := fun oldVal => iprop(∃ prev : Nat,
    ⌜oldVal = Int.ofNat prev ∧ 1 ≤ prev ∧ prev ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
    if prev = 1 then
      stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
      live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗ ▷ P v
    else arcCredit γ 1)
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicCasLoop hwide env TermPost func ptrLoc valLoc curLoc prevLoc nextLoc ptrTy (IntType.usizeTy T) .Sub bb1 bb2 bb3 bb4 cases valStmts b0 b1 b2 b3 b4 (L.countPtr ptr) 1 size tyAlign atomicAlign R Q
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hcur_ty hprev_ty hnext_ty hcp hcn hpn hcr hpr hnr hca hpa hna hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hblk2 hb2_stmts hb2_term hcases0 hcases1 hblk3 hb3_stmts hb3_term hblk4 hb4_stmts hb4_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Harc⟩; iexists ap, av; isplitr; { ipureintro; exact h }; isplitl [Harc]; { iexact Harc }; isplitr
    · imodintro; dsimp only [R]; iintro Harc'; iapply (arcHandle_count_read_vs N env ptr L id cap γ q v P); iexact Harc'
    · imodintro; iintro %curVal; dsimp only [R]; iintro Harc_in
      iunfold arcHandle at Harc_in; icases Harc_in with ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩; iexists (⊤ \ ↑N)
      imod (arcInv_open_live_atom N env ptr L id cap γ q P) $$ [Hfrag] with
        ⟨%n, %q_live, %q_vault?, %v_inv, %⟨hprov, hwf_in, haligned, _, hnRep, hq_match⟩, #HmaxCap, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault, HP, Hfrag', Hclose⟩
      · isplitr; { iexact Hinv_full }; iexact Hfrag
      ihave %hv_eq := arcValAgree_agree $$ HvalInv Hval; subst hv_eq
      ihave %hle_cap := arcCap_valid $$ HmaxCap HcredN
      have hpredRep : (IntType.usizeTy T).canRepresent (Int.ofNat (n.val - 1)) = true := usize_canRepresent_mono_nat_atom hnRep (Nat.sub_le n.val 1)
      imodintro; iexists (.own 1), (Int.ofNat n.val); isplitr; { ipureintro; intro _; rfl }; rw [← L.countPlace_eq ptr]; isplitl [Hcnt]; { iexact Hcnt }
      iintro Hcnt'
      by_cases hhit : curVal = Int.ofNat n.val
      · simp only [hhit, ↓reduceIte]
        have heval : evalCasLoopOp .Sub (Int.ofNat n.val) 1 (IntType.usizeTy T) = Int.ofNat (n.val - 1) := by
          unfold evalCasLoopOp; have heq_int : Int.ofNat n.val - 1 = Int.ofNat (n.val - 1) := (Int.ofNat_sub n.pos).symm
          rw [heq_int]; exact bringInBounds_eq_of_canRepresent (IntType.usizeTy T) (Int.ofNat (n.val - 1)) hpredRep
        ihave Hcnt'' := (show live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (evalCasLoopOp .Sub (Int.ofNat n.val) 1 (IntType.usizeTy T))) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
            live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (n.val - 1))) (.Int (IntType.usizeTy T)) from by rw [heval]) $$ Hcnt'
        by_cases hgt : 1 < n.val
        · have hneq1 : n.val ≠ 1 := by omega
          imod (arc_drop_gt1_upd (GF := GF) (n := n) (q_live := q_live) (q_h := q) hgt) $$ Hauth Hfrag' with ⟨%q_rem, %hq_split, Hauth'⟩
          have hn_decomp : n.val = (n.val - 1) + 1 := by omega
          have hcred_split := (arcCredit_op (GF := GF) γ (n.val - 1) 1).mp; rw [← hn_decomp] at hcred_split
          icases hcred_split $$ HcredN with ⟨Hcred_pred, Hcred1⟩
          cases q_vault? with
          | none =>
            have hq_rem_match : q_rem + q = 1 := by
              have hql1 : q_live = 1 := hq_match; rw [hq_split] at hql1; exact Subtype.ext (by have := congrArg Subtype.val hql1; grind)
            imod (arcInv_close_live_atom N env ptr L id γ P ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem (some q) v_inv hpredRep hq_rem_match) $$ [Hclose Hauth' Hcred_pred Hcnt'' Hslot Hmeta Hpad Hdata HP] with _
            · isplitl [Hclose]; { iexact Hclose }; isplitl [Hauth']; { iexact Hauth' }; isplitl [Hcred_pred]; { iexact Hcred_pred }; isplitr; { iexact HvalInv }
              isplitl [Hcnt'']; { iexact Hcnt'' }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
              isplitl [Hpad]; { iexact Hpad }; isplitl [Hdata]; { iexact Hdata }; iexact HP
            imodintro; iexists n.val; isplitr; { ipureintro; exact ⟨rfl, n.pos, hle_cap, hnRep⟩ }; simp only [hneq1, ↓reduceIte]; iexact Hcred1
          | some qv =>
            have hq_rem_match : q_rem + (q + qv) = 1 := by
              have hqlv : q_live + qv = 1 := hq_match; rw [hq_split] at hqlv; exact Subtype.ext (by have := congrArg Subtype.val hqlv; grind)
            icases live_place_pts_combine env (L.dataPlace ptr) (.own q) (.own qv) v_inv v_inv L.dataTy $$ Hdata Hvault with ⟨Hdata_comb, _⟩
            have hdq_eq : (DFrac.own q • DFrac.own qv) = DFrac.own (q + qv) := rfl
            ihave Hdata_comb' := (show live_place_pts T env (L.dataPlace ptr) (DFrac.own q • DFrac.own qv) v_inv L.dataTy ⊢@{IProp GF}
                live_place_pts T env (L.dataPlace ptr) (.own (q + qv)) v_inv L.dataTy from by rw [hdq_eq]) $$ Hdata_comb
            imod (arcInv_close_live_atom N env ptr L id γ P ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem (some (q + qv)) v_inv hpredRep hq_rem_match) $$ [Hclose Hauth' Hcred_pred Hcnt'' Hslot Hmeta Hpad Hdata_comb' HP] with _
            · isplitl [Hclose]; { iexact Hclose }; isplitl [Hauth']; { iexact Hauth' }; isplitl [Hcred_pred]; { iexact Hcred_pred }; isplitr; { iexact HvalInv }
              isplitl [Hcnt'']; { iexact Hcnt'' }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
              isplitl [Hpad]; { iexact Hpad }; isplitl [Hdata_comb']; { iexact Hdata_comb' }; iexact HP
            imodintro; iexists n.val; isplitr; { ipureintro; exact ⟨rfl, n.pos, hle_cap, hnRep⟩ }; simp only [hneq1, ↓reduceIte]; iexact Hcred1
        · have heq1 : n.val = 1 := by have := n.pos; omega
          imod (arc_drop_eq1_upd (GF := GF) (n := n) (q_live := q_live) (q_h := q) heq1) $$ Hauth Hfrag' with ⟨%hq_eq_live, Hz⟩
          have hz_body : arcAuthZero (GF := GF) γ ⊢ arcInvBody env ptr L id γ P := by unfold arcInvBody; iintro Hz'; iright; iexact Hz'
          imod Hclose $$ [Hz] with _; · iapply (BI.later_mono hz_body); iapply BI.later_intro; iexact Hz
          imodintro
          have h0 : n.val - 1 = 0 := by omega
          ihave Hcnt0 := (show live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (n.val - 1))) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
              live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) from by rw [h0]; exact .rfl) $$ Hcnt''
          iexists n.val; isplitr; { ipureintro; exact ⟨rfl, n.pos, hle_cap, hnRep⟩ }; simp only [heq1, ↓reduceIte]
          isplitl [Hslot]; { iexact Hslot }; isplitr [HP]
          · iapply (arc_drop_eq1_tuple_reassemble env ptr L id q q_live q_vault? v_inv hwf_in haligned hq_match hq_eq_live)
            isplitl [Hcnt0]; { iexact Hcnt0 }; isplitl [Hmeta]; { iexact Hmeta }; isplitl [Hpad]; { iexact Hpad }
            isplitl [Hdata]; { iexact Hdata }; cases q_vault? <;> iexact Hvault
          · iexact HP
      · simp only [hhit, ↓reduceIte]
        imod (arcInv_close_live_atom N env ptr L id γ P n q_live q_vault? v_inv hnRep hq_match) $$ [Hclose Hauth HcredN Hcnt' Hslot Hmeta Hpad Hvault HP] with _
        · isplitl [Hclose]; { iexact Hclose }; isplitl [Hauth]; { iexact Hauth }; isplitl [HcredN]; { iexact HcredN }; isplitr; { iexact HvalInv }
          isplitl [Hcnt']; { iexact Hcnt' }; isplitl [Hslot]; { iexact Hslot }; isplitl [Hmeta]; { iexact Hmeta }
          isplitl [Hpad]; { iexact Hpad }; isplitl [Hvault]; { cases q_vault? <;> iexact Hvault }; iexact HP
        imodintro; unfold arcHandle
        isplitr; { iexact Hinv_full }; isplitl [Hfrag']; { iexact Hfrag' }; isplitr; { iexact Hval }; iexact Hdata
  · intro ret; iintro ⟨%oldVal, %hret, %prev, %⟨hold_eq, hle1, hle_cap, hnRep⟩, Hres⟩
    subst hold_eq; iexists prev; isplitr; { ipureintro; exact ⟨hret, hle1, hle_cap, hnRep⟩ }; iexact Hres

/-- Closed end-to-end `arc.llbc` corollary for `AtomicUsize::fetch_add(1, Ordering::Relaxed)` (`Arc::clone`),
    discharging `as_ptr` (`UnsafeCell::get` + `mut_ptr::cast`) and `atomic_add` (CAS loop `atomic_xadd`). -/
theorem live_fn_spec_atomicUsize_fetchAdd_arcClone_casLoop {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T)
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn ucGetFn castFn addFn xaddFn : Function) (asPtrName ucGetName castName addName xaddName : FnName)
    (ret a0 a1 a2 t4 t5 t6 t7 apRet ap0 apT2 apT3 ugRet ug0 ug2 ug3 ug4 ug5 ug6 mcRet mc0 mc1 mc2 opRet op0 op1 op2 opT4 opTp opTv xPtrLoc xValLoc xCurLoc xPrevLoc xNextLoc : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 apB0 apB1 apB3 apB5 apB6 apBu1 apBu2 ugB0 mcB0 opB0 opB1 opBCase opBCall opBAfter opBDead opBRet opBUb xBb1 xBb2 xBb3 xBb4 : BbName)
    (opBu : Option BbName) (b5_stmts b6_stmts apB5_stmts apB6_stmts opAfterStmts xValStmts : List Statement) (opCases xCases : SpecMap Int BbName) (xB0 xB1 xB2 xB3 xB4 : BasicBlock)
    (atom_pointee uc_pointee : PointeeInfo) (atom_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (ucTupleTy : Ty) (sz dsz : Size) (al dal atomicAlign : Align)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz : Size) (ordAl : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2) (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ a2 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ a1 ∧ t6 ≠ a2 ∧ t6 ≠ t4 ∧ t6 ≠ t5) (hdist7 : t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ a1 ∧ t7 ≠ a2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Ref .Immutable atom_pointee))) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T))) (hft7 : func.locals.get t7 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_atom : (Ty.Tuple atom_fields headLay none).layout? T = some (.Sized sz al))
    (hlay_uc : uc_pointee.layout = .Sized sz al) (hinh_uc : uc_pointee.inhabited = true) (hfields_ne : atom_fields ≠ [])
    (hf0 : atom_fields.indexAtM 0 = .ret (Size.ZERO, ucTupleTy)) (hf0_lay : ucTupleTy.layout? T = some (.Sized sz al))
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hcompat_ord : checkAbiCompatibility (.Enum variants discr_ty disc ordSz ordAl) (.Enum variants discr_ty disc ordSz ordAl) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local a0)) (.Tuple atom_fields headLay none)) (.Ref .Immutable atom_pointee))], .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1)), .StorageLive t7, .Assign (.Local t7) (.Load (.Local a2))], .Call (.Constant (.FnPointer addName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6), .InPlace (.Local t7)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .StorageDead t6, .StorageDead t4], .Return, .Regular⟩)
    (asPtrPtr ugPtr mcPtr opPtr xopPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hApFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn)) (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention) (hApRetLoc : asPtrFn.ret = apRet) (hApStart : asPtrFn.start = apB0)
    (hApDist2 : apT2 ≠ apRet ∧ apT2 ≠ ap0) (hApDist3 : apT3 ≠ apRet ∧ apT3 ≠ ap0 ∧ apT3 ≠ apT2) (hApRet : asPtrFn.locals.get apRet = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hApFt2 : asPtrFn.locals.get apT2 = some (.Ptr (.Raw .None))) (hApFt3 : asPtrFn.locals.get apT3 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hApBb0 : asPtrFn.blocks.get apB0 = some ⟨[.Validate (.Local ap0) true, .StorageLive apT2, .StorageLive apT3, .Assign (.Local apT3) (.AddrOf (.Field (.Deref (.Load (.Local ap0)) (.Tuple atom_fields headLay none)) 0) (.Ref .Immutable uc_pointee))], .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) asPtrFn.calling_convention [.InPlace (.Local apT3)] (.Local apT2) (some apB5) (some apBu1), .Regular⟩)
    (hApBb5 : asPtrFn.blocks.get apB5 = some ⟨apB5_stmts, .Goto apB1, .Regular⟩) (hApB5 : apB5_stmts = [] ∨ apB5_stmts = [.Validate (.Local apT2) false]) (hApBb1 : asPtrFn.blocks.get apB1 = some ⟨[.StorageDead apT3], .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) asPtrFn.calling_convention [.InPlace (.Local apT2)] (.Local apRet) (some apB6) (some apBu2), .Regular⟩) (hApBb6 : asPtrFn.blocks.get apB6 = some ⟨apB6_stmts, .Goto apB3, .Regular⟩) (hApB6 : apB6_stmts = [] ∨ apB6_stmts = [.Validate (.Local apRet) false]) (hApBb3 : asPtrFn.blocks.get apB3 = some ⟨[.StorageDead apT2], .Return, .Regular⟩)
    (hUgPtr : env.fn_ptrs.get ucGetName = some ugPtr) (hUgFrom : (env.fnFromPtr (.Ptr (ugPtr.widen none))).run = .ret (.ok ucGetFn)) (hUgWf : Function.Wf T ucGetFn env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : asPtrFn.calling_convention = ucGetFn.calling_convention) (hUgRetLoc : ucGetFn.ret = ugRet) (hUgStart : ucGetFn.start = ugB0) (hUgRet : ucGetFn.locals.get ugRet = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [ug0]) (hUgA0 : ucGetFn.locals.get ug0 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hUgDist2 : ug2 ≠ ugRet ∧ ug2 ≠ ug0) (hUgDist3 : ug3 ≠ ugRet ∧ ug3 ≠ ug0 ∧ ug3 ≠ ug2) (hUgDist4 : ug4 ≠ ugRet ∧ ug4 ≠ ug0 ∧ ug4 ≠ ug2 ∧ ug4 ≠ ug3) (hUgDist5 : ug5 ≠ ugRet ∧ ug5 ≠ ug0 ∧ ug5 ≠ ug2 ∧ ug5 ≠ ug3 ∧ ug5 ≠ ug4) (hUgDist6 : ug6 ≠ ugRet ∧ ug6 ≠ ug0 ∧ ug6 ≠ ug2 ∧ ug6 ≠ ug3 ∧ ug6 ≠ ug4 ∧ ug6 ≠ ug5)
    (hUgFt2 : ucGetFn.locals.get ug2 = some (.Ptr (.Raw .None))) (hUgFt3 : ucGetFn.locals.get ug3 = some (.Ptr (.Raw .None))) (hUgFt4 : ucGetFn.locals.get ug4 = some (.Ptr (.Raw .None))) (hUgFt5 : ucGetFn.locals.get ug5 = some (.Ptr (.Raw .None))) (hUgFt6 : ucGetFn.locals.get ug6 = some (.Ptr (.Raw .None)))
    (hUgBb0 : ucGetFn.blocks.get ugB0 = some ⟨[.Validate (.Local ug0) true, .StorageLive ug2, .StorageLive ug3, .StorageLive ug4, .StorageLive ug5, .StorageLive ug6, .Assign (.Local ug6) (.AddrOf (.Deref (.Load (.Local ug0)) ucTupleTy) (.Raw .None)), .Assign (.Local ug5) (.Load (.Local ug6)), .Assign (.Local ug4) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local ug5))), .Assign (.Local ug3) (.Load (.Local ug4)), .StorageDead ug5, .Assign (.Local ug2) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local ug3))), .Assign (.Local ugRet) (.Load (.Local ug2)), .StorageDead ug6, .StorageDead ug4, .StorageDead ug3, .StorageDead ug2], .Return, .Regular⟩)
    (hMcPtr : env.fn_ptrs.get castName = some mcPtr) (hMcFrom : (env.fnFromPtr (.Ptr (mcPtr.widen none))).run = .ret (.ok castFn)) (hMcWf : Function.Wf T castFn env.prog) (hMcLoc : castFn.localsValidSize T = true) (hMcConv : asPtrFn.calling_convention = castFn.calling_convention) (hMcRetLoc : castFn.ret = mcRet) (hMcStart : castFn.start = mcB0) (hMcDist_ar : mc0 ≠ mcRet) (hMcDist_1r : mc1 ≠ mcRet) (hMcDist_1a : mc1 ≠ mc0) (hMcDist_2r : mc2 ≠ mcRet) (hMcDist_2a : mc2 ≠ mc0) (hMcDist_21 : mc2 ≠ mc1) (hMcRet : castFn.locals.get mcRet = some (.Ptr (.Raw .None))) (hMcArgs : castFn.args = [mc0]) (hMcA0 : castFn.locals.get mc0 = some (.Ptr (.Raw .None))) (hMcFt1 : castFn.locals.get mc1 = some (.Ptr (.Raw .None))) (hMcFt2 : castFn.locals.get mc2 = some (.Ptr (.Raw .None)))
    (hMcBb0 : castFn.blocks.get mcB0 = some ⟨[.Validate (.Local mc0) true, .StorageLive mc1, .StorageLive mc2, .Assign (.Local mc2) (.Load (.Local mc0)), .Assign (.Local mc1) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local mc2))), .Assign (.Local mcRet) (.Load (.Local mc1)), .StorageDead mc2, .StorageDead mc1], .Return, .Regular⟩)
    (hOpPtr : env.fn_ptrs.get addName = some opPtr) (hOpFrom : (env.fnFromPtr (.Ptr (opPtr.widen none))).run = .ret (.ok addFn)) (hOpWf : Function.Wf T addFn env.prog) (hOpLoc : addFn.localsValidSize T = true) (hOpConv : func.calling_convention = addFn.calling_convention) (hOpRetLoc : addFn.ret = opRet) (hOpStart : addFn.start = opB0) (hOpArgs : addFn.args = [op0, op1, op2])
    (hOpDist4 : opT4 ≠ opRet ∧ opT4 ≠ op0 ∧ opT4 ≠ op1 ∧ opT4 ≠ op2) (hOpDistp : opTp ≠ opRet ∧ opTp ≠ op0 ∧ opTp ≠ op1 ∧ opTp ≠ op2 ∧ opTp ≠ opT4) (hOpDistv : opTv ≠ opRet ∧ opTv ≠ op0 ∧ opTv ≠ op1 ∧ opTv ≠ op2 ∧ opTv ≠ opT4 ∧ opTv ≠ opTp)
    (hOpRet : addFn.locals.get opRet = some (.Int (IntType.usizeTy T))) (hOpA0 : addFn.locals.get op0 = some (.Ptr (.Raw .None))) (hOpA1 : addFn.locals.get op1 = some (.Int (IntType.usizeTy T))) (hOpA2 : addFn.locals.get op2 = some (.Enum variants discr_ty disc ordSz ordAl)) (hOpFt4 : addFn.locals.get opT4 = some (.Int discr_ty)) (hOpFtp : addFn.locals.get opTp = some (.Ptr (.Raw .None))) (hOpFtv : addFn.locals.get opTv = some (.Int (IntType.usizeTy T)))
    (hOpLayD : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal)) (hOpRep : discr_ty.canRepresent 0 = true) (hOpSzS : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hOpBb0 : addFn.blocks.get opB0 = some ⟨[.Validate (.Local op0) true, .Validate (.Local op1) true, .Validate (.Local op2) true], .Goto opB1, .Regular⟩) (hOpBb1 : addFn.blocks.get opB1 = some ⟨[.StorageLive opT4, .Assign (.Local opT4) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local op2)))], .Switch (.Load (.Local opT4)) opCases opBUb, .Regular⟩) (hOpCases : opCases.get 0 = some opBCase) (hOpCaseGoto : opBCase = opBCall ∨ addFn.blocks.get opBCase = some ⟨[], .Goto opBCall, .Regular⟩)
    (hOpBbCall : addFn.blocks.get opBCall = some ⟨[.StorageLive opTp, .Assign (.Local opTp) (.Load (.Local op0)), .StorageLive opTv, .Assign (.Local opTv) (.Load (.Local op1))], .Call (.Constant (.FnPointer xaddName) (.Ptr .FnPtr)) addFn.calling_convention [.InPlace (.Local opTp), .InPlace (.Local opTv)] (.Local opRet) (some opBAfter) opBu, .Regular⟩)
    (hOpBbAfter : addFn.blocks.get opBAfter = some ⟨opAfterStmts, .Goto opBDead, .Regular⟩) (hOpBa : opAfterStmts = [] ∨ opAfterStmts = [.Validate (.Local opRet) false]) (hOpBbDead : addFn.blocks.get opBDead = some ⟨[.StorageDead opTv, .StorageDead opTp], .Goto opBRet, .Regular⟩) (hOpBbRet : addFn.blocks.get opBRet = some ⟨[], .Return, .Regular⟩)
    (hXPtr : env.fn_ptrs.get xaddName = some xopPtr) (hXFrom : (env.fnFromPtr (.Ptr (xopPtr.widen none))).run = .ret (.ok xaddFn)) (hXWf : Function.Wf T xaddFn env.prog) (hXLoc : xaddFn.localsValidSize T = true) (hXConv : addFn.calling_convention = xaddFn.calling_convention) (hXArgs : xaddFn.args = [xPtrLoc, xValLoc]) (hXPty : xaddFn.locals.get xPtrLoc = some (.Ptr (.Raw .None))) (hXVty : xaddFn.locals.get xValLoc = some (.Int (IntType.usizeTy T))) (hXRty : xaddFn.locals.get xaddFn.ret = some (.Int (IntType.usizeTy T))) (hXCty : xaddFn.locals.get xCurLoc = some (.Int (IntType.usizeTy T))) (hXPty' : xaddFn.locals.get xPrevLoc = some (.Int (IntType.usizeTy T))) (hXNty : xaddFn.locals.get xNextLoc = some (.Int (IntType.usizeTy T)))
    (hXcp : xCurLoc ≠ xPrevLoc) (hXcn : xCurLoc ≠ xNextLoc) (hXpn : xPrevLoc ≠ xNextLoc) (hXcr : xCurLoc ≠ xaddFn.ret) (hXpr : xPrevLoc ≠ xaddFn.ret) (hXnr : xNextLoc ≠ xaddFn.ret) (hXca : xCurLoc ∉ xaddFn.args) (hXpa : xPrevLoc ∉ xaddFn.args) (hXna : xNextLoc ∉ xaddFn.args)
    (hXBlk0 : xaddFn.blocks.get xaddFn.start = some xB0) (hXB0s : xB0.statements = xValStmts ++ [.StorageLive xCurLoc, .StorageLive xPrevLoc, .StorageLive xNextLoc]) (hXB0t : xB0.terminator = .Intrinsic .AtomicLoad [.Load (.Local xPtrLoc)] (.Local xCurLoc) (some xBb1)) (hXBlk1 : xaddFn.blocks.get xBb1 = some xB1) (hXB1s : xB1.statements = [.Assign (.Local xNextLoc) (casLoopNextValExpr .Add xCurLoc xValLoc)]) (hXB1t : xB1.terminator = .Intrinsic .AtomicCompareExchange [.Load (.Local xPtrLoc), .Load (.Local xCurLoc), .Load (.Local xNextLoc)] (.Local xPrevLoc) (some xBb2))
    (hXBlk2 : xaddFn.blocks.get xBb2 = some xB2) (hXB2s : xB2.statements = []) (hXB2t : xB2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.BinOp (.Rel .Eq) (.Load (.Local xPrevLoc)) (.Load (.Local xCurLoc)))) xCases xBb3) (hXCases0 : xCases.get 0 = none) (hXCases1 : xCases.get 1 = some xBb4) (hXBlk3 : xaddFn.blocks.get xBb3 = some xB3) (hXB3s : xB3.statements = [.Assign (.Local xCurLoc) (.Load (.Local xPrevLoc))]) (hXB3t : xB3.terminator = .Goto xBb1) (hXBlk4 : xaddFn.blocks.get xBb4 = some xB4) (hXB4s : xB4.statements = [.Assign (.Local xaddFn.ret) (.Load (.Local xPrevLoc)), .StorageDead xCurLoc, .StorageDead xPrevLoc, .StorageDead xNextLoc]) (hXB4t : xB4.terminator = .Return)
    (hXVal : ValidatableThinSpecialArgs xaddFn xValStmts) (hXab : Align.fromBytes sz.bytes = some atomicAlign) (hXmax : ¬ (sz > Target.maxAtomicSize T)) (hXal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Ref .Immutable atom_pointee)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 0 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1))
        (fun rv => iprop(∃ oldCount : Nat, ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗ arcHandle N env ptr L id cap γ q.half v P ∗ arcHandle N env ptr L id cap γ q.half v P)) := by
  let Pre_x : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(∃ argPtrTy argValTy, ⌜args = [(.Ptr ((L.countPtr ptr).widen none), argPtrTy), (.Int 1, argValTy)] ∧ (argPtrTy = .Ptr (.Raw .None) ∨ IsAbiThinTarget (.Ptr (.Raw .None))) ∧ (argValTy = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))⌝ ∗ arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1)
  let Post_x : MrValue → IProp GF := fun rv => iprop(∃ oldCount : Nat, ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗ arcHandle N env ptr L id cap γ q.half v P ∗ arcHandle N env ptr L id cap γ q.half v P)
  iapply (live_fn_spec_atomicUsize_fetchAdd_arcClone hwide N env TermPost func asPtrFn addFn asPtrName addName ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee (.Tuple atom_fields headLay none) sz al variants discr_ty disc ordSz ordAl ptr L id cap γ q v P
    hwf hargs hret hstart hdist4 hdist5 hdist6 hdist7 hfret hfa0 hfa1 hfa2 hft4 hft5 hft6 hft7 hno_e hlay_at hlay_atom hlay_u hfit hcompat_ord
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 asPtrPtr opPtr hApPtr hApFrom hApWf hApLoc hApConv (by rw [hApRetLoc]; exact hApRet) hApArgs hApA0 hOpPtr hOpFrom hOpWf hOpLoc hOpConv (by rw [hOpRetLoc]; exact hOpRet) hOpArgs hOpA0 hOpA1 hOpA2)
  isplitr
  · exact live_fn_spec_atomicUsize_as_ptr_arc_closed hwide N env TermPost asPtrFn ucGetFn castFn ucGetName castName apRet ap0 apT2 apT3 ug0 ugRet ug2 ug3 ug4 ug5 ug6 mc0 mcRet mc1 mc2 apB0 apB1 apB3 apB5 apB6 apBu1 apBu2 ugB0 mcB0 apB5_stmts apB6_stmts
      atom_pointee uc_pointee atom_fields headLay ucTupleTy sz al ptr L id cap γ q v P hApWf hApArgs hApRetLoc hApStart hApDist2 hApDist3 hApRet hApA0 hApFt2 hApFt3 hlay_at hlay_uc hinh_uc hlay_atom hfields_ne hf0 hf0_lay hinb_z hlay_u hfit
      hApBb0 hApBb5 hApB5 hApBb1 hApBb6 hApB6 hApBb3 ugPtr mcPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRetLoc hUgStart hUgRet hUgArgs hUgA0 hUgDist2 hUgDist3 hUgDist4 hUgDist5 hUgDist6 hUgFt2 hUgFt3 hUgFt4 hUgFt5 hUgFt6 hUgBb0
      hMcPtr hMcFrom hMcWf hMcLoc hMcConv hMcRetLoc hMcStart hMcDist_ar hMcDist_1r hMcDist_1a hMcDist_2r hMcDist_2a hMcDist_21 hMcRet hMcArgs hMcA0 hMcFt1 hMcFt2 hMcBb0
  · ihave hcas := live_fn_spec_myArc_casLoop_add_clone hwide N env TermPost xaddFn xPtrLoc xValLoc xCurLoc xPrevLoc xNextLoc (.Ptr (.Raw .None)) xBb1 xBb2 xBb3 xBb4 xCases xValStmts xB0 xB1 xB2 xB3 xB4 ptr L id cap γ q v P sz al atomicAlign
      hXWf hXLoc hXArgs hXPty (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) hXVty hXRty hXCty hXPty' hXNty hXcp hXcn hXpn hXcr hXpr hXnr hXca hXpa hXna
      hXBlk0 hXB0s hXB0t hXBlk1 hXB1s hXB1t hXBlk2 hXB2s hXB2t hXCases0 hXCases1 hXBlk3 hXB3s hXB3t hXBlk4 hXB4s hXB4t
      (fun args _ => validatableSpecialArgs_of_thin xaddFn xValStmts args hXVal) (Ty.layout_eq_ret_of_layout? T (.Int (IntType.usizeTy T)) (.Sized sz al) hlay_u) hXab hXmax hXal
    ihave hadd := live_fn_spec_atomicAdd_relaxed hwide env TermPost addFn xaddFn xaddName opRet op0 op1 op2 opT4 opTp opTv xPtrLoc xValLoc opB0 opB1 opBCase opBCall opBAfter opBDead opBRet opBUb opBu opAfterStmts opCases
      variants discr_ty disc ordSz dsz sz ordAl dal al (L.countPtr ptr) 1 Pre_x Post_x hOpWf hOpArgs hOpRetLoc hOpStart hOpDist4 hOpDistp hOpDistv hOpRet hOpA0 hOpA1 hOpA2 hOpFt4 hOpFtp hOpFtv hno_e hlay_u hOpLayD hOpRep hOpSzS
      hOpBb0 hOpBb1 hOpCases hOpCaseGoto hOpBbCall hOpBbAfter hOpBa hOpBbDead hOpBbRet xopPtr hXPtr hXFrom hXWf hXLoc hXConv hXRty hXArgs hXPty hXVty $$ hcas
    iapply (live_fn_spec_wand_ctx env TermPost addFn
      (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 0 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ Pre_x [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T))]))
      (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 0 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1))
      Post_x Post_x (fun args => by iintro ⟨%ha, Ha, Hc⟩; isplitr; { ipureintro; exact ha }; dsimp only [Pre_x]; iexists (.Ptr (.Raw .None)), (.Int (IntType.usizeTy T)); isplitr; { ipureintro; exact ⟨rfl, Or.inl rfl, Or.inl rfl⟩ }; iframe Ha Hc) (fun _ => .rfl))
    iexact hadd

/-- Closed end-to-end `arc.llbc` corollary for `AtomicUsize::fetch_sub(1, Ordering::Release)` (`Arc::drop`),
    discharging `as_ptr` (`UnsafeCell::get` + `mut_ptr::cast`) and `atomic_sub` (CAS loop `atomic_xsub`). -/
theorem live_fn_spec_atomicUsize_fetchSub_arcDrop_casLoop {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] (hwide : Target.WidePtrWf T)
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn ucGetFn castFn subFn xsubFn : Function) (asPtrName ucGetName castName subName xsubName : FnName)
    (ret a0 a1 a2 t4 t5 t6 t7 apRet ap0 apT2 apT3 ugRet ug0 ug2 ug3 ug4 ug5 ug6 mcRet mc0 mc1 mc2 opRet op0 op1 op2 opT4 opTp opTv xPtrLoc xValLoc xCurLoc xPrevLoc xNextLoc : LocalName)
    (b0 b1 b3 b5 b6 bu1 bu2 apB0 apB1 apB3 apB5 apB6 apBu1 apBu2 ugB0 mcB0 opB0 opB1 opBCase opBCall opBAfter opBDead opBRet opBUb xBb1 xBb2 xBb3 xBb4 : BbName)
    (opBu : Option BbName) (b5_stmts b6_stmts apB5_stmts apB6_stmts opAfterStmts xValStmts : List Statement) (opCases xCases : SpecMap Int BbName) (xB0 xB1 xB2 xB3 xB4 : BasicBlock)
    (atom_pointee uc_pointee : PointeeInfo) (atom_fields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (ucTupleTy : Ty) (sz dsz : Size) (al dal atomicAlign : Align)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (ordSz : Size) (ordAl : Align)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1, a2]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist4 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ a2) (hdist5 : t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ a2 ∧ t5 ≠ t4) (hdist6 : t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ a1 ∧ t6 ≠ a2 ∧ t6 ≠ t4 ∧ t6 ≠ t5) (hdist7 : t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ a1 ∧ t7 ≠ a2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hfa2 : func.locals.get a2 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (.Ptr (.Ref .Immutable atom_pointee))) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T))) (hft7 : func.locals.get t7 = some (.Enum variants discr_ty disc ordSz ordAl))
    (hno_e : (Ty.Enum variants discr_ty disc ordSz ordAl).hasNoSafePtrs = true) (hlay_at : atom_pointee.layout = .Sized sz al) (hlay_atom : (Ty.Tuple atom_fields headLay none).layout? T = some (.Sized sz al))
    (hlay_uc : uc_pointee.layout = .Sized sz al) (hinh_uc : uc_pointee.inhabited = true) (hfields_ne : atom_fields ≠ [])
    (hf0 : atom_fields.indexAtM 0 = .ret (Size.ZERO, ucTupleTy)) (hf0_lay : ucTupleTy.layout? T = some (.Sized sz al))
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized sz al)) (hfit : L.countOff.raw + sz.raw ≤ L.innerSize.raw)
    (hcompat_ord : checkAbiCompatibility (.Enum variants discr_ty disc ordSz ordAl) (.Enum variants discr_ty disc ordSz ordAl) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .Validate (.Local a2) true, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local a0)) (.Tuple atom_fields headLay none)) (.Ref .Immutable atom_pointee))], .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b5) (some bu1), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1)), .StorageLive t7, .Assign (.Local t7) (.Load (.Local a2))], .Call (.Constant (.FnPointer subName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6), .InPlace (.Local t7)] (.Local ret) (some b6) (some bu2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .StorageDead t6, .StorageDead t4], .Return, .Regular⟩)
    (asPtrPtr ugPtr mcPtr opPtr xopPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hApFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn)) (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention) (hApRetLoc : asPtrFn.ret = apRet) (hApStart : asPtrFn.start = apB0)
    (hApDist2 : apT2 ≠ apRet ∧ apT2 ≠ ap0) (hApDist3 : apT3 ≠ apRet ∧ apT3 ≠ ap0 ∧ apT3 ≠ apT2) (hApRet : asPtrFn.locals.get apRet = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (.Ptr (.Ref .Immutable atom_pointee))) (hApFt2 : asPtrFn.locals.get apT2 = some (.Ptr (.Raw .None))) (hApFt3 : asPtrFn.locals.get apT3 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hApBb0 : asPtrFn.blocks.get apB0 = some ⟨[.Validate (.Local ap0) true, .StorageLive apT2, .StorageLive apT3, .Assign (.Local apT3) (.AddrOf (.Field (.Deref (.Load (.Local ap0)) (.Tuple atom_fields headLay none)) 0) (.Ref .Immutable uc_pointee))], .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) asPtrFn.calling_convention [.InPlace (.Local apT3)] (.Local apT2) (some apB5) (some apBu1), .Regular⟩)
    (hApBb5 : asPtrFn.blocks.get apB5 = some ⟨apB5_stmts, .Goto apB1, .Regular⟩) (hApB5 : apB5_stmts = [] ∨ apB5_stmts = [.Validate (.Local apT2) false]) (hApBb1 : asPtrFn.blocks.get apB1 = some ⟨[.StorageDead apT3], .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) asPtrFn.calling_convention [.InPlace (.Local apT2)] (.Local apRet) (some apB6) (some apBu2), .Regular⟩) (hApBb6 : asPtrFn.blocks.get apB6 = some ⟨apB6_stmts, .Goto apB3, .Regular⟩) (hApB6 : apB6_stmts = [] ∨ apB6_stmts = [.Validate (.Local apRet) false]) (hApBb3 : asPtrFn.blocks.get apB3 = some ⟨[.StorageDead apT2], .Return, .Regular⟩)
    (hUgPtr : env.fn_ptrs.get ucGetName = some ugPtr) (hUgFrom : (env.fnFromPtr (.Ptr (ugPtr.widen none))).run = .ret (.ok ucGetFn)) (hUgWf : Function.Wf T ucGetFn env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : asPtrFn.calling_convention = ucGetFn.calling_convention) (hUgRetLoc : ucGetFn.ret = ugRet) (hUgStart : ucGetFn.start = ugB0) (hUgRet : ucGetFn.locals.get ugRet = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [ug0]) (hUgA0 : ucGetFn.locals.get ug0 = some (.Ptr (.Ref .Immutable uc_pointee)))
    (hUgDist2 : ug2 ≠ ugRet ∧ ug2 ≠ ug0) (hUgDist3 : ug3 ≠ ugRet ∧ ug3 ≠ ug0 ∧ ug3 ≠ ug2) (hUgDist4 : ug4 ≠ ugRet ∧ ug4 ≠ ug0 ∧ ug4 ≠ ug2 ∧ ug4 ≠ ug3) (hUgDist5 : ug5 ≠ ugRet ∧ ug5 ≠ ug0 ∧ ug5 ≠ ug2 ∧ ug5 ≠ ug3 ∧ ug5 ≠ ug4) (hUgDist6 : ug6 ≠ ugRet ∧ ug6 ≠ ug0 ∧ ug6 ≠ ug2 ∧ ug6 ≠ ug3 ∧ ug6 ≠ ug4 ∧ ug6 ≠ ug5)
    (hUgFt2 : ucGetFn.locals.get ug2 = some (.Ptr (.Raw .None))) (hUgFt3 : ucGetFn.locals.get ug3 = some (.Ptr (.Raw .None))) (hUgFt4 : ucGetFn.locals.get ug4 = some (.Ptr (.Raw .None))) (hUgFt5 : ucGetFn.locals.get ug5 = some (.Ptr (.Raw .None))) (hUgFt6 : ucGetFn.locals.get ug6 = some (.Ptr (.Raw .None)))
    (hUgBb0 : ucGetFn.blocks.get ugB0 = some ⟨[.Validate (.Local ug0) true, .StorageLive ug2, .StorageLive ug3, .StorageLive ug4, .StorageLive ug5, .StorageLive ug6, .Assign (.Local ug6) (.AddrOf (.Deref (.Load (.Local ug0)) ucTupleTy) (.Raw .None)), .Assign (.Local ug5) (.Load (.Local ug6)), .Assign (.Local ug4) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local ug5))), .Assign (.Local ug3) (.Load (.Local ug4)), .StorageDead ug5, .Assign (.Local ug2) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local ug3))), .Assign (.Local ugRet) (.Load (.Local ug2)), .StorageDead ug6, .StorageDead ug4, .StorageDead ug3, .StorageDead ug2], .Return, .Regular⟩)
    (hMcPtr : env.fn_ptrs.get castName = some mcPtr) (hMcFrom : (env.fnFromPtr (.Ptr (mcPtr.widen none))).run = .ret (.ok castFn)) (hMcWf : Function.Wf T castFn env.prog) (hMcLoc : castFn.localsValidSize T = true) (hMcConv : asPtrFn.calling_convention = castFn.calling_convention) (hMcRetLoc : castFn.ret = mcRet) (hMcStart : castFn.start = mcB0) (hMcDist_ar : mc0 ≠ mcRet) (hMcDist_1r : mc1 ≠ mcRet) (hMcDist_1a : mc1 ≠ mc0) (hMcDist_2r : mc2 ≠ mcRet) (hMcDist_2a : mc2 ≠ mc0) (hMcDist_21 : mc2 ≠ mc1) (hMcRet : castFn.locals.get mcRet = some (.Ptr (.Raw .None))) (hMcArgs : castFn.args = [mc0]) (hMcA0 : castFn.locals.get mc0 = some (.Ptr (.Raw .None))) (hMcFt1 : castFn.locals.get mc1 = some (.Ptr (.Raw .None))) (hMcFt2 : castFn.locals.get mc2 = some (.Ptr (.Raw .None)))
    (hMcBb0 : castFn.blocks.get mcB0 = some ⟨[.Validate (.Local mc0) true, .StorageLive mc1, .StorageLive mc2, .Assign (.Local mc2) (.Load (.Local mc0)), .Assign (.Local mc1) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local mc2))), .Assign (.Local mcRet) (.Load (.Local mc1)), .StorageDead mc2, .StorageDead mc1], .Return, .Regular⟩)
    (hOpPtr : env.fn_ptrs.get subName = some opPtr) (hOpFrom : (env.fnFromPtr (.Ptr (opPtr.widen none))).run = .ret (.ok subFn)) (hOpWf : Function.Wf T subFn env.prog) (hOpLoc : subFn.localsValidSize T = true) (hOpConv : func.calling_convention = subFn.calling_convention) (hOpRetLoc : subFn.ret = opRet) (hOpStart : subFn.start = opB0) (hOpArgs : subFn.args = [op0, op1, op2])
    (hOpDist4 : opT4 ≠ opRet ∧ opT4 ≠ op0 ∧ opT4 ≠ op1 ∧ opT4 ≠ op2) (hOpDistp : opTp ≠ opRet ∧ opTp ≠ op0 ∧ opTp ≠ op1 ∧ opTp ≠ op2 ∧ opTp ≠ opT4) (hOpDistv : opTv ≠ opRet ∧ opTv ≠ op0 ∧ opTv ≠ op1 ∧ opTv ≠ op2 ∧ opTv ≠ opT4 ∧ opTv ≠ opTp)
    (hOpRet : subFn.locals.get opRet = some (.Int (IntType.usizeTy T))) (hOpA0 : subFn.locals.get op0 = some (.Ptr (.Raw .None))) (hOpA1 : subFn.locals.get op1 = some (.Int (IntType.usizeTy T))) (hOpA2 : subFn.locals.get op2 = some (.Enum variants discr_ty disc ordSz ordAl)) (hOpFt4 : subFn.locals.get opT4 = some (.Int discr_ty)) (hOpFtp : subFn.locals.get opTp = some (.Ptr (.Raw .None))) (hOpFtv : subFn.locals.get opTv = some (.Int (IntType.usizeTy T)))
    (hOpLayD : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal)) (hOpRep : discr_ty.canRepresent 1 = true) (hOpSzS : SpecInt.inBounds ordSz.bytes .Signed (Target.ptrSize T) = true)
    (hOpBb0 : subFn.blocks.get opB0 = some ⟨[.Validate (.Local op0) true, .Validate (.Local op1) true, .Validate (.Local op2) true], .Goto opB1, .Regular⟩) (hOpBb1 : subFn.blocks.get opB1 = some ⟨[.StorageLive opT4, .Assign (.Local opT4) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local op2)))], .Switch (.Load (.Local opT4)) opCases opBUb, .Regular⟩) (hOpCases : opCases.get 1 = some opBCase) (hOpCaseGoto : opBCase = opBCall ∨ subFn.blocks.get opBCase = some ⟨[], .Goto opBCall, .Regular⟩)
    (hOpBbCall : subFn.blocks.get opBCall = some ⟨[.StorageLive opTp, .Assign (.Local opTp) (.Load (.Local op0)), .StorageLive opTv, .Assign (.Local opTv) (.Load (.Local op1))], .Call (.Constant (.FnPointer xsubName) (.Ptr .FnPtr)) subFn.calling_convention [.InPlace (.Local opTp), .InPlace (.Local opTv)] (.Local opRet) (some opBAfter) opBu, .Regular⟩)
    (hOpBbAfter : subFn.blocks.get opBAfter = some ⟨opAfterStmts, .Goto opBDead, .Regular⟩) (hOpBa : opAfterStmts = [] ∨ opAfterStmts = [.Validate (.Local opRet) false]) (hOpBbDead : subFn.blocks.get opBDead = some ⟨[.StorageDead opTv, .StorageDead opTp], .Goto opBRet, .Regular⟩) (hOpBbRet : subFn.blocks.get opBRet = some ⟨[], .Return, .Regular⟩)
    (hXPtr : env.fn_ptrs.get xsubName = some xopPtr) (hXFrom : (env.fnFromPtr (.Ptr (xopPtr.widen none))).run = .ret (.ok xsubFn)) (hXWf : Function.Wf T xsubFn env.prog) (hXLoc : xsubFn.localsValidSize T = true) (hXConv : subFn.calling_convention = xsubFn.calling_convention) (hXArgs : xsubFn.args = [xPtrLoc, xValLoc]) (hXPty : xsubFn.locals.get xPtrLoc = some (.Ptr (.Raw .None))) (hXVty : xsubFn.locals.get xValLoc = some (.Int (IntType.usizeTy T))) (hXRty : xsubFn.locals.get xsubFn.ret = some (.Int (IntType.usizeTy T))) (hXCty : xsubFn.locals.get xCurLoc = some (.Int (IntType.usizeTy T))) (hXPty' : xsubFn.locals.get xPrevLoc = some (.Int (IntType.usizeTy T))) (hXNty : xsubFn.locals.get xNextLoc = some (.Int (IntType.usizeTy T)))
    (hXcp : xCurLoc ≠ xPrevLoc) (hXcn : xCurLoc ≠ xNextLoc) (hXpn : xPrevLoc ≠ xNextLoc) (hXcr : xCurLoc ≠ xsubFn.ret) (hXpr : xPrevLoc ≠ xsubFn.ret) (hXnr : xNextLoc ≠ xsubFn.ret) (hXca : xCurLoc ∉ xsubFn.args) (hXpa : xPrevLoc ∉ xsubFn.args) (hXna : xNextLoc ∉ xsubFn.args)
    (hXBlk0 : xsubFn.blocks.get xsubFn.start = some xB0) (hXB0s : xB0.statements = xValStmts ++ [.StorageLive xCurLoc, .StorageLive xPrevLoc, .StorageLive xNextLoc]) (hXB0t : xB0.terminator = .Intrinsic .AtomicLoad [.Load (.Local xPtrLoc)] (.Local xCurLoc) (some xBb1)) (hXBlk1 : xsubFn.blocks.get xBb1 = some xB1) (hXB1s : xB1.statements = [.Assign (.Local xNextLoc) (casLoopNextValExpr .Sub xCurLoc xValLoc)]) (hXB1t : xB1.terminator = .Intrinsic .AtomicCompareExchange [.Load (.Local xPtrLoc), .Load (.Local xCurLoc), .Load (.Local xNextLoc)] (.Local xPrevLoc) (some xBb2))
    (hXBlk2 : xsubFn.blocks.get xBb2 = some xB2) (hXB2s : xB2.statements = []) (hXB2t : xB2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.BinOp (.Rel .Eq) (.Load (.Local xPrevLoc)) (.Load (.Local xCurLoc)))) xCases xBb3) (hXCases0 : xCases.get 0 = none) (hXCases1 : xCases.get 1 = some xBb4) (hXBlk3 : xsubFn.blocks.get xBb3 = some xB3) (hXB3s : xB3.statements = [.Assign (.Local xCurLoc) (.Load (.Local xPrevLoc))]) (hXB3t : xB3.terminator = .Goto xBb1) (hXBlk4 : xsubFn.blocks.get xBb4 = some xB4) (hXB4s : xB4.statements = [.Assign (.Local xsubFn.ret) (.Load (.Local xPrevLoc)), .StorageDead xCurLoc, .StorageDead xPrevLoc, .StorageDead xNextLoc]) (hXB4t : xB4.terminator = .Return)
    (hXVal : ValidatableThinSpecialArgs xsubFn xValStmts) (hXab : Align.fromBytes sz.bytes = some atomicAlign) (hXmax : ¬ (sz > Target.maxAtomicSize T)) (hXal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Ref .Immutable atom_pointee)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 1 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ arcHandle N env ptr L id cap γ q v P))
        (fun rv => iprop(∃ prev : Nat, ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
          if prev = 1 then stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗ ▷ P v else arcCredit γ 1)) := by
  let Pre_x : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(∃ argPtrTy argValTy, ⌜args = [(.Ptr ((L.countPtr ptr).widen none), argPtrTy), (.Int 1, argValTy)] ∧ (argPtrTy = .Ptr (.Raw .None) ∨ IsAbiThinTarget (.Ptr (.Raw .None))) ∧ (argValTy = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))⌝ ∗ arcHandle N env ptr L id cap γ q v P)
  let Post_x : MrValue → IProp GF := fun rv => iprop(∃ prev : Nat, ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗ if prev = 1 then stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗ ▷ P v else arcCredit γ 1)
  iapply (live_fn_spec_atomicUsize_fetchSub_arcDrop hwide N env TermPost func asPtrFn subFn asPtrName subName ret a0 a1 a2 t4 t5 t6 t7 ap0 op0 op1 op2 b0 b1 b3 b5 b6 bu1 bu2 b5_stmts b6_stmts
    atom_pointee (.Tuple atom_fields headLay none) sz al variants discr_ty disc ordSz ordAl ptr L id cap γ q v P
    hwf hargs hret hstart hdist4 hdist5 hdist6 hdist7 hfret hfa0 hfa1 hfa2 hft4 hft5 hft6 hft7 hno_e hlay_at hlay_atom hlay_u hfit hcompat_ord
    hbb0 hbb5 hb5 hbb1 hbb6 hb6 hbb3 asPtrPtr opPtr hApPtr hApFrom hApWf hApLoc hApConv (by rw [hApRetLoc]; exact hApRet) hApArgs hApA0 hOpPtr hOpFrom hOpWf hOpLoc hOpConv (by rw [hOpRetLoc]; exact hOpRet) hOpArgs hOpA0 hOpA1 hOpA2)
  isplitr
  · exact live_fn_spec_atomicUsize_as_ptr_arc_closed hwide N env TermPost asPtrFn ucGetFn castFn ucGetName castName apRet ap0 apT2 apT3 ug0 ugRet ug2 ug3 ug4 ug5 ug6 mc0 mcRet mc1 mc2 apB0 apB1 apB3 apB5 apB6 apBu1 apBu2 ugB0 mcB0 apB5_stmts apB6_stmts
      atom_pointee uc_pointee atom_fields headLay ucTupleTy sz al ptr L id cap γ q v P hApWf hApArgs hApRetLoc hApStart hApDist2 hApDist3 hApRet hApA0 hApFt2 hApFt3 hlay_at hlay_uc hinh_uc hlay_atom hfields_ne hf0 hf0_lay hinb_z hlay_u hfit
      hApBb0 hApBb5 hApB5 hApBb1 hApBb6 hApB6 hApBb3 ugPtr mcPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRetLoc hUgStart hUgRet hUgArgs hUgA0 hUgDist2 hUgDist3 hUgDist4 hUgDist5 hUgDist6 hUgFt2 hUgFt3 hUgFt4 hUgFt5 hUgFt6 hUgBb0
      hMcPtr hMcFrom hMcWf hMcLoc hMcConv hMcRetLoc hMcStart hMcDist_ar hMcDist_1r hMcDist_1a hMcDist_2r hMcDist_2a hMcDist_21 hMcRet hMcArgs hMcA0 hMcFt1 hMcFt2 hMcBb0
  · ihave hcas := live_fn_spec_myArc_casLoop_sub_drop hwide N env TermPost xsubFn xPtrLoc xValLoc xCurLoc xPrevLoc xNextLoc (.Ptr (.Raw .None)) xBb1 xBb2 xBb3 xBb4 xCases xValStmts xB0 xB1 xB2 xB3 xB4 ptr L id cap γ q v P sz al atomicAlign
      hXWf hXLoc hXArgs hXPty (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) hXVty hXRty hXCty hXPty' hXNty hXcp hXcn hXpn hXcr hXpr hXnr hXca hXpa hXna
      hXBlk0 hXB0s hXB0t hXBlk1 hXB1s hXB1t hXBlk2 hXB2s hXB2t hXCases0 hXCases1 hXBlk3 hXB3s hXB3t hXBlk4 hXB4s hXB4t
      (fun args _ => validatableSpecialArgs_of_thin xsubFn xValStmts args hXVal) (Ty.layout_eq_ret_of_layout? T (.Int (IntType.usizeTy T)) (.Sized sz al) hlay_u) hXab hXmax hXal
    ihave hsub := live_fn_spec_atomicSub_release hwide env TermPost subFn xsubFn xsubName opRet op0 op1 op2 opT4 opTp opTv xPtrLoc xValLoc opB0 opB1 opBCase opBCall opBAfter opBDead opBRet opBUb opBu opAfterStmts opCases
      variants discr_ty disc ordSz dsz sz ordAl dal al (L.countPtr ptr) 1 Pre_x Post_x hOpWf hOpArgs hOpRetLoc hOpStart hOpDist4 hOpDistp hOpDistv hOpRet hOpA0 hOpA1 hOpA2 hOpFt4 hOpFtp hOpFtv hno_e hlay_u hOpLayD hOpRep hOpSzS
      hOpBb0 hOpBb1 hOpCases hOpCaseGoto hOpBbCall hOpBbAfter hOpBa hOpBbDead hOpBbRet xopPtr hXPtr hXFrom hXWf hXLoc hXConv hXRty hXArgs hXPty hXVty $$ hcas
    iapply (live_fn_spec_wand_ctx env TermPost subFn
      (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 1 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ Pre_x [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T))]))
      (fun args => iprop(⌜args = [(.Ptr ((L.countPtr ptr).widen none), .Ptr (.Raw .None)), (.Int 1, .Int (IntType.usizeTy T)), (.Variant 1 (.Tuple []), .Enum variants discr_ty disc ordSz ordAl)]⌝ ∗ arcHandle N env ptr L id cap γ q v P))
      Post_x Post_x (fun args => by iintro ⟨%ha, Ha⟩; isplitr; { ipureintro; exact ha }; dsimp only [Pre_x]; iexists (.Ptr (.Raw .None)), (.Int (IntType.usizeTy T)); isplitr; { ipureintro; exact ⟨rfl, Or.inl rfl, Or.inl rfl⟩ }; iexact Ha) (fun _ => .rfl))
    iexact hsub

end MyArcCasLoopSpecs
