/-
  High-Level Ergonomic Tactics & CFG-Region Combinators over `LLBC.LivePlaceWP` (`LLBC/LiveTactics.lean`).

  Provides:
  - Section 1: One-step `cfg_region_wp` combinators over `live_place_pts`, `live_place_pts_uninit`,
    `stackSlotTok`, `live_local_slot_res`, and `live_fn_spec`.
  - Section 2: Helper lemmas for `SpecMap` lookup/mutation (`LiveLocalsInv`), integer/bool
    layouts & WF, and `u64`/`u8`/`usize`/`Bool` arithmetic (`evalIntBinOp`, `evalRelOp`).
  - Section 3: Ergonomic Lean 4 tactics (`live_*`) wrapping Sections 1 & 2.
  - Section 4: Self-contained benchmark (`section GcdLiveTacticsTest`) verifying Charon-shaped
    9-block `gcd::gcd`, `minirust_print`, and `gcd::main`.
-/
import Proofs.LLBC.LivePlaceWP
import Proofs.LLBC.LivePlaceExtWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open LLBC.IrisExt

/-! ## Section 1: High-Level One-Step `cfg_region_wp` Combinators -/

section LivePlaceSlotHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]

/-- Pure boolean evaluation of integer relational operators. -/
def evalIntRelBool (op : RelOp) (a b : Int) : Bool :=
  match op with
  | .Eq => decide (a = b)
  | .Ne => decide (a ≠ b)
  | .Lt => decide (a < b)
  | .Le => decide (a ≤ b)
  | .Gt => decide (a > b)
  | .Ge => decide (a ≥ b)
  | .Cmp => false

theorem evalRelOp_compare_int (op : RelOp) (a b : Int) (hne : op ≠ .Cmp) :
    GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) op (compare a b) =
      (.Bool (evalIntRelBool op a b), .Bool) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · have hcmp : compare a b = Ordering.lt := by
      change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = Ordering.lt
      simp [h]
    cases op with
    | Cmp => exact (hne rfl).elim
    | _ =>
      simp [GlobalEnv.evalRelOp, evalIntRelBool, hcmp,
        Int.not_lt.mpr (Int.le_of_lt h), Int.le_of_lt h, Int.ne_of_lt h, h]
  · have hcmp : compare a a = Ordering.eq := by
      change (if a < a then Ordering.lt else if a = a then Ordering.eq else Ordering.gt) = Ordering.eq
      simp
    cases op with
    | Cmp => exact (hne rfl).elim
    | _ => simp [GlobalEnv.evalRelOp, evalIntRelBool]
  · have hcmp : compare a b = Ordering.gt := by
      change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = Ordering.gt
      simp [Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h]
    cases op with
    | Cmp => exact (hne rfl).elim
    | _ =>
      simp [GlobalEnv.evalRelOp, evalIntRelBool, hcmp,
        Int.not_le.mpr h, Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h,
        Int.le_of_lt h, h]

theorem live_place_pts_extract_val_valid (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      live_place_pts T env p dq v ty ∗ val_valid T env v ty := by
  iintro Hlive
  icases live_place_pts_decode env p dq v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  · iexact Hv

/-- Package `stackSlotTok` and `live_place_pts_uninit` into `live_local_slot_res`. -/
theorem live_local_slot_res_of_uninit (env : GlobalEnv (BasicMem T)) (fn : Function)
    (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hfty : fn.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      live_local_slot_res T env fn (loc, ptr) := by
  iintro ⟨Htok, Hun⟩
  unfold live_local_slot_res
  iexists id, sz, al, ty
  isplitr; · ipureintro; exact ⟨hfty, hlay, hprov⟩
  iframe Htok Hun

/-- Package `stackSlotTok` and initialized `live_place_pts` into `live_local_slot_res`. -/
theorem live_local_slot_res_of_pts (env : GlobalEnv (BasicMem T)) (fn : Function)
    (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (sz : Size) (al : Align) (v : MrValue) (ty : Ty)
    (hfty : fn.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      live_local_slot_res T env fn (loc, ptr) := by
  iintro ⟨Htok, Hpts⟩
  iapply live_local_slot_res_of_uninit env fn loc ptr id sz al ty hfty hlay hprov
  isplitl [Htok]; · iexact Htok
  iapply live_place_pts_to_uninit env _ (.own 1) v ty $$ Hpts

/-- Extract `(stackSlotTok ∗ live_place_pts_uninit)` from `live_frame_ret_pts`. -/
theorem live_frame_ret_pts_unpack (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (ret_ty : Ty) (sz : Size) (al : Align)
    (hlay : ret_ty.layout? T = some (.Sized sz al)) :
    live_frame_ret_pts T env frame ret_ptr ret_ty ⊢@{IProp GF}
      ∃ id,
        ⌜frame.locals.get frame.func.ret = some ret_ptr ∧
          ret_ptr.provenance = some (id, ()) ∧
          0 < ret_ptr.addr ∧ al.isAligned ret_ptr.addr = true ∧
          SpecInt.inBounds (ret_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        stackSlotTok T id .Stack ret_ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty := by
  unfold live_frame_ret_pts
  iintro ⟨%id, %sz', %al', %⟨hget, hprov, hpos, hal, hlay', hinb⟩, Htok, Hun⟩
  have hszal : sz' = sz ∧ al' = al := by
    rw [hlay] at hlay'; exact LayoutStrategy.Sized.inj (Option.some.inj hlay'.symm)
  rcases hszal with ⟨rfl, rfl⟩
  iexists id
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal, hinb⟩
  iframe Htok Hun

/-- Extract `(stackSlotTok ∗ live_place_pts)` from `live_frame_arg_pts`. -/
theorem live_frame_arg_pts_unpack (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (arg_ty callee_ty : Ty)
    (sz : Size) (al : Align)
    (hfty : frame.func.locals.get loc = some callee_ty)
    (hlay : callee_ty.layout? T = some (.Sized sz al)) :
    live_frame_arg_pts T env frame (loc, ptr, (v, arg_ty)) ⊢@{IProp GF}
      ∃ id,
        ⌜frame.locals.get loc = some ptr ∧
          checkAbiCompatibility arg_ty callee_ty = .ret true ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧ al.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        stackSlotTok T id .Stack ptr.addr sz al ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v arg_ty := by
  unfold live_frame_arg_pts
  iintro ⟨%id, %sz', %al', %cty, %⟨hloc, hfty', hcompat, hprov, hpos, hal, hlay', hinb⟩, Htok, Hpts⟩
  have hcty' : cty = callee_ty := Option.some.inj (hfty'.symm.trans hfty)
  subst cty
  have hszal : sz' = sz ∧ al' = al := by
    rw [hlay] at hlay'; exact LayoutStrategy.Sized.inj (Option.some.inj hlay'.symm)
  rcases hszal with ⟨rfl, rfl⟩
  iexists id
  isplitr; · ipureintro; exact ⟨hloc, hcompat, hprov, hpos, hal, hinb⟩
  iframe Htok Hpts

end LivePlaceSlotHelpers

section LiveCfgCombinators

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

/-- Standard unsigned 8-bit integer type (`u8`). -/
abbrev u8IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }

/-- Enter a `live_fn_wp` goal as a `cfg_region_wp` goal over `func.start`. -/
theorem live_fn_wp_enter (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (Henter : ∀ callee_fr ret_ptr arg_ptrs args callee_ret_ty,
      st = .Enabled → func.locals.get func.ret = some callee_ret_ty → callee_fr.func = func →
      callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr →
      callee_fr.next_block = func.start → callee_fr.next_stmt = 0 → callee_fr.extra = () →
      List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) →
      func.args.length = args.length → arg_ptrs.length = args.length →
      LLBC.IrisExt.specMapSorted callee_fr.locals →
      Pre args ∗ live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗
        live_frame_args_pts T env callee_fr func.args arg_ptrs args ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ⊢
        cfg_region_wp env TermPost tid
          (fun _bb th' => iprop(∃ ret_val caller_th',
            ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock nb = .ret caller_th' ∧ th' = caller_th'⌝ ∗
            Post ret_val ∗
            live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} live_fn_wp env TermPost func Pre Post tid callers caller_fr nb ub caller_ret_ptr st up := by
  unfold live_fn_wp
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
    Hpre Hret Hargs Hdst Hcont
  subst hst
  have hstack_eq : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by simp [List.append_assoc]
  rw [hstack_eq]
  iapply (cfg_region_wp_adequacy env TermPost tid _
    { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
  isplitl [Hpre Hret Hargs Hdst]
  · iapply (Henter callee_fr ret_ptr arg_ptrs args callee_ret_ty rfl hret_ty hfn hpop hnb hns hex hperm hlen1 hlen2 hsorted)
    iframe Hpre Hret Hargs Hdst
  · iintro %bb %th' %_ ⟨%ret_val, %caller_th', ⟨%hjmp, %hth'⟩, Hpost, Hpts⟩; subst hth'
    iapply Hcont $$ [] Hpost Hpts; ipureintro; exact hjmp

/-! ### 1.1 `StorageLive` & `StorageDead` Combinators -/

/-- Step `Statement.StorageLive loc` on a fresh local, producing `stackSlotTok` + `live_place_pts_uninit`. -/
theorem live_wp_storageLive_fresh (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized size align))
    (hget : fr.locals.get loc = none) (hsz : Target.validSize T size = true) :
    ▷ (∀ id addr,
        ⌜addr > 0 ∧ align.isAligned addr = true ∧
          SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
        stackSlotTok T id .Stack addr size align -∗
        live_place_pts_uninit T env
          { ptr := ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
            aligned := true } (.own 1) ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with
              locals := fr.locals.insertOnly loc ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)),
              next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hidx : fr.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hrem : fr.locals.remove loc = (none, fr.locals) := specMap_remove_none_of_get_none fr.locals loc hget
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.StorageLive loc) hblk hne hstmt _ ?_
  iintro Hcont
  ihave Hsl := iwp_evalStatement_storageLive_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc ty size align fr.locals rfl hidx hlay hrem hsz $$ []
  · itrivial
  iapply wpi_wand $$ Hsl
  iintro %th1 ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, Htok, Hun⟩; subst hth
  iexists callers, { fr with locals := fr.locals.insertOnly loc { addr := addr, provenance := some (id, ()) } }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only; iapply Hcont $$ %id %addr [] Htok Hun; ipureintro; exact ⟨hgt, hal, hinb⟩

/-- Step `Statement.StorageLive loc` reusing an existing uninitialized slot (`fr.locals.get loc = some old_ptr`). -/
theorem live_wp_storageLive_reuse_uninit (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) (hloc : fr.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    ▷ (stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ∗
        (∀ new_id new_ptr,
          ⌜new_ptr.provenance = some (new_id, ()) ∧ 0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++
                [{ fr with locals := (fr.locals.remove loc).2.insertOnly loc new_ptr, next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.StorageLive loc) hblk hne hstmt _ ?_
  iintro ⟨Htok, Hun, Hcont⟩
  ihave Hsl := iwp_evalStatement_storageLive_reuse_uninit_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc ty sz al old_ptr old_id rfl hfty hlay hwf hloc hprov $$ [Htok Hun]
  · iframe Htok Hun
  iapply wpi_wand $$ Hsl
  iintro %th1 ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hth⟩, Htok', Hun'⟩; subst hth
  iexists callers, { fr with locals := (fr.locals.remove loc).2.insertOnly loc new_ptr }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only; iapply Hcont $$ %new_id %new_ptr [] Htok' Hun'; ipureintro; exact ⟨hnp, hgt, hal, hinb⟩

/-- Step `Statement.StorageLive loc` reusing an existing initialized slot (`fr.locals.get loc = some old_ptr`). -/
theorem live_wp_storageLive_reuse (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) (hloc : fr.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    ▷ (stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
        live_place_pts T env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ∗
        (∀ new_id new_ptr,
          ⌜new_ptr.provenance = some (new_id, ()) ∧ 0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++
                [{ fr with locals := (fr.locals.remove loc).2.insertOnly loc new_ptr, next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_storageLive_reuse_uninit env TermPost tid exits callers fr up blk loc ty sz al
    old_ptr old_id hblk hne hstmt hfty hlay hwf hloc hprov)
  inext; icases Hpre with ⟨Htok, Hpts, Hcont⟩
  isplitl [Htok]; · iexact Htok
  isplitl [Hpts]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old ty $$ Hpts
  · iexact Hcont

/-- Step `Statement.StorageDead loc`, consuming `stackSlotTok` + `live_place_pts_uninit`. -/
theorem live_wp_storageDead_uninit (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (id : AllocId)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized size align))
    (hrem : fr.locals.remove loc = (some ptr, locals')) (hprov : ptr.provenance = some (id, ())) :
    ▷ (stackSlotTok T id .Stack ptr.addr size align ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }],
            state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hidx : fr.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.StorageDead loc) hblk hne hstmt _ ?_
  iintro ⟨Htok, Hun, Hcont⟩
  ihave Hsd := iwp_evalStatement_storageDead_uninit_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc ty size align ptr locals' id rfl hidx hlay hrem hprov $$ [Htok Hun]
  · iframe Htok Hun
  iapply wpi_wand $$ Hsd; iintro %th1 %hth; subst hth
  iexists callers, { fr with locals := locals' }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexact Hcont

/-- Step `Statement.StorageDead loc`, consuming `stackSlotTok` + initialized `live_place_pts`. -/
theorem live_wp_storageDead (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (id : AllocId) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized size align))
    (hrem : fr.locals.remove loc = (some ptr, locals')) (hprov : ptr.provenance = some (id, ())) :
    ▷ (stackSlotTok T id .Stack ptr.addr size align ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }],
            state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_storageDead_uninit env TermPost tid exits callers fr up blk loc ty size align
    ptr locals' id hblk hne hstmt hfty hlay hrem hprov)
  inext; icases Hpre with ⟨Htok, Hpts, Hcont⟩
  isplitl [Htok]; · iexact Htok
  isplitl [Hpts]; · iapply live_place_pts_to_uninit env _ (.own 1) v ty $$ Hpts
  · iexact Hcont

/-- Step `Statement.StorageDead loc`, consuming `live_local_slot_res T env fr.func (loc, ptr)`. -/
theorem live_wp_storageDead_slot_res (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hrem : fr.locals.remove loc = (some ptr, locals')) :
    ▷ (live_local_slot_res T env fr.func (loc, ptr) ∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }],
            state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.StorageDead loc) hblk hne hstmt _ ?_
  iintro ⟨Hres, Hcont⟩; iunfold live_local_slot_res at Hres
  icases Hres with ⟨%id, %sz, %al, %ty, ⟨%hfty, %hlay, %hprov⟩, Htok, Hun⟩
  have hidx : fr.func.locals.indexAtM loc = .ret ty := by dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  ihave Hsd := iwp_evalStatement_storageDead_uninit_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc ty sz al ptr locals' id rfl hidx hlay hrem hprov $$ [Htok Hun]
  · iframe Htok Hun
  iapply wpi_wand $$ Hsd; iintro %th1 %hth; subst hth
  iexists callers, { fr with locals := locals' }; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexact Hcont

/-! ### 1.2 `Validate` Combinator -/

/-- Step `Statement.Validate (.Local loc) fnEntry` for any `noSafePtrs` local, preserving `live_place_pts`. -/
theorem live_wp_validate_local_noSafePtrs (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (fnEntry : Bool) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.Validate (.Local loc) fnEntry) hblk hne hstmt _ ?_
  iintro ⟨Hlive, Hcont⟩
  iapply (iwp_evalStatement_validate_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Local loc) fnEntry _
    iprop(live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ?_)
  · iintro ⟨Hlive', Hcont'⟩
    ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget $$ []
    · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres
    rcases res with ⟨⟨p', ty'⟩, th1⟩; rcases Prod.mk.inj hres.symm with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
    icases live_place_pts_extract_val_valid env _ (.own 1) v ty $$ Hlive' with ⟨Hlive3, #Hv⟩
    iexists v, (val_valid T env v ty)
    isplitr
    · ipureintro; refine ⟨hwf, hwide, ⟨callers, fr, rfl⟩, ?_⟩
      iintro #Hv'
      ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv'
      iapply wpi_wand $$ Hdf; iintro %u _; cases u; iexact Hv'
    isplitl [Hlive3]; · iexact Hlive3
    isplitr [Hcont']; · iexact Hv
    iintro ⟨Hlive4, _⟩; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply Hcont' $$ Hlive4
  · iframe Hlive Hcont

/-! ### 1.3 `Assign` Combinators -/

/-- Generic helper for `Statement.Assign (.Local dst) src` into uninitialized `dst`. -/
private theorem live_wp_assign_local_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (src : ValueExpr) (dst_ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) src))
    (hfty : fr.func.locals.get dst = some dst_ty) (hget : fr.locals.get dst = some ptr)
    (hwf : dst_ty.Wf T env.prog) (P : IProp GF)
    (hsrc : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env src).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((v, ty_src), th2) => iprop(⌜ty_src = dst_ty ∧
          th2 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
        val_valid T env v dst_ty ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v dst_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) }}) :
    ▷ (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) dst_ty ∗ P) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.Assign (.Local dst) src) hblk hne hstmt _ ?_
  iintro ⟨Hun, HP⟩
  iapply (iwp_evalStatement_assign_uninit_live (threadWP env TermPost) NoErrPost tid self env
    (.Local dst) src _ iprop(live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) dst_ty ∗ P))
  · iintro ⟨Hun', HP'⟩
    ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
      self env dst fr dst_ty ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget $$ []
    · itrivial
    iapply wpi_wand $$ Hpl; iintro %res1 %hres1
    rcases res1 with ⟨⟨p', ty'⟩, th1⟩; rcases Prod.mk.inj hres1 with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
    ihave Hval := hsrc $$ HP'; iapply wpi_wand $$ Hval
    iintro %res2 ⟨%⟨hty_eq, hth2⟩, #Hv, Hcont⟩; rcases res2 with ⟨⟨v, ty_src⟩, th2⟩; subst hty_eq hth2
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf⟩
    isplitl [Hun']; · iexact Hun'
    isplitr [Hcont]; · iexact Hv
    iintro Hpts; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply Hcont $$ Hpts
  · iframe Hun HP

/-- Step `Statement.Assign (.Local dst) (.Constant (.Int c) (.Int it))` into uninitialized `dst`. -/
theorem live_wp_assign_const_int_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (c : Int) (it : IntType) (ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Constant (.Int c) (.Int it))))
    (hfty : fr.func.locals.get dst = some (.Int it)) (hget : fr.locals.get dst = some ptr)
    (hwf : (Ty.Int it).Wf T env.prog) (hrep : it.canRepresent c = true) :
    ▷ (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int c) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst
    (.Constant (.Int c) (.Int it)) (.Int it) ptr hblk hne hstmt hfty hget hwf _ ?_
  iintro Hcont
  ihave Hval := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env c (.Int it) $$ []
  · itrivial
  iapply wpi_wand $$ Hval; iintro %res %hres
  rcases res with ⟨⟨v, ty⟩, th2⟩; rcases Prod.mk.inj hres with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [Hcont]; · unfold val_valid; ipureintro; exact hrep
  iexact Hcont

/-- Step `Statement.Assign (.Local dst) (.Constant (.Int c) (.Int it))` overwriting initialized `dst`. -/
theorem live_wp_assign_const_int (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (c : Int) (it : IntType)
    (ptr : ThinPointer (BasicProvenance Unit)) (v_old : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Constant (.Int c) (.Int it))))
    (hfty : fr.func.locals.get dst = some (.Int it)) (hget : fr.locals.get dst = some ptr)
    (hwf : (Ty.Int it).Wf T env.prog) (hrep : it.canRepresent c = true) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v_old (.Int it) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int c) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_const_int_uninit hwide env TermPost tid exits callers fr up blk dst c it ptr hblk hne hstmt hfty hget hwf hrep)
  inext; icases Hpre with ⟨Hpts, Hcont⟩
  isplitl [Hpts]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old (.Int it) $$ Hpts
  · iexact Hcont

/-- Step `Statement.Assign (.Local dst) (.Constant (.Bool b) .Bool)` into uninitialized `dst`. -/
theorem live_wp_assign_const_bool_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (b : Bool) (ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Constant (.Bool b) .Bool)))
    (hfty : fr.func.locals.get dst = some .Bool) (hget : fr.locals.get dst = some ptr)
    (hwf : Ty.Bool.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) .Bool ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst (.Constant (.Bool b) .Bool) .Bool ptr hblk hne hstmt hfty hget hwf _ ?_
  iintro Hcont
  ihave Hval := iwp_evalValue_constant_bool (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env b .Bool $$ []
  · itrivial
  iapply wpi_wand $$ Hval; iintro %res %hres
  rcases res with ⟨⟨v, ty⟩, th2⟩; rcases Prod.mk.inj hres with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [Hcont]; · unfold val_valid; ipureintro; trivial
  iexact Hcont

/-- Step `Statement.Assign (.Local dst) (.Tuple [] unitTy)` into uninitialized `dst`. -/
theorem live_wp_assign_unit_tuple_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [] unitTy)))
    (hfty : fr.func.locals.get dst = some unitTy) (hget : fr.locals.get dst = some ptr)
    (hwf : unitTy.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) unitTy ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) unitValue unitTy -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst (.Tuple [] unitTy) unitTy ptr hblk hne hstmt hfty hget hwf _ ?_
  refine iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env [] unitTy _ _ ?_
  iintro Hcont
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []
  · itrivial
  iapply wpi_wand $$ Hnil; iintro %res %hres; rcases res with ⟨vs, th2⟩; rcases Prod.mk.inj hres.symm with ⟨rfl, rfl⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [Hcont]; · unfold val_valid unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  · have hunit : (Value.Tuple [] : MrValue) = unitValue := rfl; rw [hunit]; iexact Hcont

/-- Step `Statement.Assign (.Local dst) (.Tuple [] unitTy)` overwriting initialized `dst`. -/
theorem live_wp_assign_unit_tuple (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (ptr : ThinPointer (BasicProvenance Unit)) (v_old : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [] unitTy)))
    (hfty : fr.func.locals.get dst = some unitTy) (hget : fr.locals.get dst = some ptr)
    (hwf : unitTy.Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v_old unitTy ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) unitValue unitTy -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_unit_tuple_uninit hwide env TermPost tid exits callers fr up blk dst ptr hblk hne hstmt hfty hget hwf)
  inext; icases Hpre with ⟨Hpts, Hcont⟩
  isplitl [Hpts]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old unitTy $$ Hpts
  · iexact Hcont

/-- Step `Statement.Assign (.Local dst) (.Load (.Local src))` into uninitialized `dst`. -/
theorem live_wp_assign_load_local_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (ty : Ty)
    (ptr_dst ptr_src : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Local src))))
    (hfty_dst : fr.func.locals.get dst = some ty) (hfty_src : fr.func.locals.get src = some ty)
    (hget_dst : fr.locals.get dst = some ptr_dst) (hget_src : fr.locals.get src = some ptr_src)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts_uninit T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) ty ∗
        live_place_pts T env { ptr := ptr_src.widen none, aligned := true } dq v ty ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v ty -∗
          live_place_pts T env { ptr := ptr_src.widen none, aligned := true } dq v ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst (.Load (.Local src)) ty ptr_dst hblk hne hstmt hfty_dst hget_dst hwf _ ?_
  iintro ⟨Hsrc, Hcont⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src ty ptr_src dq v
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty_src hget_src hwf hno $$ Hsrc
  iapply wpi_wand $$ Hld; iintro %res ⟨%hres, Hsrc'⟩
  rcases res with ⟨⟨v', ty'⟩, th2⟩; rcases Prod.mk.inj hres.symm with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  icases live_place_pts_extract_val_valid env _ dq v ty $$ Hsrc' with ⟨Hsrc'', #Hv⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [Hsrc'' Hcont]; · iexact Hv
  iintro Hdst'; iapply Hcont $$ Hdst' Hsrc''

/-- Step `Statement.Assign (.Local dst) (.Load (.Local src))` overwriting initialized `dst`. -/
theorem live_wp_assign_load_local (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (ty : Ty)
    (ptr_dst ptr_src : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v_old v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Local src))))
    (hfty_dst : fr.func.locals.get dst = some ty) (hfty_src : fr.func.locals.get src = some ty)
    (hget_dst : fr.locals.get dst = some ptr_dst) (hget_src : fr.locals.get src = some ptr_src)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v_old ty ∗
        live_place_pts T env { ptr := ptr_src.widen none, aligned := true } dq v ty ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v ty -∗
          live_place_pts T env { ptr := ptr_src.widen none, aligned := true } dq v ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid exits callers fr up blk dst src ty
    ptr_dst ptr_src dq v hblk hne hstmt hfty_dst hfty_src hget_dst hget_src hwf hno)
  inext; icases Hpre with ⟨Hdst, Hsrc, Hcont⟩
  isplitl [Hdst]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old ty $$ Hdst
  · iframe Hsrc Hcont

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Load (.Local l2)))`
    into uninitialized `dst`. -/
theorem live_wp_assign_binop_int_ll_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : IntBinOp) (l1 l2 : LocalName) (it : IntType)
    (ptr_dst ptr1 ptr2 : ThinPointer (BasicProvenance Unit)) (dq1 dq2 : DFrac) (v1 v2 res : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Load (.Local l2)))))
    (hfty_dst : fr.func.locals.get dst = some (.Int it)) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hfty2 : fr.func.locals.get l2 = some (.Int it)) (hget_dst : fr.locals.get dst = some ptr_dst)
    (hget1 : fr.locals.get l1 = some ptr1) (hget2 : fr.locals.get l2 = some ptr2)
    (hwf : (Ty.Int it).Wf T env.prog) (hev : GlobalEnv.evalIntBinOp op v1 v2 it = .ret (.ok res)) :
    ▷ (live_place_pts_uninit T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int it) ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst
    (.BinOp (.Int op) (.Load (.Local l1)) (.Load (.Local l2))) (.Int it) ptr_dst hblk hne hstmt hfty_dst hget_dst hwf _ ?_
  refine iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env op (.Load (.Local l1)) (.Load (.Local l2)) _ _ ?_
  iintro ⟨H1', H2', Hcont'⟩
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr l1 (.Int it) ptr1 dq1 (.Int v1)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty1 hget1 hwf hno $$ H1'
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1''⟩
  rcases res1 with ⟨⟨lv, lty⟩, th_l1⟩; rcases Prod.mk.inj hres1.symm with ⟨hvt1, rfl⟩; rcases Prod.mk.inj hvt1 with ⟨rfl, rfl⟩
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr l2 (.Int it) ptr2 dq2 (.Int v2)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty2 hget2 hwf hno $$ H2'
  iapply wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, H2''⟩
  rcases res2 with ⟨⟨rv, rty⟩, th_l2⟩; rcases Prod.mk.inj hres2.symm with ⟨hvt2, rfl⟩; rcases Prod.mk.inj hvt2 with ⟨rfl, rfl⟩
  icases live_place_pts_extract_val_valid env _ dq1 (.Int v1) (.Int it) $$ H1'' with ⟨H1''', #Hv1⟩
  have hval_unfold : val_valid T env (.Int v1) (.Int it) ⊢@{IProp GF} ⌜it.canRepresent v1 = true⌝ := by unfold val_valid; dsimp only; exact .rfl
  icases hval_unfold $$ Hv1 with %hv1; unfold IntType.canRepresent at hv1
  have hpos : 0 < it.size.raw := specInt_inBounds_pos_raw hv1
  iexists v1, v2, res, it
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hev⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [H1''' H2'' Hcont']
  · have hvv : ⊢@{IProp GF} val_valid T env (.Int (it.bringInBounds res)) (.Int it) := by
      unfold val_valid IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds res it.signed it.size hpos
    iapply hvv
  · iintro Hdst'; iapply Hcont' $$ Hdst' H1''' H2''

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Load (.Local l2)))`
    overwriting initialized `dst`. -/
theorem live_wp_assign_binop_int_ll (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : IntBinOp) (l1 l2 : LocalName) (it : IntType)
    (ptr_dst ptr1 ptr2 : ThinPointer (BasicProvenance Unit)) (dq1 dq2 : DFrac) (v_old : MrValue) (v1 v2 res : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Load (.Local l2)))))
    (hfty_dst : fr.func.locals.get dst = some (.Int it)) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hfty2 : fr.func.locals.get l2 = some (.Int it)) (hget_dst : fr.locals.get dst = some ptr_dst)
    (hget1 : fr.locals.get l1 = some ptr1) (hget2 : fr.locals.get l2 = some ptr2)
    (hwf : (Ty.Int it).Wf T env.prog) (hev : GlobalEnv.evalIntBinOp op v1 v2 it = .ret (.ok res)) :
    ▷ (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v_old (.Int it) ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_binop_int_ll_uninit hwide env TermPost tid exits callers fr up blk
    dst op l1 l2 it ptr_dst ptr1 ptr2 dq1 dq2 v1 v2 res hblk hne hstmt hfty_dst hfty1 hfty2 hget_dst hget1 hget2 hwf hev)
  inext; icases Hpre with ⟨Hdst, H1, H2, Hcont⟩
  isplitl [Hdst]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old (.Int it) $$ Hdst
  · iframe H1 H2 Hcont

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))`
    into uninitialized `dst`. -/
theorem live_wp_assign_binop_int_lc_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : IntBinOp) (l1 : LocalName) (c : Int) (it : IntType)
    (ptr_dst ptr1 : ThinPointer (BasicProvenance Unit)) (dq1 : DFrac) (v1 res : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))))
    (hfty_dst : fr.func.locals.get dst = some (.Int it)) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hget_dst : fr.locals.get dst = some ptr_dst) (hget1 : fr.locals.get l1 = some ptr1)
    (hwf : (Ty.Int it).Wf T env.prog) (hev : GlobalEnv.evalIntBinOp op v1 c it = .ret (.ok res)) :
    ▷ (live_place_pts_uninit T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int it) ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst
    (.BinOp (.Int op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it))) (.Int it) ptr_dst hblk hne hstmt hfty_dst hget_dst hwf _ ?_
  refine iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env op (.Load (.Local l1)) (.Constant (.Int c) (.Int it)) _ _ ?_
  iintro ⟨H1', Hcont'⟩
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr l1 (.Int it) ptr1 dq1 (.Int v1)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty1 hget1 hwf hno $$ H1'
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1''⟩
  rcases res1 with ⟨⟨lv, lty⟩, th_l1⟩; rcases Prod.mk.inj hres1.symm with ⟨hvt1, rfl⟩; rcases Prod.mk.inj hvt1 with ⟨rfl, rfl⟩
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env c (.Int it) $$ []
  · itrivial
  iapply wpi_wand $$ Hc; iintro %res_c %hres_c
  rcases res_c with ⟨⟨rv, rty⟩, th_c⟩; rcases Prod.mk.inj hres_c.symm with ⟨hvt2, rfl⟩; rcases Prod.mk.inj hvt2 with ⟨rfl, rfl⟩
  icases live_place_pts_extract_val_valid env _ dq1 (.Int v1) (.Int it) $$ H1'' with ⟨H1''', #Hv1⟩
  have hval_unfold : val_valid T env (.Int v1) (.Int it) ⊢@{IProp GF} ⌜it.canRepresent v1 = true⌝ := by unfold val_valid; dsimp only; exact .rfl
  icases hval_unfold $$ Hv1 with %hv1; unfold IntType.canRepresent at hv1
  have hpos : 0 < it.size.raw := specInt_inBounds_pos_raw hv1
  iexists v1, c, res, it
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hev⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [H1''' Hcont']
  · have hvv : ⊢@{IProp GF} val_valid T env (.Int (it.bringInBounds res)) (.Int it) := by
      unfold val_valid IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds res it.signed it.size hpos
    iapply hvv
  · iintro Hdst'; iapply Hcont' $$ Hdst' H1'''

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))`
    overwriting initialized `dst`. -/
theorem live_wp_assign_binop_int_lc (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : IntBinOp) (l1 : LocalName) (c : Int) (it : IntType)
    (ptr_dst ptr1 : ThinPointer (BasicProvenance Unit)) (dq1 : DFrac) (v_old : MrValue) (v1 res : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))))
    (hfty_dst : fr.func.locals.get dst = some (.Int it)) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hget_dst : fr.locals.get dst = some ptr_dst) (hget1 : fr.locals.get l1 = some ptr1)
    (hwf : (Ty.Int it).Wf T env.prog) (hev : GlobalEnv.evalIntBinOp op v1 c it = .ret (.ok res)) :
    ▷ (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v_old (.Int it) ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_binop_int_lc_uninit hwide env TermPost tid exits callers fr up blk
    dst op l1 c it ptr_dst ptr1 dq1 v1 res hblk hne hstmt hfty_dst hfty1 hget_dst hget1 hwf hev)
  inext; icases Hpre with ⟨Hdst, H1, Hcont⟩
  isplitl [Hdst]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old (.Int it) $$ Hdst
  · iframe H1 Hcont

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Load (.Local l2)))`
    into uninitialized `dst`. -/
theorem live_wp_assign_binop_rel_ll_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : RelOp) (l1 l2 : LocalName) (it : IntType)
    (ptr_dst ptr1 ptr2 : ThinPointer (BasicProvenance Unit)) (dq1 dq2 : DFrac) (v1 v2 : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Load (.Local l2)))))
    (hfty_dst : fr.func.locals.get dst = some .Bool) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hfty2 : fr.func.locals.get l2 = some (.Int it)) (hget_dst : fr.locals.get dst = some ptr_dst)
    (hget1 : fr.locals.get l1 = some ptr1) (hget2 : fr.locals.get l2 = some ptr2)
    (hwf_bool : Ty.Bool.Wf T env.prog) (hwf_it : (Ty.Int it).Wf T env.prog) (hne_cmp : op ≠ .Cmp) :
    ▷ (live_place_pts_uninit T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) .Bool ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Bool (evalIntRelBool op v1 v2)) .Bool -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst
    (.BinOp (.Rel op) (.Load (.Local l1)) (.Load (.Local l2))) .Bool ptr_dst hblk hne hstmt hfty_dst hget_dst hwf_bool _ ?_
  refine iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env op (.Load (.Local l1)) (.Load (.Local l2)) _ _ ?_
  iintro ⟨H1', H2', Hcont'⟩
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr l1 (.Int it) ptr1 dq1 (.Int v1)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty1 hget1 hwf_it hno $$ H1'
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1''⟩
  rcases res1 with ⟨⟨lv, lty⟩, th_l1⟩; rcases Prod.mk.inj hres1.symm with ⟨hvt1, rfl⟩; rcases Prod.mk.inj hvt1 with ⟨rfl, rfl⟩
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr l2 (.Int it) ptr2 dq2 (.Int v2)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty2 hget2 hwf_it hno $$ H2'
  iapply wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, H2''⟩
  rcases res2 with ⟨⟨rv, rty⟩, th_l2⟩; rcases Prod.mk.inj hres2.symm with ⟨hvt2, rfl⟩; rcases Prod.mk.inj hvt2 with ⟨rfl, rfl⟩
  iexists it, v1, v2; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  rw [evalRelOp_compare_int op v1 v2 hne_cmp]; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [H1'' H2'' Hcont']; · unfold val_valid; ipureintro; trivial
  iintro Hdst'; iapply Hcont' $$ Hdst' H1'' H2''

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Load (.Local l2)))`
    overwriting initialized `dst`. -/
theorem live_wp_assign_binop_rel_ll (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : RelOp) (l1 l2 : LocalName) (it : IntType)
    (ptr_dst ptr1 ptr2 : ThinPointer (BasicProvenance Unit)) (dq1 dq2 : DFrac) (v_old : MrValue) (v1 v2 : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Load (.Local l2)))))
    (hfty_dst : fr.func.locals.get dst = some .Bool) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hfty2 : fr.func.locals.get l2 = some (.Int it)) (hget_dst : fr.locals.get dst = some ptr_dst)
    (hget1 : fr.locals.get l1 = some ptr1) (hget2 : fr.locals.get l2 = some ptr2)
    (hwf_bool : Ty.Bool.Wf T env.prog) (hwf_it : (Ty.Int it).Wf T env.prog) (hne_cmp : op ≠ .Cmp) :
    ▷ (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v_old .Bool ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Bool (evalIntRelBool op v1 v2)) .Bool -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          live_place_pts T env { ptr := ptr2.widen none, aligned := true } dq2 (.Int v2) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_binop_rel_ll_uninit hwide env TermPost tid exits callers fr up blk
    dst op l1 l2 it ptr_dst ptr1 ptr2 dq1 dq2 v1 v2 hblk hne hstmt hfty_dst hfty1 hfty2 hget_dst hget1 hget2 hwf_bool hwf_it hne_cmp)
  inext; icases Hpre with ⟨Hdst, H1, H2, Hcont⟩
  isplitl [Hdst]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old .Bool $$ Hdst
  · iframe H1 H2 Hcont

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))`
    into uninitialized `dst`. -/
theorem live_wp_assign_binop_rel_lc_uninit (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : RelOp) (l1 : LocalName) (c : Int) (it : IntType)
    (ptr_dst ptr1 : ThinPointer (BasicProvenance Unit)) (dq1 : DFrac) (v1 : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))))
    (hfty_dst : fr.func.locals.get dst = some .Bool) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hget_dst : fr.locals.get dst = some ptr_dst) (hget1 : fr.locals.get l1 = some ptr1)
    (hwf_bool : Ty.Bool.Wf T env.prog) (hwf_it : (Ty.Int it).Wf T env.prog) (hne_cmp : op ≠ .Cmp) :
    ▷ (live_place_pts_uninit T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) .Bool ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Bool (evalIntRelBool op v1 c)) .Bool -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  refine live_wp_assign_local_uninit hwide env TermPost tid exits callers fr up blk dst
    (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it))) .Bool ptr_dst hblk hne hstmt hfty_dst hget_dst hwf_bool _ ?_
  refine iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env op (.Load (.Local l1)) (.Constant (.Int c) (.Int it)) _ _ ?_
  iintro ⟨H1', Hcont'⟩
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr l1 (.Int it) ptr1 dq1 (.Int v1)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty1 hget1 hwf_it hno $$ H1'
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1''⟩
  rcases res1 with ⟨⟨lv, lty⟩, th_l1⟩; rcases Prod.mk.inj hres1.symm with ⟨hvt1, rfl⟩; rcases Prod.mk.inj hvt1 with ⟨rfl, rfl⟩
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env c (.Int it) $$ []
  · itrivial
  iapply wpi_wand $$ Hc; iintro %res_c %hres_c
  rcases res_c with ⟨⟨rv, rty⟩, th_c⟩; rcases Prod.mk.inj hres_c.symm with ⟨hvt2, rfl⟩; rcases Prod.mk.inj hvt2 with ⟨rfl, rfl⟩
  iexists it, v1, c; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  rw [evalRelOp_compare_int op v1 c hne_cmp]; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr [H1'' Hcont']; · unfold val_valid; ipureintro; trivial
  iintro Hdst'; iapply Hcont' $$ Hdst' H1''

/-- Step `Statement.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))`
    overwriting initialized `dst`. -/
theorem live_wp_assign_binop_rel_lc (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : RelOp) (l1 : LocalName) (c : Int) (it : IntType)
    (ptr_dst ptr1 : ThinPointer (BasicProvenance Unit)) (dq1 : DFrac) (v_old : MrValue) (v1 : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))))
    (hfty_dst : fr.func.locals.get dst = some .Bool) (hfty1 : fr.func.locals.get l1 = some (.Int it))
    (hget_dst : fr.locals.get dst = some ptr_dst) (hget1 : fr.locals.get l1 = some ptr1)
    (hwf_bool : Ty.Bool.Wf T env.prog) (hwf_it : (Ty.Int it).Wf T env.prog) (hne_cmp : op ≠ .Cmp) :
    ▷ (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v_old .Bool ∗
        live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Bool (evalIntRelBool op v1 c)) .Bool -∗
          live_place_pts T env { ptr := ptr1.widen none, aligned := true } dq1 (.Int v1) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (live_wp_assign_binop_rel_lc_uninit hwide env TermPost tid exits callers fr up blk
    dst op l1 c it ptr_dst ptr1 dq1 v1 hblk hne hstmt hfty_dst hfty1 hget_dst hget1 hwf_bool hwf_it hne_cmp)
  inext; icases Hpre with ⟨Hdst, H1, Hcont⟩
  isplitl [Hdst]; · iapply live_place_pts_to_uninit env _ (.own 1) v_old .Bool $$ Hdst
  · iframe H1 Hcont

/-! ### 1.4 Terminators (`Goto`, `Switch`, `PrintStdout`, `Call`, `Return`, `Loop`) -/

/-- Step `Terminator.Goto target`. -/
theorem live_wp_goto (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_goto env TermPost tid exits callers fr up blk target hblk heq hterm

/-- Step Charon/Poly boolean switch `.Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local condLoc))) cases fallback`. -/
theorem live_wp_switch_bool_transmute (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (condLoc : LocalName) (cases : SpecMap Int BbName) (fallback trueBb falseBb : BbName)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (b : Bool)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local condLoc))) cases fallback)
    (h0 : (cases.get 0).getD fallback = falseBb) (h1 : (cases.get 1).getD fallback = trueBb)
    (hfty : fr.func.locals.get condLoc = some .Bool) (hget : fr.locals.get condLoc = some ptr)
    (hwf : Ty.Bool.Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
        ((⌜b = true⌝ -∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool true) .Bool -∗
            cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock trueBb], state := .Enabled, unwind_payloads := up }) ∧
         (⌜b = false⌝ -∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool false) .Bool -∗
            cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock falseBb], state := .Enabled, unwind_payloads := up }))) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : Ty.Bool.hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk
    (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local condLoc))) cases fallback hblk heq hterm _ ?_
  dsimp only [u8IntTy]
  refine iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Load (.Local condLoc)) _ _ ?_
  iintro ⟨Hcond', Hbranches'⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr condLoc .Bool ptr dq (.Bool b)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget hwf hno $$ Hcond'
  iapply wpi_wand $$ Hld; iintro %res ⟨%hres, Hcond''⟩
  rcases res with ⟨⟨v', ty'⟩, th1⟩; rcases Prod.mk.inj hres.symm with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  iexists b; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  cases b
  · iexists 0, { stack := callers ++ [fr.jumpToBlock falseBb], state := .Enabled, unwind_payloads := up }
    isplitr; · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [h0]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up falseBb
    · ihave Hfalse := BI.and_elim_r $$ Hbranches'; iapply Hfalse $$ [] Hcond''; ipureintro; rfl
  · iexists 1, { stack := callers ++ [fr.jumpToBlock trueBb], state := .Enabled, unwind_payloads := up }
    isplitr; · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [h1]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up trueBb
    · ihave Htrue := BI.and_elim_l $$ Hbranches'; iapply Htrue $$ [] Hcond''; ipureintro; rfl

/-- Step `Terminator.Intrinsic .PrintStdout [.Load (.Local loc)] (.Local retLoc) (some nb)`
    for any integer type `it` (including `u64`), updating `output_is env.stdout`. -/
theorem live_wp_printStdout_int (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc retLoc : LocalName) (nb : BbName)
    (it : IntType) (ptr retPtr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (v : Int) (s : String)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PrintStdout [.Load (.Local loc)] (.Local retLoc) (some nb))
    (hfty : fr.func.locals.get loc = some (.Int it))
    (hfty_ret : fr.func.locals.get retLoc = some unitTy)
    (hget : fr.locals.get loc = some ptr)
    (hget_ret : fr.locals.get retLoc = some retPtr)
    (hwf_it : (Ty.Int it).Wf T env.prog) (hwf_unit : unitTy.Wf T env.prog) :
    ▷ (output_is env.stdout s ∗
        live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int v) (.Int it) ∗
        (output_is env.stdout (s ++ toString v ++ "\n") -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy -∗
          live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int v) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PrintStdout [.Load (.Local loc)] (.Local retLoc) nb hblk heq hterm _ ?_
  refine iwp_evalTerminator_intrinsic hwide (threadWP env TermPost) TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
    .PrintStdout [.Load (.Local loc)] (.Local retLoc) nb _ _ ?_
  iintro ⟨Hout', HretU', Hval', Hcont'⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env retLoc fr unitTy retPtr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty_ret hget_ret $$ []
  · itrivial
  iapply wpi_wand $$ Hpl
  iintro %res1 %hres1
  rcases res1 with ⟨⟨ret_p, ret_ty⟩, th1⟩
  rcases Prod.mk.inj hres1.symm with ⟨hpt, rfl⟩
  rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
  dsimp only
  have hmap : SpecList.mapStateM [.Load (.Local loc)]
      ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
      (fun arg th => th.evalValueLang env arg) =
      (Thread.evalValueLang { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        env (.Load (.Local loc)) >>= fun (b, s') => pure ([b], s')) := rfl
  rw [hmap]
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr loc (.Int it) ptr dq (.Int v)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget hwf_it hno $$ Hval'
  iapply wpi_wand $$ Hld
  iintro %res2 ⟨%hres2, Hval3⟩
  rcases res2 with ⟨⟨lv, lty⟩, th2⟩
  rcases Prod.mk.inj hres2.symm with ⟨hvt, rfl⟩
  rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  rw [embedLangStep_pure]
  iapply wpi_pure
  ihave Hpr := iwp_evalIntrinsic_printStdout (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
    [(.Int v, .Int it)] (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; left; exact ⟨v, rfl⟩) s $$ Hout'
  iapply wpi_wand $$ Hpr
  iintro %res3 ⟨%hres3, Hout4⟩
  rcases res3 with ⟨val3, th3⟩
  rcases Prod.mk.inj hres3.symm with ⟨rfl, rfl⟩
  icases live_place_pts_uninit_acc_write env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy $$
    HretU' with ⟨Hun_raw, Hret_close⟩
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; · ipureintro; exact ⟨hwf_unit, Thread.jumpToBlock_append_singleton callers fr .Enabled up nb⟩
  isplitr [Hun_raw Hout4 Hval3 Hcont' Hret_close]
  · unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  isplitl [Hun_raw]; · iexact Hun_raw
  iintro Hret_pts_raw
  isplitr; · ipureintro; rfl
  ihave Hw := BI.and_elim_l $$ Hret_close
  ihave Hret_live := Hw $$ %unitValue Hret_pts_raw
  have hout_eq : s ++ evalPrintOutput [(.Int v, .Int it)] = s ++ toString v ++ "\n" := by
    simp [evalPrintOutput, String.append_assoc]
  have hout_cast :
      (output_is env.stdout (s ++ evalPrintOutput [(.Int v, .Int it)]) : IProp GF) ⊢
      output_is env.stdout (s ++ toString v ++ "\n") := by
    rw [hout_eq]
  ihave Hout5 := hout_cast $$ Hout4
  iapply Hcont' $$ Hout5 Hret_live Hval3

/-- Specialization of `live_wp_printStdout_int` for `u64` (`{ signed := .Unsigned, size := ⟨8⟩ }`). -/
abbrev live_wp_printStdout_u64 := @live_wp_printStdout_int

/-- `cfg_region_wp` call rule lifted to `live_fn_spec`, `live_place_pts_uninit`, and `live_place_pts`. -/
theorem cfg_region_wp_call_live (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        live_place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (live_place_pts_uninit T env ret_place (.own 1) ret_ty -∗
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
                live_fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  cfg_region_wp env TermPost tid exits caller_th')))) }})) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP HK
  iapply (threadWP_call_spec_live hwide env TermPost tid
    callers caller_fr up blk callee_expr caller_conv arguments ret_expr nb ub
    callee_fn Pre Post
    iprop(P ∗ (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
      threadWP env TermPost tid th'))
    hbb hlen_stmts hterm)
  · iintro ⟨HP', HK'⟩
    ihave H1 := hstep $$ HP'
    iapply wpi_wand $$ H1
    iintro %res1 ⟨Hun, Hwand⟩
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    isplitl [Hun]; · iexact Hun
    iintro Hun'
    ihave H2 := Hwand $$ Hun'
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hfn, Hargs⟩
    rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
    isplitr; · ipureintro; exact hfn
    ihave Hargs' := evalArgsWP_frame_r (threadWP env TermPost) tid env arguments th2 _ _ $$ [HK' Hargs]
    · iframe HK' Hargs
    iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments th2
      (fun (evalArgs, th3) => iprop((∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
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
        live_fn_spec env TermPost callee_fn Pre Post ∗
        Pre evalArgs ∗
        live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ ret_val caller_th',
          ⌜Thread.jumpToBlock (M := BasicMem T)
            { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
            nb = .ret caller_th'⌝ -∗
          Post ret_val -∗
          live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          cfg_region_wp env TermPost tid exits caller_th')) ∗
        (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
          threadWP env TermPost tid th'))) _)
    isplitr [Hargs']
    · iintro %res3
      rcases res3 with ⟨evalArgs, th3⟩
      iintro ⟨⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
        %hpure, Hvals, #Hspec, Hpre, Hdst, Hret_cont⟩, HK3⟩
      iexists callee_ret_ty, caller_ret_ptr, callers', caller_fr', up'
      isplitr [Hvals Hpre Hdst Hret_cont HK3]; · ipureintro; exact hpure
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Hdst Hret_cont HK3]; · iexact Hspec
      isplitl [Hpre]; · iexact Hpre
      isplitl [Hdst]; · iexact Hdst
      iintro %ret_val %caller_th' %hjmp Hpost Hpts
      iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
      isplitr [HK3]
      · iapply Hret_cont $$ [] Hpost Hpts
        ipureintro; exact hjmp
      · iexact HK3
    · iexact Hargs'
  · inext
    iframe HP HK

/-- High-level `live_wp_call_live` stepping a direct function-pointer call
    `.Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub`
    using a `live_fn_spec` and `evalArgsWP`. -/
theorem live_wp_call_live (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (fnName : FnName) (fnPtrTy : Ty) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (retLoc : LocalName)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty)
    (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr)
    (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn env.prog)
    (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention)
    (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_eq : ret_ty = callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true)
    (P : IProp GF)
    (hargs : P ⊢ evalArgsWP (threadWP env TermPost) tid env arguments
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      (fun (evalArgs, th3) => iprop(∃ callers' caller_fr' up',
        ⌜callee_fn.args.length = evalArgs.length ∧
          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
          th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
        listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
        live_fn_spec env TermPost callee_fn Pre Post ∗
        Pre evalArgs ∗
        (∀ ret_val,
          Post ret_val -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers' ++ [caller_fr'.jumpToBlock nb], state := .Enabled, unwind_payloads := up' })))) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗ P) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  cases hret_eq
  refine cfg_region_wp_call_live hwide env TermPost tid exits callers caller_fr up blk
    (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) nb ub
    callee_fn Pre Post
    iprop(live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗ P)
    hbb hlen_stmts hterm ?_
  iintro ⟨HretU, HP⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env retLoc caller_fr ret_ty retPtr
    (Thread.curFrame_append_singleton callers caller_fr .Enabled up) hfty_ret hget_ret $$ []
  · itrivial
  iapply wpi_wand $$ Hpl
  iintro %res1 %hres1
  rcases res1 with ⟨⟨ret_place, rty⟩, th1⟩
  rcases Prod.mk.inj hres1.symm with ⟨hpt, rfl⟩
  rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
  isplitl [HretU]; · iexact HretU
  iintro HretU''
  ihave Hfn := iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env
    fnName fnPtrTy fnPtr hfn_ptr $$ []
  · itrivial
  iapply wpi_wand $$ Hfn
  iintro %res2 %hres2
  rcases res2 with ⟨⟨cval, cty⟩, th2⟩
  rcases Prod.mk.inj hres2.symm with ⟨hvt, rfl⟩
  rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  isplitr; · ipureintro; exact hfn_from
  ihave Hargs1 := hargs $$ HP
  let Φ0 : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF := fun (evalArgs, th3) =>
    iprop(∃ callers' caller_fr' up',
      ⌜callee_fn.args.length = evalArgs.length ∧
        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
          ∃ aty, callee_fn.locals.get loc = some aty ∧
            checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
        th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
      listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
      live_fn_spec env TermPost callee_fn Pre Post ∗
      Pre evalArgs ∗
      (∀ ret_val,
        Post ret_val -∗
        live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers' ++ [caller_fr'.jumpToBlock nb], state := .Enabled, unwind_payloads := up' }))
  let Rret : IProp GF :=
    live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty
  ihave Hargs2 := evalArgsWP_frame_r (threadWP env TermPost) tid env arguments
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    Φ0 Rret $$ [Hargs1 HretU'']
  · iframe Hargs1 HretU''
  let Ψ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF := fun (evalArgs, th3) =>
    iprop(∃ callee_ret_ty : Ty, ∃ caller_ret_ptr : ThinPointer (BasicProvenance Unit),
        ∃ callers' caller_fr' up',
      ⌜Function.Wf T callee_fn env.prog ∧
        Function.localsValidSize T callee_fn = true ∧
        caller_conv = callee_fn.calling_convention ∧
        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
        callee_fn.args.length = evalArgs.length ∧
        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
          ∃ aty, callee_fn.locals.get loc = some aty ∧
            checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
        th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
        ({ ptr := retPtr.widen none, aligned := true } : MrPlace) =
          { ptr := caller_ret_ptr.widen none, aligned := true }⌝ ∗
      listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
      live_fn_spec env TermPost callee_fn Pre Post ∗
      Pre evalArgs ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
      (∀ ret_val caller_th',
        ⌜Thread.jumpToBlock (M := BasicMem T)
          { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
          nb = .ret caller_th'⌝ -∗
        Post ret_val -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        cfg_region_wp env TermPost tid exits caller_th'))
  iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    (fun r => iprop(Φ0 r ∗ Rret)) Ψ)
  isplitr [Hargs2]
  · iintro %res3
    rcases res3 with ⟨evalArgs, th3⟩
    iintro ⟨⟨%callers', %caller_fr', %up', %⟨hlen, hcompat, hth3⟩, Hvals, Hspec, Hpre, Hcont⟩, HretU4⟩
    iexists ret_ty, retPtr, callers', caller_fr', up'
    isplitr
    · ipureintro
      exact ⟨hwf_fn, hvsz, hconv, hcal_ret, hret_compat, hlen, hcompat, hth3, rfl⟩
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hspec]; · iexact Hspec
    isplitl [Hpre]; · iexact Hpre
    isplitl [HretU4]; · iexact HretU4
    iintro %ret_val %caller_th' %hjmp Hpost Hpts
    subst hth3
    have hjmp_eq : caller_th' =
        { stack := callers' ++ [caller_fr'.jumpToBlock nb], state := .Enabled, unwind_payloads := up' } := by
      have hj := Thread.jumpToBlock_append_singleton callers' caller_fr' .Enabled up' nb
      rw [hj] at hjmp; exact (Specr.ITree.ret.inj hjmp).symm
    subst hjmp_eq
    iapply Hcont $$ Hpost Hpts
  · iexact Hargs2

/-- `evalArgsWP` step for `.ByValue (.Constant (.Int c) (.Int it))`. -/
theorem evalArgsWP_byValue_const_int (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (c : Int) (it : IntType) (rest : SpecList ArgumentExpr)
    (th : Thread (BasicMem T))
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    evalArgsWP (threadWP env TermPost) tid env rest th (fun (vs, th') => Φ ((.Int c, .Int it) :: vs, th')) ⊢
      evalArgsWP (threadWP env TermPost) tid env (.ByValue (.Constant (.Int c) (.Int it)) :: rest) th Φ := by
  dsimp only [evalArgsWP]
  refine iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid th env
    (.Constant (.Int c) (.Int it))
    (fun (v, th1) => evalArgsWP (threadWP env TermPost) tid env rest th1 (fun (vs, th2) => Φ (v :: vs, th2)))
    (evalArgsWP (threadWP env TermPost) tid env rest th (fun (vs, th') => Φ ((.Int c, .Int it) :: vs, th'))) ?_
  iintro Hrest
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env c (.Int it) $$ []
  · itrivial
  iapply wpi_wand $$ Hc
  iintro %res %hres
  rcases res with ⟨⟨v, ty⟩, th1⟩
  rcases Prod.mk.inj hres.symm with ⟨hvt, rfl⟩
  rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  iexact Hrest

/-- `evalArgsWP` step for `.InPlace (.Local loc)` on a `noSafePtrs` local. -/
theorem evalArgsWP_inPlace_local_noSafePtrs (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hfty : fr.func.locals.get loc = some ty)
    (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true)
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        val_valid T env v ty -∗
        evalArgsWP (threadWP env TermPost) tid env rest
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
          (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢
      evalArgsWP (threadWP env TermPost) tid env (.InPlace (.Local loc) :: rest)
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  dsimp only [evalArgsWP]
  refine iwp_evalArgumentLang_inPlace_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Local loc) _ _ ?_
  iintro ⟨Hpts', Hcont'⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget $$ []
  · itrivial
  iapply wpi_wand $$ Hpl
  iintro %res %hres
  rcases res with ⟨⟨p', ty'⟩, th1⟩
  rcases Prod.mk.inj hres.symm with ⟨hpt, rfl⟩
  rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
  iexists v
  isplitr; · ipureintro; exact ⟨hwf, hno⟩
  isplitl [Hpts']; · iexact Hpts'
  iintro ⟨Hun, Hv⟩
  iapply Hcont' $$ Hun Hv

/-- Step `Terminator.Return` (`.BackToCaller`) with a `List.Perm` over remaining live locals
    (no manual `pref`/`suff` splitting needed) and automatic `checkValueDerefLang` for `noSafePtrs`
    return types. -/
theorem live_wp_return_live (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T env.prog)
    (hno : callee_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T env fr.func) rest ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  have hmem : (fr.func.ret, ret_local_ptr) ∈ fr.locals.entries :=
    hperm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem hmem
  have hperm_rest : List.Perm rest (pref ++ suff) := by
    have h1 : List.Perm ((fr.func.ret, ret_local_ptr) :: rest) (pref ++ (fr.func.ret, ret_local_ptr) :: suff) :=
      hperm.symm.trans (by rw [hentries])
    have h2 : List.Perm (pref ++ (fr.func.ret, ret_local_ptr) :: suff)
        ((fr.func.ret, ret_local_ptr) :: (pref ++ suff)) :=
      List.perm_middle
    exact (h1.trans h2).cons_inv
  iintro ⟨Htok, Hret_pts, Hrest, Hdst, Hcont⟩
  icases live_place_pts_extract_val_valid env _ (.own 1) ret_val callee_ty $$ Hret_pts with ⟨Hret_pts', #Hv⟩
  have hDeref : val_valid T env ret_val callee_ty ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T env ret_val callee_ty }} := by
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
      env ret_val callee_ty hno $$ Hv'
    iapply wpi_wand $$ Hdf
    iintro %u _; cases u; iexact Hv'
  iapply (cfg_region_wp_return_backToCaller_live hwide env TermPost tid exits caller_fr fr callers up
    blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff (val_valid T env ret_val callee_ty)
    hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitr; · iexact Hv
  isplitl [Htok]
  · iexists ret_id, ret_sz, ret_al
    isplitr; · ipureintro; exact ⟨hprov, hlay⟩
    iexact Htok
  isplitl [Hret_pts']; · iexact Hret_pts'
  isplitl [Hrest]
  · iapply (listSep_perm (live_local_slot_res T env fr.func) hperm_rest).mp; iexact Hrest
  isplitl [Hdst]; · iexact Hdst
  iintro _ Hcaller_pts
  iapply Hcont $$ Hcaller_pts

/-- Clean loop invariant combinator via `cfg_region_wp_loop`. -/
theorem live_wp_loop_inv (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (header : BbName) (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th0 : Thread (BasicMem T)) (hcur : th0.curBlock? = some header) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗
          cfg_region_wp env TermPost tid exits th') -∗
        cfg_region_wp env TermPost tid exits th) ∗
      Inv th0 ⊢
      cfg_region_wp env TermPost tid exits th0 := by
  iintro ⟨#Hstep, Hinv⟩
  iapply (cfg_region_wp_loop env TermPost tid header Inv exits)
  · iexact Hstep
  · ipureintro; exact hcur
  · iexact Hinv

end LiveCfgCombinators

/-! ## Section 2: `SpecMap`, `LiveLocals`, Type Layouts & `u64`/`Bool` Arithmetic Helpers -/

section TypeLayoutHelpers

abbrev u64IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 8 }
abbrev u64Ty : Ty := .Int u64IntTy
abbrev u8Ty : Ty := .Int u8IntTy
abbrev boolTy : Ty := .Bool
abbrev fnPtrTy : Ty := .Ptr .FnPtr

theorem widePtrWf_X86_64 : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

theorem ty_wf_u64_X86_64 (prog : Program) : u64Ty.Wf X86_64 prog := by
  unfold Ty.Wf u64Ty u64IntTy Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_u8_X86_64 (prog : Program) : u8Ty.Wf X86_64 prog := by
  unfold Ty.Wf u8Ty u8IntTy Ty.checkWf IntType.checkWf; rfl

theorem ty_wf_bool_X86_64 (prog : Program) : Ty.Bool.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf; rfl

theorem ty_wf_unit_X86_64 (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl

theorem ty_wf_fnPtr_X86_64 (prog : Program) : fnPtrTy.Wf X86_64 prog := by
  unfold Ty.Wf fnPtrTy Ty.checkWf; rfl

theorem ty_layout_u64_X86_64 : u64Ty.layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
theorem ty_layout_u8_X86_64 : u8Ty.layout? X86_64 = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
theorem ty_layout_bool_X86_64 : Ty.Bool.layout? X86_64 = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
theorem ty_layout_unit_X86_64 : unitTy.layout? X86_64 = some (.Sized ⟨0⟩ ⟨0⟩) := rfl

theorem ty_hasNoSafePtrs_unit : unitTy.hasNoSafePtrs = true := by
  simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
theorem ty_hasNoSafePtrs_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
theorem ty_hasNoSafePtrs_u8 : u8Ty.hasNoSafePtrs = true := by simp [u8Ty, Ty.hasNoSafePtrs]
theorem ty_hasNoSafePtrs_bool : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]

theorem checkAbiCompatibility_u64 : checkAbiCompatibility u64Ty u64Ty = .ret true := by
  unfold checkAbiCompatibility
  change Specr.ITree.ret (u64IntTy == u64IntTy) = Specr.ITree.ret true
  exact congrArg Specr.ITree.ret (by decide)

theorem checkAbiCompatibility_unit : checkAbiCompatibility unitTy unitTy = .ret true := by
  unfold checkAbiCompatibility unitTy checkFieldsAbi assertM; rfl

theorem u64_canRepresent_iff (x : Int) :
    u64IntTy.canRepresent x = true ↔ 0 ≤ x ∧ x < 2 ^ 64 := by
  simpa [IntType.canRepresent, u64IntTy, Size.fromBytesConst] using
    (specInt_inBounds_unsigned_iff (x := x) (sz := ⟨8⟩) (by decide))

theorem val_valid_u64_nat {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (n : Nat) (h : n < 2 ^ 64) :
    ⊢@{IProp GF} val_valid T env (.Int (Int.ofNat n)) u64Ty := by
  unfold val_valid; ipureintro
  rw [u64_canRepresent_iff]
  exact ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr h⟩

theorem u8_canRepresent_iff (x : Int) :
    u8IntTy.canRepresent x = true ↔ 0 ≤ x ∧ x < 256 := by
  simpa [IntType.canRepresent, u8IntTy, Size.fromBytesConst] using
    (specInt_inBounds_unsigned_iff (x := x) (sz := ⟨1⟩) (by decide))

theorem usize_canRepresent_iff (T : Type) [Target T] (hpos : 0 < (Target.ptrSize T).raw) (x : Int) :
    (IntType.usizeTy T).canRepresent x = true ↔ 0 ≤ x ∧ x < Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8)) := by
  simpa [IntType.canRepresent, IntType.usizeTy] using
    (specInt_inBounds_unsigned_iff (x := x) (sz := Target.ptrSize T) hpos)

theorem bringInBounds_eq_of_canRepresent (it : IntType) (x : Int) (h : it.canRepresent x = true) :
    it.bringInBounds x = x :=
  specInt_bringInBounds_eq_of_inBounds h

theorem evalIntBinOp_add (a b : Int) (it : IntType) :
    GlobalEnv.evalIntBinOp .Add a b it = .ret (.ok (a + b)) := rfl

theorem evalIntBinOp_sub (a b : Int) (it : IntType) :
    GlobalEnv.evalIntBinOp .Sub a b it = .ret (.ok (a - b)) := rfl

theorem evalIntBinOp_mul (a b : Int) (it : IntType) :
    GlobalEnv.evalIntBinOp .Mul a b it = .ret (.ok (a * b)) := rfl

theorem evalIntBinOp_div_unsigned (a b : Int) (sz : Size) (hpos : 0 < sz.raw)
    (ha : (IntType.mk .Unsigned sz).canRepresent a = true)
    (hb : (IntType.mk .Unsigned sz).canRepresent b = true) (hbz : b ≠ 0) :
    GlobalEnv.evalIntBinOp .Div a b ⟨.Unsigned, sz⟩ = .ret (.ok (Int.tdiv a b)) := by
  have ha_b := (specInt_inBounds_unsigned_iff hpos).mp ha
  have hb_b := (specInt_inBounds_unsigned_iff hpos).mp hb
  have hb_pos : 0 < b := by omega
  have htdiv_nonneg : 0 ≤ Int.tdiv a b := Int.tdiv_nonneg ha_b.1 (by omega)
  have htdiv_le : Int.tdiv a b ≤ a := by
    rw [Int.tdiv_eq_ediv_of_nonneg ha_b.1]
    exact Int.ediv_le_self b ha_b.1
  have hcan : (IntType.mk .Unsigned sz).canRepresent (Int.tdiv a b) = true :=
    (specInt_inBounds_unsigned_iff hpos).mpr ⟨htdiv_nonneg, by omega⟩
  simp [GlobalEnv.evalIntBinOp, SpecInt.tdiv, hbz, hcan]; rfl

theorem evalIntBinOp_rem_unsigned (a b : Int) (sz : Size) (hpos : 0 < sz.raw)
    (ha : (IntType.mk .Unsigned sz).canRepresent a = true)
    (hb : (IntType.mk .Unsigned sz).canRepresent b = true) (hbz : b ≠ 0) :
    GlobalEnv.evalIntBinOp .Rem a b ⟨.Unsigned, sz⟩ = .ret (.ok (Int.tmod a b)) := by
  have ha_b := (specInt_inBounds_unsigned_iff hpos).mp ha
  have hb_b := (specInt_inBounds_unsigned_iff hpos).mp hb
  have hb_pos : 0 < b := by omega
  have htdiv_nonneg : 0 ≤ Int.tdiv a b := Int.tdiv_nonneg ha_b.1 (by omega)
  have htdiv_le : Int.tdiv a b ≤ a := by
    rw [Int.tdiv_eq_ediv_of_nonneg ha_b.1]
    exact Int.ediv_le_self b ha_b.1
  have hcan : (IntType.mk .Unsigned sz).canRepresent (Int.tdiv a b) = true :=
    (specInt_inBounds_unsigned_iff hpos).mpr ⟨htdiv_nonneg, by omega⟩
  simp [GlobalEnv.evalIntBinOp, SpecInt.tdiv, SpecInt.tmod, hbz, hcan]; rfl

theorem u64_rem_canRepresent (a b : Int)
    (ha : u64IntTy.canRepresent a = true) (hb : u64IntTy.canRepresent b = true) (hbz : b ≠ 0) :
    u64IntTy.canRepresent (Int.tmod a b) = true := by
  have ha_b := (u64_canRepresent_iff a).mp ha
  have hb_b := (u64_canRepresent_iff b).mp hb
  have hrem_nn : 0 ≤ Int.tmod a b := Int.tmod_nonneg _ ha_b.1
  have hrem_lt : Int.tmod a b < b := by
    have hb_pos : 0 < b := by omega
    rw [Int.tmod_eq_emod_of_nonneg ha_b.1]
    exact Int.emod_lt_of_pos a hb_pos
  exact (u64_canRepresent_iff _).mpr ⟨hrem_nn, by omega⟩

theorem nat_tmod_eq (a b : Nat) : Int.tmod (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a % b) := rfl

end TypeLayoutHelpers

section LiveLocalsHelpers

private theorem ord_then_eq_lt (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private instance : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_lt, ord_then_eq_lt]
    exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd Name where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_lt] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd Name where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_lt]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_lt] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_lt, ord_then_eq_lt]
    exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_lt] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_lt]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_lt] at h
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
  dsimp only; conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_nil {K V : Type} [Ord K] (k : K) :
    (SpecMap.mk ([] : List (K × V))).remove k = (none, ⟨[]⟩) := rfl

private theorem specMap_remove_cons {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove; dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_get_cons {K V : Type} [Ord K] (ek : K) (ev : V) (tl : List (K × V)) (k : K) :
    (SpecMap.mk ((ek, ev) :: tl)).get k =
      if compare ek k == .eq then some ev else (SpecMap.mk tl).get k := by
  simp only [SpecMap.get, List.find?]
  cases compare ek k == .eq <;> rfl

/-- Partial sortedness invariant for `SpecMap`: all `< bound` entries precede all `≥ bound` entries,
    and all `≥ bound` entries appear in strictly ascending key order. -/
def specMapSortedAbove {V : Type} (bound : LocalName) (m : SpecMap LocalName V) : Prop :=
  m.entries.Pairwise (fun a b => (compare bound a.1 ≠ .gt ∨ compare bound b.1 ≠ .gt) → compare a.1 b.1 = .lt)

private theorem cmp_swap_lt {K : Type} [Ord K] [Std.OrientedOrd K] {a b : K} (h : compare a b = .lt) :
    compare b a = .gt := by
  have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := b)
  rw [h] at hsw
  cases hc : compare b a <;> rw [hc] at hsw <;> first | rfl | cases hsw

private theorem cmp_swap_gt {K : Type} [Ord K] [Std.OrientedOrd K] {a b : K} (h : compare a b = .gt) :
    compare b a = .lt := by
  have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := b)
  rw [h] at hsw
  cases hc : compare b a <;> rw [hc] at hsw <;> first | rfl | cases hsw

private theorem cmp_swap_eq {K : Type} [Ord K] [Std.OrientedOrd K] {a b : K} (h : compare a b = .eq) :
    compare b a = .eq := by
  have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := b)
  rw [h] at hsw
  cases hc : compare b a <;> rw [hc] at hsw <;> first | rfl | cases hsw

theorem specMapSortedAbove_of_all_lt {V : Type} (bound : LocalName) (m : SpecMap LocalName V)
    (hlt : ∀ p ∈ m.entries, compare p.1 bound = .lt) :
    specMapSortedAbove bound m := by
  cases m with | mk entries =>
  unfold specMapSortedAbove; dsimp only
  induction entries with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (fun p hp => hlt p (List.mem_cons_of_mem _ hp))⟩
    intro b hb hcond
    rcases hcond with h | h
    · exact absurd (cmp_swap_lt (hlt hd (List.mem_cons_self ..))) h
    · exact absurd (cmp_swap_lt (hlt b (List.mem_cons_of_mem _ hb))) h

private theorem le_lt_not_gt {K : Type} [Ord K] [Std.OrientedOrd K] [Std.TransOrd K]
    {b x y : K} (hbx : compare b x ≠ .gt) (hxy : compare x y = .lt) :
    compare b y ≠ .gt := by
  have hle1 : (compare b x).isLE = true := by
    cases h : compare b x <;> simp_all [Ordering.isLE]
  have hle2 : (compare x y).isLE = true := by simp [hxy, Ordering.isLE]
  have hle3 : (compare b y).isLE = true := Std.TransCmp.isLE_trans (cmp := compare) hle1 hle2
  cases h : compare b y <;> simp_all [Ordering.isLE]

private theorem mem_remove_entries {K V : Type} [Ord K]
    (k : K) (entries : List (K × V)) {p : K × V}
    (hp : p ∈ ((SpecMap.mk entries).remove k).2.entries) : p ∈ entries := by
  induction entries with
  | nil => rw [specMap_remove_nil] at hp; exact hp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_remove_cons] at hp
    cases h : compare k ek <;> rw [h] at hp
    · exact hp
    · exact List.mem_cons_of_mem _ hp
    · dsimp only at hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hp')

theorem specMapSortedAbove_remove {V : Type} (bound : LocalName) (m : SpecMap LocalName V)
    (k : LocalName) (hs : specMapSortedAbove bound m) :
    specMapSortedAbove bound (m.remove k).2 := by
  cases m with | mk entries =>
  unfold specMapSortedAbove at hs ⊢
  induction entries with
  | nil => rw [specMap_remove_nil]; exact List.Pairwise.nil
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_remove_cons]
    have h1 := List.pairwise_cons.mp hs
    cases hcmp : compare k ek with
    | lt => exact hs
    | eq => exact h1.2
    | gt =>
      dsimp only
      refine List.pairwise_cons.mpr ⟨?_, ih h1.2⟩
      intro p hp hcond
      exact h1.1 p (mem_remove_entries k tl hp) hcond

private theorem mem_insertOnly_entries {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (k : K) (v : V) (entries : List (K × V)) {p : K × V}
    (hp : p ∈ ((SpecMap.mk entries).insertOnly k v).entries) :
    p = (k, v) ∨ p ∈ entries := by
  induction entries with
  | nil => rw [specMap_insertOnly_nil] at hp; simp only [List.mem_singleton] at hp; exact Or.inl hp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_insertOnly_cons] at hp
    cases hcmp : compare k ek <;> rw [hcmp] at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'; exact Or.inl rfl; exact Or.inr (List.mem_cons.mpr hp')
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem _ hp')
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hp' with rfl | htl; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem _ htl)

theorem specMapSortedAbove_insertOnly {V : Type} (bound : LocalName) (m : SpecMap LocalName V)
    (k : LocalName) (v : V) (hs : specMapSortedAbove bound m)
    (hk : compare bound k ≠ .gt) :
    specMapSortedAbove bound (m.insertOnly k v) := by
  cases m with | mk entries =>
  unfold specMapSortedAbove at hs ⊢
  induction entries with
  | nil => rw [specMap_insertOnly_nil]; simp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have h1 := List.pairwise_cons.mp hs
    rw [specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt =>
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro p hp _
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hcmp
      · have hbek : compare bound ek ≠ .gt := le_lt_not_gt hk hcmp
        exact Std.TransCmp.lt_trans (cmp := compare) hcmp (h1.1 p hp' (Or.inl hbek))
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      refine List.pairwise_cons.mpr ⟨?_, h1.2⟩
      intro p hp hcond
      exact h1.1 p hp hcond
    | gt =>
      refine List.pairwise_cons.mpr ⟨?_, ih h1.2⟩
      intro p hp hcond
      rcases mem_insertOnly_entries k v tl hp with rfl | hp'
      · exact cmp_swap_gt hcmp
      · exact h1.1 p hp' hcond

theorem specMap_perm_insertOnly_of_get_none {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hget : m.get k = none) :
    List.Perm (m.insertOnly k v).entries ((k, v) :: m.entries) := by
  cases m with | mk entries =>
  induction entries with
  | nil => rw [specMap_insertOnly_nil]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_get_cons] at hget
    rw [specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => exact List.Perm.refl _
    | eq =>
      have heq : (compare ek k == .eq) = true := by simp [cmp_swap_eq hcmp]
      simp [heq] at hget
    | gt =>
      have hne : (compare ek k == .eq) = false := by simp [cmp_swap_gt hcmp]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
      exact ((ih hget).cons (ek, ev)).trans (List.Perm.swap (k, v) (ek, ev) tl)

private theorem mem_of_specMap_get_some {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {entries : List (K × V)} {k : K} {v : V}
    (hget : (SpecMap.mk entries).get k = some v) : (k, v) ∈ entries := by
  induction entries with
  | nil => simp [SpecMap.get, List.find?] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_get_cons] at hget
    by_cases he : (compare ek k == .eq) = true
    · simp only [he, ↓reduceIte] at hget; injection hget with hveq; subst hveq
      have heq := Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp he)
      subst heq; exact List.mem_cons_self ..
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hget
      exact List.mem_cons_of_mem _ (ih hget)

theorem specMap_remove_of_get_some {V : Type} (bound : LocalName) (m : SpecMap LocalName V)
    (k : LocalName) (v : V)
    (hs : specMapSortedAbove bound m) (hk : compare bound k ≠ .gt)
    (hget : m.get k = some v) :
    ∃ m', m.remove k = (some v, m') ∧ specMapSortedAbove bound m' ∧
      (∀ k', k' ≠ k → m'.get k' = m.get k') ∧
      List.Perm m.entries ((k, v) :: m'.entries) := by
  cases m with | mk entries =>
  induction entries with
  | nil => simp [SpecMap.get, List.find?] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have h1 := List.pairwise_cons.mp hs
    rw [specMap_get_cons] at hget
    cases hcmp : compare k ek with
    | lt =>
      have hgt := cmp_swap_lt hcmp
      have hne : (compare ek k == .eq) = false := by simp [hgt]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
      have hmem := mem_of_specMap_get_some hget
      have hek_lt := h1.1 (k, v) hmem (Or.inr hk)
      rw [hgt] at hek_lt; cases hek_lt
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      have hself : (compare k k == .eq) = true := by simp [Std.ReflOrd.compare_self]
      simp only [hself, ↓reduceIte] at hget; injection hget with hveq; subst hveq
      refine ⟨SpecMap.mk tl, ?_, h1.2, ?_, List.Perm.refl _⟩
      · rw [specMap_remove_cons, Std.ReflOrd.compare_self]
      · intro k' hk'ne
        have hncmp : (compare k k' == .eq) = false := by
          cases hc : compare k k' <;> simp
          exact absurd (Std.LawfulEqOrd.eq_of_compare hc) hk'ne.symm
        rw [specMap_get_cons]; simp [hncmp]
    | gt =>
      have hlt := cmp_swap_gt hcmp
      have hne : (compare ek k == .eq) = false := by simp [hlt]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
      obtain ⟨tl', hrem', hs', hget', hperm'⟩ := ih h1.2 hget
      refine ⟨SpecMap.mk ((ek, ev) :: tl'.entries), ?_, ?_, ?_, ?_⟩
      · rw [specMap_remove_cons, hcmp]; dsimp only; rw [hrem']
      · have hs_rem := specMapSortedAbove_remove bound (SpecMap.mk ((ek, ev) :: tl)) k hs
        rw [specMap_remove_cons, hcmp] at hs_rem; dsimp only at hs_rem; rw [hrem'] at hs_rem
        exact hs_rem
      · intro k' hk'ne
        rw [specMap_get_cons, specMap_get_cons]
        cases compare ek k' == .eq <;> simp [hget' k' hk'ne]
      · exact (hperm'.cons (ek, ev)).trans (List.Perm.swap (k, v) (ek, ev) tl'.entries)

private def localEq (a b : LocalName) : Bool := a.raw.raw == b.raw.raw

private theorem localEq_iff (a b : LocalName) : localEq a b = true ↔ a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  simp only [localEq, beq_iff_eq, LocalName.mk.injEq, Name.mk.injEq]

def hasLocal {α : Type} (loc : LocalName) : List (LocalName × α) → Bool
  | [] => false
  | (k, _) :: rest => match localEq k loc with | true => true | false => hasLocal loc rest

def keysNodup {α : Type} : List (LocalName × α) → Bool
  | [] => true
  | (k, _) :: rest => !(hasLocal k rest) && keysNodup rest

def removeLocal {α : Type} (loc : LocalName) : List (LocalName × α) → List (LocalName × α)
  | [] => []
  | (k, v) :: rest =>
    match localEq k loc with | true => removeLocal loc rest | false => (k, v) :: removeLocal loc rest

private theorem removeLocal_nil {α : Type} (loc : LocalName) :
    removeLocal (α := α) loc [] = [] := rfl

private theorem removeLocal_cons_of_eq {α : Type} {ret k : LocalName} (heq : localEq k ret = true)
    (v : α) (rest : List (LocalName × α)) :
    removeLocal ret ((k, v) :: rest) = removeLocal ret rest := by
  simp [removeLocal, heq]

private theorem removeLocal_cons_ne {α : Type} {loc k : LocalName} (hne : localEq k loc = false)
    (v : α) (rest : List (LocalName × α)) :
    removeLocal loc ((k, v) :: rest) = (k, v) :: removeLocal loc rest := by
  simp [removeLocal, hne]

private theorem hasLocal_eq_false_iff {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    hasLocal loc l = false ↔ loc ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [hasLocal]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [hasLocal, List.map_cons, List.mem_cons, not_or]
    cases hbeq : localEq k loc
    · have hne : loc ≠ k := fun heq => by subst heq; simp [localEq] at hbeq
      simpa [hne] using ih
    · have heq : loc = k := ((localEq_iff k loc).mp hbeq).symm
      simp [heq]

private theorem keysNodup_eq_true_iff {α : Type} (l : List (LocalName × α)) :
    keysNodup l = true ↔ (l.map Prod.fst).Nodup := by
  induction l with
  | nil => simp [keysNodup]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [keysNodup, Bool.and_eq_true, Bool.not_eq_true', List.map_cons, List.nodup_cons,
      hasLocal_eq_false_iff, ih]

private theorem removeLocal_eq_filter {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    removeLocal loc l = l.filter (fun p => decide (p.1 ≠ loc)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [removeLocal, List.filter_cons]
    cases hbeq : localEq k loc
    · have hne : decide (k ≠ loc) = true := decide_eq_true (fun h => by subst h; simp [localEq] at hbeq)
      simp [hne, ih]
    · have heq : k = loc := (localEq_iff k loc).mp hbeq
      subst heq; simp [ih]

/-- Compact invariant tracking live frame locals `m` against a concrete association list `live`.
    All `StorageLive`/`StorageDead` locals must satisfy `compare bound loc ≠ .gt`, while
    pre-allocated frame entries (`ret` + `args`) satisfy `compare loc bound = .lt`. -/
structure LiveLocals (bound : LocalName)
    (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (live : List (LocalName × ThinPointer (BasicProvenance Unit))) : Prop where
  sortedAbove : specMapSortedAbove bound m
  perm : List.Perm m.entries live
  nodup : (live.map Prod.fst).Nodup
  gets : ∀ p ∈ live, m.get p.1 = some p.2

theorem LiveLocals.of_fn_entry {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hperm : List.Perm m.entries live)
    (hnodup : keysNodup live = true)
    (hlt : ∀ p ∈ live, compare p.1 bound = .lt)
    (hgets : ∀ p ∈ live, m.get p.1 = some p.2) :
    LiveLocals bound m live :=
  ⟨specMapSortedAbove_of_all_lt bound m (fun p hp => hlt p (hperm.mem_iff.mp hp)),
    hperm, (keysNodup_eq_true_iff live).mp hnodup, hgets⟩

theorem LiveLocals.get {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LiveLocals bound m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) : m.get loc = some ptr :=
  h.gets (loc, ptr) hmem

theorem LiveLocals.get_none {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LiveLocals bound m live) {loc : LocalName} (hnotin : hasLocal loc live = false) :
    m.get loc = none := by
  have hnotin' := (hasLocal_eq_false_iff loc live).mp hnotin
  cases hm : m.get loc with
  | none => rfl
  | some ptr =>
    cases m with | mk entries =>
    have hmem := mem_of_specMap_get_some hm
    exact absurd (List.mem_map.mpr ⟨(loc, ptr), h.perm.mem_iff.mp hmem, rfl⟩) hnotin'

theorem LiveLocals.insert_fresh {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LiveLocals bound m live) {loc : LocalName} (ptr : ThinPointer (BasicProvenance Unit))
    (hle : compare bound loc ≠ .gt) (hnotin : hasLocal loc live = false) :
    m.remove loc = (none, m) ∧ LiveLocals bound (m.insertOnly loc ptr) ((loc, ptr) :: live) := by
  have hnotin' := (hasLocal_eq_false_iff loc live).mp hnotin
  have hnone := h.get_none hnotin
  refine ⟨specMap_remove_none_of_get_none m loc hnone, ?_⟩
  refine ⟨specMapSortedAbove_insertOnly bound m loc ptr h.sortedAbove hle,
    (specMap_perm_insertOnly_of_get_none m loc ptr hnone).trans (h.perm.cons (loc, ptr)),
    List.nodup_cons.mpr ⟨hnotin', h.nodup⟩, ?_⟩
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp'
  · exact specMap_get_insertOnly_self m loc ptr
  · have hne : loc ≠ p.1 := fun heq => hnotin' (heq ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
    rw [specMap_get_insertOnly_ne m hne ptr]
    exact h.gets p hp'

private theorem perm_cons_filter_ne {α β : Type} [DecidableEq α]
    (l : List (α × β)) (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    List.Perm ((k, v) :: l.filter (fun p => decide (p.1 ≠ k))) l := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hflt : tl.filter (fun p => decide (p.1 ≠ k)) = tl := by
        apply List.filter_eq_self.mpr
        intro q hq; simp only [decide_eq_true_eq, ne_eq]
        intro heq
        exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [hflt]
    · have hne : hd.1 ≠ k := by
        intro heq; subst heq
        exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(hd.1, v), hmem', rfl⟩)
      have hih := ih (List.nodup_cons.mp hnd).2 hmem'
      have hd1 : decide (hd.1 ≠ k) = true := decide_eq_true hne
      simp only [List.filter_cons, hd1, ↓reduceIte]
      exact (List.Perm.swap hd (k, v) _).trans (hih.cons hd)

private theorem map_fst_filter_ne {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) :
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

theorem LiveLocals.remove {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LiveLocals bound m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hle : compare bound loc ≠ .gt) (hmem : (loc, ptr) ∈ live) :
    ∃ locals', m.remove loc = (some ptr, locals') ∧
      LiveLocals bound locals' (removeLocal loc live) := by
  rw [removeLocal_eq_filter]
  obtain ⟨locals', hrem, hs', hgets', hperm'⟩ :=
    specMap_remove_of_get_some bound m loc ptr h.sortedAbove hle (h.get hmem)
  have hperm_flt := perm_cons_filter_ne live h.nodup hmem
  have hperm_out : List.Perm locals'.entries (live.filter (fun p => decide (p.1 ≠ loc))) :=
    ((hperm'.symm.trans h.perm).trans hperm_flt.symm).cons_inv
  have hnodup_out : ((live.filter (fun p => decide (p.1 ≠ loc))).map Prod.fst).Nodup := by
    rw [map_fst_filter_ne]; exact h.nodup.filter _
  refine ⟨locals', hrem, hs', hperm_out, hnodup_out, ?_⟩
  intro p hp
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  rw [hgets' p.1 hp.2]
  exact h.gets p hp.1

theorem LiveLocals.perm_ret {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LiveLocals bound m live) {ret : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hmem : (ret, ptr) ∈ live) (hrem : removeLocal ret live = rest) :
    List.Perm m.entries ((ret, ptr) :: rest) := by
  subst hrem; rw [removeLocal_eq_filter]
  exact h.perm.trans (perm_cons_filter_ne live h.nodup hmem).symm

/-- Normalize `removeLocal loc live = rest` via kernel `rfl` on `localEq`. -/
private theorem removeLocal_step_eq {α : Type} (loc k : LocalName) (v : α)
    (tl rest : List (LocalName × α))
    (heq : localEq k loc = true) (hrec : removeLocal loc tl = rest) :
    removeLocal loc ((k, v) :: tl) = rest := by
  rw [removeLocal_cons_of_eq heq, hrec]

private theorem removeLocal_step_ne {α : Type} (loc k : LocalName) (v : α)
    (tl rest : List (LocalName × α))
    (hne : localEq k loc = false) (hrec : removeLocal loc tl = rest) :
    removeLocal loc ((k, v) :: tl) = (k, v) :: rest := by
  rw [removeLocal_cons_ne hne, hrec]

end LiveLocalsHelpers

/-! ## Section 3: Ergonomic Lean 4 Tactics & Helpers (`live_*`) -/

section LiveTacticHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

/-- Lift a `threadWP` postcondition into `cfg_region_wp` with arbitrary `exits`. -/
theorem cfg_region_wp_of_threadWP (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (th : Thread (BasicMem T)) :
    threadWP env TermPost tid th ⊢ cfg_region_wp env TermPost tid exits th := by
  unfold cfg_region_wp region_wp_of
  iintro Hwp _; iexact Hwp

/-- Enter a `live_fn_wp` goal as a `cfg_region_wp` goal over `func.start`, exposing the
    caller continuation `threadWP` directly so `Return` requires no caller block lookup. -/
theorem live_fn_wp_enter_cfg (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (Henter : ∀ (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      ret_ptr arg_ptrs args callee_ret_ty,
      func.locals.get func.ret = some callee_ret_ty →
      List.Perm fr_locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) →
      func.args.length = args.length →
      arg_ptrs.length = args.length →
      LLBC.IrisExt.specMapSorted fr_locals →
      let callee_fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals,
          stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      Pre args ∗
        live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗
        live_frame_args_pts T env callee_fr func.args arg_ptrs args ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          Post ret_val -∗
          live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP env TermPost tid caller_th') ⊢
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} live_fn_wp env TermPost func Pre Post
      tid callers caller_fr nb ub caller_ret_ptr st up := by
  unfold live_fn_wp
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
    Hpre Hret Hargs Hdst Hcont
  subst hst
  rcases callee_fr with ⟨f', f_locs, f_pop, f_nb, f_ns, f_ex⟩
  dsimp only at hfn hpop hnb hns hex hperm hsorted
  cases hfn; subst f_pop f_nb f_ns f_ex
  let cf : StackFrame (BasicMem T) :=
    { func := func, locals := f_locs,
      stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := func.start, next_stmt := 0, extra := () }
  have hstack_eq : callers ++ [caller_fr, cf] = (callers ++ [caller_fr]) ++ [cf] := by
    simp [List.append_assoc]
  rw [hstack_eq]
  iapply (cfg_region_wp_adequacy env TermPost tid (fun _ _ => iprop(False))
    { stack := (callers ++ [caller_fr]) ++ [cf], state := .Enabled, unwind_payloads := up })
  isplitl [Hpre Hret Hargs Hdst Hcont]
  · iapply (Henter f_locs ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted)
    iframe Hpre Hret Hargs Hdst Hcont
  · iintro %_ %_ %_ Hbot; iexfalso; iexact Hbot

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack `live_local_slot_res` into `(stackSlotTok ∗ live_place_pts_uninit)`. -/
theorem live_local_slot_res_unpack (env : GlobalEnv (BasicMem T)) (fn : Function)
    (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (sz : Size) (al : Align)
    (hfty : fn.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    live_local_slot_res T env fn (loc, ptr) ⊢@{IProp GF}
      ∃ id, ⌜ptr.provenance = some (id, ())⌝ ∗
        stackSlotTok T id .Stack ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty := by
  unfold live_local_slot_res
  iintro ⟨%id, %sz', %al', %ty', ⟨%hfty', %hlay', %hprov⟩, Htok, Hun⟩
  have hty' : ty' = ty := Option.some.inj (hfty'.symm.trans hfty)
  subst ty'
  have hszal : sz' = sz ∧ al' = al := by
    rw [hlay] at hlay'; exact LayoutStrategy.Sized.inj (Option.some.inj hlay'.symm)
  rcases hszal with ⟨rfl, rfl⟩
  iexists id
  isplitr; · ipureintro; exact hprov
  iframe Htok Hun

/-- Function-level `Return` rule consuming the `threadWP` continuation from `live_fn_wp_enter_cfg`. -/
theorem live_wp_return_fn_live (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (Post : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T env.prog)
    (hno : callee_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post ret_val -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP env TermPost tid caller_th') ∗
      listSep (live_local_slot_res T env fr.func) rest ∗
      Post ret_val ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  rw [List.append_assoc, List.singleton_append]
  iintro ⟨Htok, Hret_pts, Hdst, Hcont, Hrest, Hpost⟩
  iapply (live_wp_return_live hwide env TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_local_ptr callee_ty ret_val ret_id ret_sz ret_al rest
    hblk heq hterm hpop hret hloc hperm hprov hlay hwf hno)
  isplitl [Htok]; · iexact Htok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hrest]; · iexact Hrest
  isplitl [Hdst]; · iexact Hdst
  iintro Hcaller_pts
  iapply cfg_region_wp_of_threadWP
  iapply Hcont $$ [] Hpost Hcaller_pts
  ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb

theorem evalArgsWP_nil (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (th : Thread (BasicMem T))
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢ evalArgsWP (threadWP env TermPost) tid env [] th Φ := .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract pure `it.canRepresent v = true` from `live_place_pts` while preserving the resource. -/
theorem live_place_pts_int_canRepresent (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : Int) (it : IntType) :
    live_place_pts T env p dq (.Int v) (.Int it) ⊢@{IProp GF}
      ⌜it.canRepresent v = true⌝ ∗ live_place_pts T env p dq (.Int v) (.Int it) := by
  iintro Hpts
  icases live_place_pts_decode env p dq (.Int v) (.Int it) $$ Hpts with ⟨%bs, %hdec, Hraw, #Hv⟩
  have hv_unfold : val_valid T env (.Int v) (.Int it) ⊢@{IProp GF} ⌜it.canRepresent v = true⌝ := by
    unfold val_valid; dsimp only; exact .rfl
  icases hv_unfold $$ Hv with %hrep
  isplitr; · ipureintro; exact hrep
  unfold live_place_pts
  iexists bs; isplitr; · ipureintro; exact hdec
  iframe Hraw Hv

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack the head of `live_frame_args_pts`. -/
theorem live_frame_args_pts_cons (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName) (l : LocalName) (ls : SpecList LocalName)
    (hlocs : arg_locs = l :: ls)
    (p : ThinPointer (BasicProvenance Unit)) (ps : SpecList (ThinPointer (BasicProvenance Unit)))
    (a : MrValue × Ty) (args : SpecList (MrValue × Ty)) :
    live_frame_args_pts T env frame arg_locs (p :: ps) (a :: args) ⊢@{IProp GF}
      live_frame_arg_pts T env frame (l, p, a) ∗ live_frame_args_pts T env frame ls ps args := by
  subst hlocs; unfold live_frame_args_pts
  change listSep (live_frame_arg_pts T env frame) ((l, p, a) :: ls.zip (ps.zip args)) ⊢ _
  exact .rfl

/-- Frame-preserving `Call` combinator isolating argument evaluation (`Pargs`) from unrelated locals
    and exposing `live_fn_spec` and the post-call continuation directly. -/
theorem live_wp_call_frame (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty callee_ret_ty : Ty)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty)
    (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr)
    (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_fn : Function.Wf T callee_fn env.prog)
    (hvsz : Function.localsValidSize T callee_fn = true)
    (hconv : caller_conv = callee_fn.calling_convention)
    (hcal_ret : callee_fn.locals.get callee_fn.ret = some callee_ret_ty)
    (hret_eq : ret_ty = callee_ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty callee_ret_ty = .ret true)
    (Pargs Qargs : IProp GF) (evalArgs : SpecList (MrValue × Ty))
    (hargs : Pargs ⊢ evalArgsWP (threadWP env TermPost) tid env arguments
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      (fun (args', th3) => iprop(
        ⌜args' = evalArgs ∧
          th3 = { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }⌝ ∗
        listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
        Pre evalArgs ∗ Qargs)))
    (hlen_args : callee_fn.args.length = evalArgs.length)
    (hcompat_args : ∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
      ∃ aty, callee_fn.locals.get loc = some aty ∧
        checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        Pargs ∗
        live_fn_spec env TermPost callee_fn Pre Post ∗
        (∀ ret_val,
          Qargs -∗
          Post ret_val -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let R : IProp GF :=
    iprop(live_fn_spec env TermPost callee_fn Pre Post ∗
      (∀ ret_val,
        Qargs -∗
        Post ret_val -∗
        live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }))
  refine live_wp_call_live hwide env TermPost tid exits callers caller_fr up blk
    fnName fnPtrTy caller_conv arguments retLoc nb ub callee_fn fnPtr retPtr ret_ty callee_ret_ty
    Pre Post hbb hlen_stmts hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv
    hcal_ret hret_eq hret_compat iprop(Pargs ∗ R) ?_
  iintro ⟨HPargs, Hspec, Hcont⟩
  ihave H1 := hargs $$ HPargs
  let Φ0 : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF := fun (args', th3) => iprop(
    ⌜args' = evalArgs ∧
      th3 = { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }⌝ ∗
    listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗ Pre evalArgs ∗ Qargs)
  let Ψ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF := fun (evalArgs', th3) =>
    iprop(∃ callers' caller_fr' up',
      ⌜callee_fn.args.length = evalArgs'.length ∧
        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs' →
          ∃ aty, callee_fn.locals.get loc = some aty ∧
            checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
        th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
      listSep (fun (v, ty) => val_valid T env v ty) evalArgs' ∗
      live_fn_spec env TermPost callee_fn Pre Post ∗
      Pre evalArgs' ∗
      (∀ ret_val,
        Post ret_val -∗
        live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers' ++ [caller_fr'.jumpToBlock nb], state := .Enabled, unwind_payloads := up' }))
  ihave H2 := evalArgsWP_frame_r (threadWP env TermPost) tid env arguments
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } Φ0 R $$ [H1 Hspec Hcont]
  · isplitr [H1]
    · isplitl [Hspec]; · iexact Hspec
      iexact Hcont
    · iexact H1
  iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    (fun r => iprop(Φ0 r ∗ R)) Ψ)
  isplitr [H2]
  · iintro %res
    rcases res with ⟨args', th3⟩
    iintro ⟨⟨%⟨rfl, rfl⟩, Hvals, Hpre, HQ⟩, Hspec', Hcont'⟩
    iexists callers, caller_fr, up
    isplitr; · ipureintro; exact ⟨hlen_args, hcompat_args, rfl⟩
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hspec']; · iexact Hspec'
    isplitl [Hpre]; · iexact Hpre
    iintro %rv Hpost Hpts
    iapply Hcont' $$ HQ Hpost Hpts
  · iexact H2

end LiveTacticHelpers

/-! ### Ergonomic Tactics (`live_*`) -/

/-- Find `(loc, ?ptr) ∈ live` by structural list traversal, instantiating `?ptr`. -/
macro "live_mem" : tactic => `(tactic| (
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- Close standard decidable/definitional CFG side obligations (`hblk`, `hne`, `hstmt`, `hterm`, `hfty`, `hlay`, `hwf`, ...). -/
macro "live_side" : tactic => `(tactic| (
  first
    | rfl
    | decide
    | assumption
    | exact ty_wf_u64_X86_64 _
    | exact ty_wf_u8_X86_64 _
    | exact ty_wf_bool_X86_64 _
    | exact ty_wf_unit_X86_64 _
    | exact ty_wf_fnPtr_X86_64 _
    | exact ty_hasNoSafePtrs_u64
    | exact ty_hasNoSafePtrs_u8
    | exact ty_hasNoSafePtrs_bool
    | exact ty_hasNoSafePtrs_unit
    | (unfold Ty.Wf Ty.checkWf IntType.checkWf; rfl)
    | ((try simp only [Size.fromBytesConst]); decide)))

/-- Step `Terminator.Goto` automatically. -/
macro "live_goto" : tactic => `(tactic| (
  iapply live_wp_goto
  · rfl
  · rfl
  · rfl
  inext; try dsimp only [StackFrame.jumpToBlock]))

/-- Step `Statement.Validate (.Local loc) fnEntry` using `hlive : LiveLocals ...` and `hpts`. -/
macro "live_validate" hwide:ident hlive:ident hpts:ident : tactic => `(tactic| (
  iapply (live_wp_validate_local_noSafePtrs $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · live_side
  · live_side
  inext; isplitl [$hpts]; · iexact $hpts
  iintro $hpts:ident; try dsimp only))

/-- Step `Statement.StorageLive loc` on a fresh local `loc`, binding `ptr`, `id`, `hprov`, `Htok`, `Hun`
    and updating `hlive`. -/
macro "live_storage_live" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get_none (by rfl)
  · rfl
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by decide) (by rfl)).2
  try dsimp only))

/-- Step `Statement.StorageDead loc` consuming `(Htok, Hpts)` and updating `hlive`. -/
macro "live_storage_dead" hlive:ident Htok:ident Hpts:ident "at" loc:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first | rw [removeLocal_nil] at hlive_raw_sd | rw [removeLocal_cons_of_eq (by rfl)] at hlive_raw_sd | rw [removeLocal_cons_ne (by rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead (loc := $loc) (locals' := locals'))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hrem_sd
  · first | assumption | rfl
  inext
  isplitl [$Htok]; · iexact $Htok
  isplitl [$Hpts]; · iexact $Hpts
  try dsimp only))

/-- Step `Statement.StorageDead loc` consuming `(Htok, Hun)` and updating `hlive`. -/
macro "live_storage_dead_uninit" hlive:ident Htok:ident Hun:ident "at" loc:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first | rw [removeLocal_nil] at hlive_raw_sd | rw [removeLocal_cons_of_eq (by rfl)] at hlive_raw_sd | rw [removeLocal_cons_ne (by rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_uninit (loc := $loc) (locals' := locals'))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hrem_sd
  · first | assumption | rfl
  inext
  isplitl [$Htok]; · iexact $Htok
  isplitl [$Hun]; · iexact $Hun
  try dsimp only))

/-- Step `Statement.StorageDead loc` consuming `live_local_slot_res` `Hres` and updating `hlive`. -/
macro "live_storage_dead_res" hlive:ident Hres:ident "at" loc:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first | rw [removeLocal_nil] at hlive_raw_sd | rw [removeLocal_cons_of_eq (by rfl)] at hlive_raw_sd | rw [removeLocal_cons_ne (by rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_slot_res (loc := $loc) (locals' := locals'))
  · rfl
  · rfl
  · rfl
  · exact hrem_sd
  inext; isplitl [$Hres]; · iexact $Hres; try dsimp only))

/-- Step `Assign (.Local dst) (.Tuple [] unitTy)` into uninitialized `dst`. -/
macro "live_assign_unit_uninit" hwide:ident hlive:ident Hun:ident Hout:ident : tactic => `(tactic| (
  iapply (live_wp_assign_unit_tuple_uninit $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · live_side
  inext; isplitl [$Hun]; · iexact $Hun
  iintro $Hout:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.Load (.Local src))` into uninitialized `dst`. -/
macro "live_assign_load_uninit" hwide:ident hlive:ident Hdst:ident Hsrc:ident Hout:ident : tactic => `(tactic| (
  iapply (live_wp_assign_load_local_uninit $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · live_side
  · live_side
  inext
  isplitl [$Hdst]; · iexact $Hdst
  isplitl [$Hsrc]; · iexact $Hsrc
  iintro $Hout:ident $Hsrc:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.Load (.Local src))` overwriting initialized `dst`. -/
macro "live_assign_load" hwide:ident hlive:ident Hdst:ident Hsrc:ident : tactic => `(tactic| (
  iapply (live_wp_assign_load_local $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · live_side
  · live_side
  inext
  isplitl [$Hdst]; · iexact $Hdst
  isplitl [$Hsrc]; · iexact $Hsrc
  iintro $Hdst:ident $Hsrc:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local l1)) (.Load (.Local l2)))` into uninitialized `dst`. -/
macro "live_assign_binop_int_ll_uninit" hwide:ident hlive:ident Hun:ident H1:ident H2:ident Hout:ident "by" hev:term : tactic => `(tactic| (
  iapply (live_wp_assign_binop_int_ll_uninit $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · live_side
  · exact $hev
  inext
  isplitl [$Hun]; · iexact $Hun
  isplitl [$H1]; · iexact $H1
  isplitl [$H2]; · iexact $H2
  iintro $Hout:ident $H1:ident $H2:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))` into uninitialized `dst`. -/
macro "live_assign_binop_rel_lc_uninit" hwide:ident hlive:ident Hun:ident H1:ident Hout:ident : tactic => `(tactic| (
  iapply (live_wp_assign_binop_rel_lc_uninit $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · live_side
  · live_side
  · live_side
  inext
  isplitl [$Hun]; · iexact $Hun
  isplitl [$H1]; · iexact $H1
  iintro $Hout:ident $H1:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local l1)) (.Constant (.Int c) (.Int it)))` overwriting initialized `dst`. -/
macro "live_assign_binop_rel_lc" hwide:ident hlive:ident Hdst:ident H1:ident : tactic => `(tactic| (
  iapply (live_wp_assign_binop_rel_lc $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · live_side
  · live_side
  · live_side
  inext
  isplitl [$Hdst]; · iexact $Hdst
  isplitl [$H1]; · iexact $H1
  iintro $Hdst:ident $H1:ident; try dsimp only))

/-- Step Charon boolean `Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local condLoc)))`,
    branching into `trueBb` (`hb : _ = true`) and `falseBb` (`hb : _ = false`). -/
macro "live_switch_bool" hlive:ident Hcond:ident hb:ident : tactic => `(tactic| (
  iapply live_wp_switch_bool_transmute
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · live_side
  inext; isplitl [$Hcond]; · iexact $Hcond
  isplit <;> (iintro %$hb $Hcond:ident; try dsimp only [StackFrame.jumpToBlock])))

/-- Step `Terminator.Intrinsic .PrintStdout [.Load (.Local loc)] (.Local retLoc) (some nb)`. -/
macro "live_print_u64" hwide:ident hlive:ident Hout:ident HretU:ident Hval:ident : tactic => `(tactic| (
  iapply (live_wp_printStdout_u64 $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · exact ($hlive).get (by live_mem)
  · live_side
  · live_side
  inext
  isplitl [$Hout]; · iexact $Hout
  isplitl [$HretU]; · iexact $HretU
  isplitl [$Hval]; · iexact $Hval
  iintro $Hout:ident $HretU:ident $Hval:ident; try dsimp only [StackFrame.jumpToBlock]))

/-- Step function-level `Terminator.Return` via `live_wp_return_fn_live`.
    Leaves `listSep (live_local_slot_res ...) rest` and `Post ret_val` as the two subgoals. -/
macro "live_return_fn" hwide:ident hlive:ident Htok:ident HretPts:ident Hdst:ident Hcont:ident : tactic => `(tactic| (
  iapply (live_wp_return_fn_live $hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get (by live_mem)
  · dsimp only; apply ($hlive).perm_ret
    · live_mem
    · repeat (first | exact removeLocal_nil _ | (apply removeLocal_step_eq; · rfl) | (apply removeLocal_step_ne; · rfl))
  · first | assumption | rfl
  · first | exact ty_layout_unit_X86_64 | exact ty_layout_u64_X86_64 | exact ty_layout_bool_X86_64 | exact ty_layout_u8_X86_64 | rfl
  · live_side
  · live_side
  isplitl [$Htok]; · iexact $Htok
  isplitl [$HretPts]; · iexact $HretPts
  isplitl [$Hdst]; · iexact $Hdst
  isplitl [$Hcont]; · iexact $Hcont))

/-- Start a loop invariant proof at `header` via `live_wp_loop_inv`. -/
macro "live_loop" Hrec:ident Hinv:ident "with" inv:term : tactic => `(tactic| (
  iapply (live_wp_loop_inv (Inv := $inv))
  · first | exact Thread.curBlock?_jumpToBlock_append_singleton _ _ _ _ | exact Thread.curBlock?_append_singleton _ _ _ _ | rfl
  isplitl []; focus (imodintro; iintro %th_lp %hcur_lp $Hinv:ident $Hrec:ident)))

/-! ## Section 4: Ergonomics Benchmark (`gcd::gcd`, `minirust_print`, `gcd::main`) -/

section GcdLiveTacticsTest

private def ln (n : UInt32) : LocalName := ⟨⟨n⟩⟩
private def bn (n : UInt32) : BbName := ⟨⟨n⟩⟩
private def gcdFnName : FnName := ⟨⟨0⟩⟩
private def printFnName : FnName := ⟨⟨1⟩⟩
private def gcdMainFnName : FnName := ⟨⟨2⟩⟩

private def gcdFn : Function :=
  { locals := SpecMap.mk
      [(ln 0, u64Ty), (ln 1, u64Ty), (ln 2, u64Ty), (ln 3, .Bool), (ln 4, u64Ty),
       (ln 5, u64Ty), (ln 6, u64Ty), (ln 7, u64Ty), (ln 8, .Bool), (ln 9, u64Ty), (ln 10, u64Ty)]
    args := [ln 1, ln 2]
    ret := ln 0
    calling_convention := .Rust
    implicit_writes := true
    start := bn 0
    blocks := SpecMap.mk
      [ (bn 0, { statements := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive (ln 8)]
                 terminator := .Goto (bn 1), kind := .Regular })
      , (bn 1, { statements :=
                   [ .StorageLive (ln 3), .StorageLive (ln 4)
                   , .Assign (.Local (ln 4)) (.Load (.Local (ln 2)))
                   , .Assign (.Local (ln 3)) (.BinOp (.Rel .Ne) (.Load (.Local (ln 4))) (.Constant (.Int 0) u64Ty)) ]
                 terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (ln 3)))) (SpecMap.mk [(0, bn 3)]) (bn 2)
                 kind := .Regular })
      , (bn 2, { statements :=
                   [ .StorageDead (ln 4), .StorageLive (ln 5), .StorageLive (ln 6)
                   , .Assign (.Local (ln 6)) (.Load (.Local (ln 1)))
                   , .StorageLive (ln 7)
                   , .Assign (.Local (ln 7)) (.Load (.Local (ln 2)))
                   , .Assign (.Local (ln 8)) (.BinOp (.Rel .Eq) (.Load (.Local (ln 7))) (.Constant (.Int 0) u64Ty)) ]
                 terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (ln 8)))) (SpecMap.mk [(0, bn 4)]) (bn 8)
                 kind := .Regular })
      , (bn 3, { statements := [], terminator := .Goto (bn 6), kind := .Regular })
      , (bn 4, { statements :=
                   [ .Assign (.Local (ln 5)) (.BinOp (.Int .Rem) (.Load (.Local (ln 6))) (.Load (.Local (ln 7))))
                   , .StorageDead (ln 7), .StorageDead (ln 6), .StorageLive (ln 9)
                   , .Assign (.Local (ln 9)) (.Load (.Local (ln 2)))
                   , .Assign (.Local (ln 1)) (.Load (.Local (ln 9)))
                   , .StorageDead (ln 9), .StorageLive (ln 10)
                   , .Assign (.Local (ln 10)) (.Load (.Local (ln 5)))
                   , .Assign (.Local (ln 2)) (.Load (.Local (ln 10)))
                   , .StorageDead (ln 10), .StorageDead (ln 5), .StorageDead (ln 3) ]
                 terminator := .Goto (bn 7), kind := .Regular })
      , (bn 5, { statements := [], terminator := .Unreachable, kind := .Cleanup })
      , (bn 6, { statements := [.StorageDead (ln 4), .StorageDead (ln 3), .Assign (.Local (ln 0)) (.Load (.Local (ln 1)))]
                 terminator := .Return, kind := .Regular })
      , (bn 7, { statements := [], terminator := .Goto (bn 1), kind := .Regular })
      , (bn 8, { statements := [], terminator := .Intrinsic .Abort [] (.Local (ln 0)) none, kind := .Regular }) ] }

private def minirustPrintFn : Function :=
  { locals := SpecMap.mk [(ln 0, unitTy), (ln 1, u64Ty)]
    args := [ln 1]
    ret := ln 0
    calling_convention := .C
    implicit_writes := true
    start := bn 0
    blocks := SpecMap.mk
      [ (bn 0, { statements := [], terminator := .Intrinsic .PrintStdout [.Load (.Local (ln 1))] (.Local (ln 0)) (some (bn 1)), kind := .Regular })
      , (bn 1, { statements := [], terminator := .Return, kind := .Regular }) ] }

private def gcdMainFn : Function :=
  { locals := SpecMap.mk [(ln 0, unitTy), (ln 1, u64Ty), (ln 2, unitTy), (ln 3, u64Ty)]
    args := []
    ret := ln 0
    calling_convention := .Rust
    implicit_writes := true
    start := bn 0
    blocks := SpecMap.mk
      [ (bn 0, { statements := [.StorageLive (ln 1)]
                 terminator := .Call (.Constant (.FnPointer gcdFnName) fnPtrTy) .Rust
                   [.ByValue (.Constant (.Int 48) u64Ty), .ByValue (.Constant (.Int 18) u64Ty)]
                   (.Local (ln 1)) (some (bn 1)) (some (bn 2))
                 kind := .Regular })
      , (bn 1, { statements := [.StorageLive (ln 2), .StorageLive (ln 3), .Assign (.Local (ln 3)) (.Load (.Local (ln 1)))]
                 terminator := .Call (.Constant (.FnPointer printFnName) fnPtrTy) .C
                   [.InPlace (.Local (ln 3))] (.Local (ln 2)) (some (bn 3)) (some (bn 4))
                 kind := .Regular })
      , (bn 2, { statements := [], terminator := .Unreachable, kind := .Cleanup })
      , (bn 3, { statements := [.StorageDead (ln 3), .StorageDead (ln 2), .Assign (.Local (ln 0)) (.Tuple [] unitTy), .StorageDead (ln 1)]
                 terminator := .Return, kind := .Regular })
      , (bn 4, { statements := [], terminator := .Unreachable, kind := .Cleanup }) ] }

theorem minirust_print_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (v : Nat) (s : String) :
    ⊢@{IProp GF} live_fn_spec env TermPost minirustPrintFn
      (fun args => iprop(⌜args = [(.Int (Int.ofNat v), u64Ty)]⌝ ∗ output_is env.stdout s))
      (fun rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ toString v ++ "\n"))) := by
  unfold live_fn_spec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some unitTy = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨⟨%hargs, Hout⟩, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr unitTy ⟨0⟩ ⟨0⟩ ty_layout_unit_X86_64 $$ Hret_fr
      with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr minirustPrintFn.args (ln 1) [] rfl p1 [] (.Int (Int.ofNat v), u64Ty) [] $$ Hargs_fr
      with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (ln 1) p1 (.Int (Int.ofNat v)) u64Ty u64Ty ⟨8⟩ ⟨3⟩
      rfl ty_layout_u64_X86_64 $$ Harg1 with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    have hlive : LiveLocals (ln 2) fr_locals [(ln 0, ret_ptr), (ln 1, p1)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> exact rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> first | exact hloc0 | exact hloc1)
    dsimp only [callee_fr]
    live_print_u64 widePtrWf_X86_64 hlive Hout Hun0 Hp1
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hun0 HdstU Hcont
    isplitl [Htok1 Hp1]
    · simp only [listSep]
      isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts env _ (ln 1) p1 id1 ⟨8⟩ ⟨3⟩ (.Int (Int.ofNat v)) u64Ty rfl rfl hprov1)
        iframe Htok1 Hp1
      · iempintro
    · isplitr; · ipureintro; rfl
      have hout : (output_is env.stdout (s ++ toString (Int.ofNat v) ++ "\n") : IProp GF) =
          output_is env.stdout (s ++ toString v ++ "\n") := rfl
      rw [hout]; iexact Hout

private abbrev gcdLoopTh (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64))
    (fr_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : Thread (BasicMem X86_64) :=
  { stack := (callers ++ [caller_fr]) ++
      [{ func := gcdFn, locals := fr_locs,
         stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
         next_block := bn 1, next_stmt := 0, extra := () }],
    state := .Enabled, unwind_payloads := up }

theorem gcd_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (a b : Nat) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcdFn
      (fun args => iprop(⌜args = [(.Int (Int.ofNat a), u64Ty), (.Int (Int.ofNat b), u64Ty)]⌝))
      (fun rv => iprop(⌜rv = .Int (Int.ofNat (Nat.gcd a b))⌝)) := by
  unfold live_fn_spec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some u64Ty = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨%hargs, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 u64Ty ⟨8⟩ ⟨3⟩ ty_layout_u64_X86_64 $$ Hret_fr
      with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr gcdFn.args (ln 1) [ln 2] rfl p1 [p2]
      (.Int (Int.ofNat a), u64Ty) [(.Int (Int.ofNat b), u64Ty)] $$ Hargs_fr with ⟨Harg1, Hargs_fr⟩
    icases live_frame_args_pts_cons env callee_fr [ln 2] (ln 2) [] rfl p2 []
      (.Int (Int.ofNat b), u64Ty) [] $$ Hargs_fr with ⟨Harg2, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (ln 1) p1 (.Int (Int.ofNat a)) u64Ty u64Ty ⟨8⟩ ⟨3⟩
      rfl ty_layout_u64_X86_64 $$ Harg1 with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    icases live_frame_arg_pts_unpack env callee_fr (ln 2) p2 (.Int (Int.ofNat b)) u64Ty u64Ty ⟨8⟩ ⟨3⟩
      rfl ty_layout_u64_X86_64 $$ Harg2 with ⟨%id2, %⟨hloc2, _, hprov2, _, _⟩, Htok2, Hp2⟩
    have hlive : LiveLocals (ln 3) fr_locals [(ln 0, p0), (ln 1, p1), (ln 2, p2)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> exact rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> first | exact hloc0 | exact hloc1 | exact hloc2)
    dsimp only [callee_fr]
    live_validate widePtrWf_X86_64 hlive Hp1
    live_validate widePtrWf_X86_64 hlive Hp2
    live_storage_live hlive p8 id8 hprov8 Htok8 Hun8 at (ln 8)
    live_goto
    ihave Hres8 := live_local_slot_res_of_uninit env gcdFn (ln 8) p8 id8 (Size.fromBytesConst 1) Align.ONE Ty.Bool rfl rfl hprov8 $$ [Htok8 Hun8]
    · iframe Htok8 Hun8
    let Inv : Thread (BasicMem X86_64) → IProp GF := fun th => iprop(∃ fr_locs, ∃ a' b' : Nat,
      ⌜th = gcdLoopTh callers caller_fr fr_locs nb ub caller_ret_ptr up ∧
        Nat.gcd a' b' = Nat.gcd a b ∧
        LiveLocals (ln 3) fr_locs [(ln 8, p8), (ln 0, p0), (ln 1, p1), (ln 2, p2)]⌝ ∗
      live_local_slot_res X86_64 env gcdFn (ln 8, p8) ∗
      stackSlotTok X86_64 id0 .Stack p0.addr ⟨8⟩ ⟨3⟩ ∗
      live_place_pts_uninit X86_64 env { ptr := p0.widen none, aligned := true } (.own 1) u64Ty ∗
      stackSlotTok X86_64 id1 .Stack p1.addr ⟨8⟩ ⟨3⟩ ∗
      live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Int (Int.ofNat a')) u64Ty ∗
      stackSlotTok X86_64 id2 .Stack p2.addr ⟨8⟩ ⟨3⟩ ∗
      live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } (.own 1) (.Int (Int.ofNat b')) u64Ty ∗
      live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Int (Int.ofNat (Nat.gcd a b))⌝ -∗
        live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val u64Ty -∗
        threadWP env TermPost tid caller_th'))
    live_loop Hrec Hinv with Inv
    · icases Hinv with ⟨%fr_locs, %a', %b', %⟨rfl, hgcd', hlive'⟩,
        Hres8, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, HdstU, Hcont⟩
      live_storage_live hlive' p3 id3 hprov3 Htok3 Hun3 at (ln 3)
      live_storage_live hlive' p4 id4 hprov4 Htok4 Hun4 at (ln 4)
      live_assign_load_uninit widePtrWf_X86_64 hlive' Hun4 Hp2 Hp4
      live_assign_binop_rel_lc_uninit widePtrWf_X86_64 hlive' Hun3 Hp4 Hp3
      live_switch_bool hlive' Hp3 hne0
      · have hbnz : b' ≠ 0 := by simp [evalIntRelBool] at hne0; exact hne0
        live_storage_dead hlive' Htok4 Hp4 at (ln 4)
        live_storage_live hlive' p5 id5 hprov5 Htok5 Hun5 at (ln 5)
        live_storage_live hlive' p6 id6 hprov6 Htok6 Hun6 at (ln 6)
        live_assign_load_uninit widePtrWf_X86_64 hlive' Hun6 Hp1 Hp6
        live_storage_live hlive' p7 id7 hprov7 Htok7 Hun7 at (ln 7)
        live_assign_load_uninit widePtrWf_X86_64 hlive' Hun7 Hp2 Hp7
        icases live_local_slot_res_unpack env gcdFn (ln 8) p8 Ty.Bool ⟨1⟩ ⟨0⟩ rfl rfl $$ Hres8
          with ⟨%id8', %hprov8', Htok8, Hun8⟩
        live_assign_binop_rel_lc_uninit widePtrWf_X86_64 hlive' Hun8 Hp7 Hp8
        live_switch_bool hlive' Hp8 hzero
        · exfalso; simp [evalIntRelBool] at hzero; exact hbnz hzero
        · icases live_place_pts_int_canRepresent env _ (.own 1) (Int.ofNat a') u64IntTy $$ Hp6 with ⟨%ha_rep, Hp6⟩
          icases live_place_pts_int_canRepresent env _ (.own 1) (Int.ofNat b') u64IntTy $$ Hp7 with ⟨%hb_rep, Hp7⟩
          live_assign_binop_int_ll_uninit widePtrWf_X86_64 hlive' Hun5 Hp6 Hp7 Hp5 by
            (evalIntBinOp_rem_unsigned (Int.ofNat a') (Int.ofNat b') ⟨8⟩ (by decide) ha_rep hb_rep (Int.ofNat_ne_zero.mpr hbnz))
          have hrem_rep : u64IntTy.canRepresent (Int.tmod (Int.ofNat a') (Int.ofNat b')) = true :=
            u64_rem_canRepresent _ _ ha_rep hb_rep (Int.ofNat_ne_zero.mpr hbnz)
          have hrem_eq : u64IntTy.bringInBounds (Int.tmod (Int.ofNat a') (Int.ofNat b')) = Int.ofNat (a' % b') := by
            rw [bringInBounds_eq_of_canRepresent _ _ hrem_rep, nat_tmod_eq]
          rw [hrem_eq] at *
          live_storage_dead hlive' Htok7 Hp7 at (ln 7)
          live_storage_dead hlive' Htok6 Hp6 at (ln 6)
          live_storage_live hlive' p9 id9 hprov9 Htok9 Hun9 at (ln 9)
          live_assign_load_uninit widePtrWf_X86_64 hlive' Hun9 Hp2 Hp9
          live_assign_load widePtrWf_X86_64 hlive' Hp1 Hp9
          live_storage_dead hlive' Htok9 Hp9 at (ln 9)
          live_storage_live hlive' p10 id10 hprov10 Htok10 Hun10 at (ln 10)
          live_assign_load_uninit widePtrWf_X86_64 hlive' Hun10 Hp5 Hp10
          live_assign_load widePtrWf_X86_64 hlive' Hp2 Hp10
          live_storage_dead hlive' Htok10 Hp10 at (ln 10)
          live_storage_dead hlive' Htok5 Hp5 at (ln 5)
          live_storage_dead hlive' Htok3 Hp3 at (ln 3)
          live_goto; live_goto
          ihave Hres8' := live_local_slot_res_of_pts env gcdFn (ln 8) p8 id8' ⟨1⟩ ⟨0⟩
            (.Bool false) Ty.Bool rfl rfl hprov8' $$ [Htok8 Hp8]
          · iframe Htok8 Hp8
          iapply Hrec $$ [] [Hres8' Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HdstU Hcont]
          · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
          · iexists _, b', (a' % b')
            isplitr
            · ipureintro
              refine ⟨rfl, ?_, hlive'⟩
              rw [Nat.gcd_comm b' (a' % b'), ← Nat.gcd_rec b' a', Nat.gcd_comm b' a', hgcd']
            iframe Hres8' Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HdstU Hcont
      · have hbz : b' = 0 := by simp [evalIntRelBool] at hne0; exact hne0
        subst hbz
        live_goto
        live_storage_dead hlive' Htok4 Hp4 at (ln 4)
        live_storage_dead hlive' Htok3 Hp3 at (ln 3)
        live_assign_load_uninit widePtrWf_X86_64 hlive' Hun0 Hp1 Hp0
        live_return_fn widePtrWf_X86_64 hlive' Htok0 Hp0 HdstU Hcont
        isplitl [Hres8 Htok1 Hp1 Htok2 Hp2]
        · simp only [listSep]
          isplitl [Hres8]; · iexact Hres8
          isplitl [Htok1 Hp1]
          · iapply (live_local_slot_res_of_pts env _ (ln 1) p1 id1 ⟨8⟩ ⟨3⟩ (.Int (Int.ofNat a')) u64Ty rfl rfl hprov1)
            iframe Htok1 Hp1
          isplitl [Htok2 Hp2]
          · iapply (live_local_slot_res_of_pts env _ (ln 2) p2 id2 ⟨8⟩ ⟨3⟩ (.Int (Int.ofNat 0)) u64Ty rfl rfl hprov2)
            iframe Htok2 Hp2
          · iempintro
        · ipureintro; simp [← hgcd']
    · dsimp only [Inv]
      iexists _, a, b
      isplitr; · ipureintro; exact ⟨rfl, rfl, hlive⟩
      iframe Hres8 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HdstU Hcont

theorem gcd_main_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (s : String)
    (gcdPtr printPtr : ThinPointer (BasicProvenance Unit))
    (hgcd_ptr : env.fn_ptrs.get gcdFnName = some gcdPtr)
    (hgcd_fn : (env.fnFromPtr (.Ptr (gcdPtr.widen none))).run = .ret (.ok gcdFn))
    (hgcd_wf : Function.Wf X86_64 gcdFn env.prog)
    (hgcd_sz : Function.localsValidSize X86_64 gcdFn = true)
    (hprint_ptr : env.fn_ptrs.get printFnName = some printPtr)
    (hprint_fn : (env.fnFromPtr (.Ptr (printPtr.widen none))).run = .ret (.ok minirustPrintFn))
    (hprint_wf : Function.Wf X86_64 minirustPrintFn env.prog)
    (hprint_sz : Function.localsValidSize X86_64 minirustPrintFn = true) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcdMainFn
      (fun args => iprop(⌜args = []⌝ ∗ output_is env.stdout s))
      (fun rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ "6\n"))) := by
  unfold live_fn_spec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some unitTy = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨⟨%hargs, Hout⟩, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨_, _⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr unitTy ⟨0⟩ ⟨0⟩ ty_layout_unit_X86_64 $$ Hret_fr
      with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    have hlive : LiveLocals (ln 1) fr_locals [(ln 0, ret_ptr)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst hp; exact rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst hp; exact hloc0)
    dsimp only [callee_fr]
    live_storage_live hlive p1 id1 hprov1 Htok1 Hun1 at (ln 1)
    iapply (live_wp_call_frame widePtrWf_X86_64
      (Pre := fun args => iprop(⌜args = [(.Int (Int.ofNat 48), u64Ty), (.Int (Int.ofNat 18), u64Ty)]⌝))
      (Post := fun rv => iprop(⌜rv = .Int (Int.ofNat (Nat.gcd 48 18))⌝))
      (Pargs := iprop(⌜True⌝)) (Qargs := iprop(⌜True⌝))
      (evalArgs := [(.Int (Int.ofNat 48), u64Ty), (.Int (Int.ofNat 18), u64Ty)]))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hlive.get (by live_mem)
    · exact hgcd_ptr
    · exact hgcd_fn
    · exact hgcd_wf
    · exact hgcd_sz
    · rfl
    · rfl
    · rfl
    · exact checkAbiCompatibility_u64
    · iintro _
      iapply evalArgsWP_byValue_const_int; iapply evalArgsWP_byValue_const_int; iapply evalArgsWP_nil
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · simp only [listSep]
        isplitr; · iapply (val_valid_u64_nat env 48 (by decide))
        isplitr; · iapply (val_valid_u64_nat env 18 (by decide))
        iempintro
      · isplitr <;> (ipureintro; first | rfl | trivial)
    · rfl
    · intro loc cval cty hc
      simp only [gcdFn, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨u64Ty, rfl, checkAbiCompatibility_u64, ty_wf_u64_X86_64 _⟩
    inext
    isplitl [Hun1]; · iexact Hun1
    isplitl []; · ipureintro; trivial
    isplitl []; · iapply (gcd_live_fn_spec env TermPost 48 18)
    iintro %rv _ %hrv Hp1; subst hrv
    try dsimp only [StackFrame.jumpToBlock]
    have hgcd48 :
        (live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1)
          (.Int (Int.ofNat (Nat.gcd 48 18))) u64Ty : IProp GF) ⊢
        live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1)
          (.Int (Int.ofNat 6)) u64Ty := by
      have h6 : Nat.gcd 48 18 = 6 := by decide
      rw [h6]
    ihave Hp1 := hgcd48 $$ Hp1
    live_storage_live hlive p2 id2 hprov2 Htok2 Hun2 at (ln 2)
    live_storage_live hlive p3 id3 hprov3 Htok3 Hun3 at (ln 3)
    live_assign_load_uninit widePtrWf_X86_64 hlive Hun3 Hp1 Hp3
    iapply (live_wp_call_frame widePtrWf_X86_64
      (Pre := fun args => iprop(⌜args = [(.Int (Int.ofNat 6), u64Ty)]⌝ ∗ output_is env.stdout s))
      (Post := fun rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ toString 6 ++ "\n")))
      (Pargs := iprop(live_place_pts X86_64 env { ptr := p3.widen none, aligned := true } (.own 1)
        (.Int (Int.ofNat 6)) u64Ty ∗ output_is env.stdout s))
      (Qargs := live_place_pts_uninit X86_64 env { ptr := p3.widen none, aligned := true } (.own 1) u64Ty)
      (evalArgs := [(.Int (Int.ofNat 6), u64Ty)]))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hlive.get (by live_mem)
    · exact hprint_ptr
    · exact hprint_fn
    · exact hprint_wf
    · exact hprint_sz
    · rfl
    · rfl
    · rfl
    · exact checkAbiCompatibility_unit
    · iintro ⟨Hp3', Hout'⟩
      iapply evalArgsWP_inPlace_local_noSafePtrs
      · rfl
      · exact hlive.get (by live_mem)
      · exact ty_wf_u64_X86_64 _
      · exact ty_hasNoSafePtrs_u64
      isplitl [Hp3']; · iexact Hp3'
      iintro Hun3' #Hv; iapply evalArgsWP_nil
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · simp only [listSep]
        isplitr; · iexact Hv
        iempintro
      · isplitl [Hout']
        · isplitr; · ipureintro; rfl
          iexact Hout'
        · iexact Hun3'
    · rfl
    · intro loc cval cty hc
      simp only [minirustPrintFn, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩; exact ⟨u64Ty, rfl, checkAbiCompatibility_u64, ty_wf_u64_X86_64 _⟩
    inext
    isplitl [Hun2]; · iexact Hun2
    isplitl [Hp3 Hout]
    · isplitl [Hp3]; · iexact Hp3
      iexact Hout
    isplitl []; · iapply (minirust_print_live_fn_spec env TermPost 6 s)
    iintro %rv2 Hun3 ⟨%hrv2, Hout2⟩ Hp2; subst hrv2
    try dsimp only [StackFrame.jumpToBlock]
    live_storage_dead_uninit hlive Htok3 Hun3 at (ln 3)
    live_storage_dead hlive Htok2 Hp2 at (ln 2)
    live_assign_unit_uninit widePtrWf_X86_64 hlive Hun0 Hp0
    live_storage_dead hlive Htok1 Hp1 at (ln 1)
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0 HdstU Hcont
    isplitl []; · simp only [listSep]; iempintro
    · isplitr; · ipureintro; rfl
      have h6str : (s ++ "6\n" : String) = s ++ toString (6 : Nat) ++ "\n" := by
        have hrepr : Nat.repr 6 = "6" := by decide
        change s ++ "6\n" = s ++ Nat.repr 6 ++ "\n"
        rw [hrepr, String.append_assoc]; rfl
      rw [h6str]; iexact Hout2

end GcdLiveTacticsTest

end LLBC
