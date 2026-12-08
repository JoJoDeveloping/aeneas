/-
  Live `live_place_pts` Liftings of SpecialOp Specifications & `MyArc<T>` Bridge
  (`LLBC/IrisExt/LiveAtomicSpecialWP.lean`).

  Lifts all `fn_spec` and `diverging_fn_spec` theorems in `LLBC/IrisExt/AtomicSpecialWP.lean`
  onto `LLBC.live_fn_spec` and `LLBC.live_diverging_fn_spec` with `live_place_pts` view-shifts
  (preserving proportional `alloc_alive` across every atomic step with zero loss), and bridges
  `LLBC.Lib.CellAndArc`'s `arc_clone_acc` / `arc_drop_acc` directly into
  `live_fn_spec_specialOp_atomicFetchAndOp`.

  Zero `MiniRust/Poly/` dependency.

  - Section 1: `live_fn_spec` Monotonicity & `live_place_pts` Atomic View-Shift Adapters.
  - Section 2: Live `live_fn_spec` / `live_diverging_fn_spec` Liftings of All `AtomicSpecialWP` Specs.
  - Section 3: End-to-End `MyArc<T>` SpecialOp Bridge (`CellAndArc` ↔ `AtomicSpecialWP`).
-/
import Proofs.LLBC.LivePlaceWP
import Proofs.LLBC.IrisExt.AtomicSpecialWP
import Proofs.LLBC.Lib.CellAndArc

local stepindex Nat

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC

/-! ## Section 1: `live_fn_spec` Monotonicity & `live_place_pts` Atomic View-Shift Adapters -/

section LiveViewShiftAdapters

/-- Strengthen precondition and weaken postcondition for any `live_fn_spec`. -/
theorem live_fn_spec_of_mono {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (P1 P2 : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Q1 Q2 : Value (BasicProvenance Unit) → IProp GF)
    (hspec : ⊢ live_fn_spec env TermPost func P1 Q1)
    (hpre : ∀ args, P2 args ⊢ P1 args) (hpost : ∀ v, Q1 v ⊢ Q2 v) :
    ⊢ live_fn_spec env TermPost func P2 Q2 := by
  ihave #H := hspec; unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty Hmeta HP2 Hret Hargs Hcret Hcont
  ihave HP1 := hpre args $$ HP2
  iapply H $$ Hmeta HP1 Hret Hargs Hcret [Hcont]
  iintro %rv %cth Hjmp HQ1 Hcret'; ihave HQ2 := hpost rv $$ HQ1; iapply Hcont $$ Hjmp HQ2 Hcret'

/-- Lift a `fn_spec` to a `live_fn_spec` while simultaneously strengthening `Pre` and
    weakening `Post`. -/
theorem live_fn_spec_of_fn_spec_mono {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (P1 P2 : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Q1 Q2 : Value (BasicProvenance Unit) → IProp GF)
    (hspec : ⊢ fn_spec env TermPost func P1 Q1)
    (hpre : ∀ args, P2 args ⊢ P1 args) (hpost : ∀ v, Q1 v ⊢ Q2 v) :
    ⊢ live_fn_spec env TermPost func P2 Q2 := by
  iapply (fn_spec_to_live_fn_spec env TermPost func P2 Q2)
  exact fn_spec_of_mono env TermPost func P1 P2 Q1 Q2 hspec hpre hpost

/-- Lift a read-only (`dq : DFrac`) `live_place_pts` atomic view-shift to a `place_pts`
    atomic view-shift, preserving proportional `alloc_alive` across the atomic step. -/
theorem live_place_pts_read_vs_to_place_pts {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty)
    {α : Type} (mkVal : α → MrValue) (Q : α → IProp GF) {Ms : CoPset} :
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ (dq : DFrac) (a : α),
        live_place_pts T env p dq (mkVal a) ty ∗
        (live_place_pts T env p dq (mkVal a) ty ={E, Ms}=∗ Q a)) ⊢@{IProp GF}
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ (dq : DFrac) (a : α),
        place_pts T env p dq (mkVal a) ty ∗
        (place_pts T env p dq (mkVal a) ty ={E, Ms}=∗ Q a)) := by
  iintro ⟨%E, Ho⟩
  iexists E
  imod Ho with ⟨%dq, %a, Hlive, Hc⟩
  imodintro
  icases live_place_pts_acc_read env p dq (mkVal a) ty $$ Hlive with ⟨Hpts, Hback⟩
  iexists dq, a
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hc
  iapply Hback $$ Hpts'

/-- Lift a general read-modify-write (`.own 1`) `live_place_pts` atomic view-shift with an
    arbitrary pure side condition `guard` to a `place_pts` atomic view-shift. -/
theorem live_place_pts_rmw_vs_to_place_pts {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty)
    {α : Type} (guard : α → Prop) (oldMk newMk : α → MrValue) (Q : α → IProp GF) {Ms : CoPset} :
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ a : α,
        ⌜guard a⌝ ∗
        live_place_pts T env p (.own 1) (oldMk a) ty ∗
        (live_place_pts T env p (.own 1) (newMk a) ty ={E, Ms}=∗ Q a)) ⊢@{IProp GF}
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ a : α,
        ⌜guard a⌝ ∗
        place_pts T env p (.own 1) (oldMk a) ty ∗
        (place_pts T env p (.own 1) (newMk a) ty ={E, Ms}=∗ Q a)) := by
  iintro ⟨%E, Ho⟩
  iexists E
  imod Ho with ⟨%a, %hguard, Hlive, Hc⟩
  imodintro
  icases live_place_pts_acc_write env p (.own 1) (oldMk a) ty $$ Hlive with ⟨Hpts, Hback⟩
  iexists a
  isplitr; · ipureintro; exact hguard
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hc
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(newMk a) Hpts'

/-- Lift an `AtomicStore` (`.own 1`) `live_place_pts` atomic view-shift to `place_pts`. -/
theorem live_place_pts_store_vs_to_place_pts {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (newVal : MrValue) (ty : Ty)
    (Q : IProp GF) {Ms : CoPset} :
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        live_place_pts T env p (.own 1) oldVal ty ∗
        (live_place_pts T env p (.own 1) newVal ty ={E, Ms}=∗ Q)) ⊢@{IProp GF}
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        place_pts T env p (.own 1) oldVal ty ∗
        (place_pts T env p (.own 1) newVal ty ={E, Ms}=∗ Q)) := by
  iintro H
  ihave H' := live_place_pts_rmw_vs_to_place_pts env p ty
    (fun _ : MrValue => True) (fun v => v) (fun _ => newVal) (fun _ => Q) (Ms := Ms) $$ [H]
  · icases H with ⟨%E, Ho⟩; iexists E
    imod Ho with ⟨%oldVal, Hlive, Hc⟩; imodintro
    iexists oldVal; isplitr; · ipureintro; trivial
    isplitl [Hlive]; · iexact Hlive
    iexact Hc
  icases H' with ⟨%E, Ho⟩; iexists E
  imod Ho with ⟨%oldVal, _, Hpts, Hc⟩; imodintro
  iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iexact Hc

/-- Lift an `AtomicFetchAndOp` (`.own 1`) `live_place_pts` atomic view-shift to `place_pts`. -/
theorem live_place_pts_fetchAndOp_vs_to_place_pts {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (op : IntBinOp) (deltaVal : Int) (int_ty : IntType)
    (Q : Int → IProp GF) {Ms : CoPset} :
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal newVal,
        ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
          int_ty.canRepresent newVal = true⌝ ∗
        live_place_pts T env p (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env p (.own 1) (.Int newVal) (.Int int_ty) ={E, Ms}=∗ Q oldVal)) ⊢@{IProp GF}
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal newVal,
        ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
          int_ty.canRepresent newVal = true⌝ ∗
        place_pts T env p (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env p (.own 1) (.Int newVal) (.Int int_ty) ={E, Ms}=∗ Q oldVal)) := by
  iintro H
  ihave H' := live_place_pts_rmw_vs_to_place_pts env p (.Int int_ty)
    (fun (x : Int × Int) =>
      GlobalEnv.evalIntBinOp op x.1 deltaVal int_ty = .ret (.ok x.2) ∧ int_ty.canRepresent x.2 = true)
    (fun x => .Int x.1) (fun x => .Int x.2) (fun x => Q x.1) (Ms := Ms) $$ [H]
  · icases H with ⟨%E, Ho⟩; iexists E
    imod Ho with ⟨%oldVal, %newVal, %hp, Hlive, Hc⟩; imodintro
    iexists (oldVal, newVal); isplitr; · ipureintro; exact hp
    isplitl [Hlive]; · iexact Hlive
    iexact Hc
  icases H' with ⟨%E, Ho⟩; iexists E
  imod Ho with ⟨%⟨oldVal, newVal⟩, %hp, Hpts, Hc⟩; imodintro
  iexists oldVal, newVal; isplitr; · ipureintro; exact hp
  isplitl [Hpts]; · iexact Hpts
  iexact Hc

/-- Lift a conditional CAS (`curVal = oldVal → dq = .own 1`) `live_place_pts` atomic view-shift
    to `place_pts`: on `curVal = oldVal`, writes `newVal` with `.own 1`; on `curVal ≠ oldVal`,
    restores `oldVal` with `dq`. -/
theorem live_place_pts_cas_vs_to_place_pts {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (int_ty : IntType)
    (currVal newVal : Int) (Q : Int → IProp GF) {Ms : CoPset} :
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldVal,
        ⌜currVal = oldVal → dq = .own 1⌝ ∗
        live_place_pts T env p dq (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env p dq
          (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)
          ={E, Ms}=∗ Q oldVal)) ⊢@{IProp GF}
    (∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldVal,
        ⌜currVal = oldVal → dq = .own 1⌝ ∗
        place_pts T env p dq (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env p dq
          (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)
          ={E, Ms}=∗ Q oldVal)) := by
  iintro ⟨%E, Ho⟩
  iexists E
  imod Ho with ⟨%dq, %oldVal, %hdq, Hlive, Hc⟩
  imodintro
  icases live_place_pts_acc_write env p dq (.Int oldVal) (.Int int_ty) $$ Hlive with ⟨Hpts, Hback⟩
  iexists dq, oldVal
  isplitr; · ipureintro; exact hdq
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hc
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Int (if currVal = oldVal then newVal else oldVal)) Hpts'

end LiveViewShiftAdapters

/-! ## Section 2: Live `live_fn_spec` / `live_diverging_fn_spec` Liftings -/

section NonAtomicLiveSpecialOps

/-- Live `live_fn_spec` for `needs_drop::<T>()`. -/
theorem live_fn_spec_specialOp_needsDrop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (valStmts : List Statement) (b : Bool) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some .Bool)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Constant (.Bool b) .Bool)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ live_fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = .Bool b⌝)) := by
  iapply (fn_spec_to_live_fn_spec env TermPost func)
  exact fn_spec_specialOp_needsDrop hwide env TermPost func valStmts b b0 hwf_fn hret_ty hblk0 hb0_stmts hb0_term hval

/-- Live `live_fn_spec` for no-op unit-returning specialOps. -/
theorem live_fn_spec_specialOp_unit_nop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ live_fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) := by
  iapply (fn_spec_to_live_fn_spec env TermPost func)
  exact fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Live `live_fn_spec` for `assert_zero_valid::<T>()` when `zeroValid = true`. -/
theorem live_fn_spec_specialOp_assertZeroValid_ok {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ live_fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) :=
  live_fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Live `live_fn_spec` for `assert_inhabited::<T>()` when `inhabited = true`. -/
theorem live_fn_spec_specialOp_assertInhabited_ok {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ live_fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) :=
  live_fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Live `live_fn_spec` for `atomic:fence`. -/
theorem live_fn_spec_specialOp_atomicFence {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ live_fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) :=
  live_fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Live `live_diverging_fn_spec` for aborting specialOps (`assert_zero_valid` / `assert_inhabited` failure). -/
theorem live_diverging_fn_spec_specialOp_abort {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .Abort [] (.Local func.ret) none)
    (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ live_diverging_fn_spec env TermPost func (fun _ => TermPost .Abort) := by
  iapply (diverging_fn_spec_to_live_diverging_fn_spec env TermPost func (fun _ => TermPost .Abort))
  exact diverging_fn_spec_specialOp_abort hwide env TermPost func retTy valStmts b0
    hwf_fn hret_ty hblk0 hb0_stmts hb0_term hval

/-- Corollary of `live_diverging_fn_spec_specialOp_abort` when `⊢ TermPost .Abort`. -/
theorem live_diverging_fn_spec_specialOp_abort_of_term {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .Abort [] (.Local func.ret) none)
    (hval : ValidatableThinSpecialArgs func valStmts) (hterm_abort : ⊢ TermPost .Abort) :
    ⊢ live_diverging_fn_spec env TermPost func (fun _ => iprop(emp)) := by
  iapply (diverging_fn_spec_to_live_diverging_fn_spec env TermPost func (fun _ => iprop(emp)))
  exact diverging_fn_spec_specialOp_abort_of_term hwide env TermPost func retTy valStmts b0
    hwf_fn hret_ty hblk0 hb0_stmts hb0_term hval hterm_abort

end NonAtomicLiveSpecialOps

section AtomicLoadLiveSpecs

/-- Invariant-opening `live_fn_spec` for `atomic:load` at an integer type `Ty.Int int_ty`. -/
theorem live_fn_spec_specialOp_atomicLoad_int {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (int_ty : IntType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock) (ptr : ThinPointer (BasicProvenance Unit))
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)))
      (fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicLoad_int hwide env TermPost func ptrLoc ptrTy int_ty bb1 valStmts b0 b1
      ptr size tyAlign atomicAlign Q hwf_fn hargs hptr_ty hptr_no hret_ty hblk0 hb0_stmts hb0_term
      hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %h, Hvs⟩
  iexists ap; isplitr; · ipureintro; exact h
  iapply (live_place_pts_read_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    (.Int int_ty) Value.Int Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicLoad_int`. -/
theorem live_fn_spec_specialOp_atomicLoad_int_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (int_ty : IntType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (oldVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = .Int oldVal⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty))) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicLoad_int hwide env TermPost func ptrLoc ptrTy int_ty bb1 valStmts b0 b1
      ptr size tyAlign atomicAlign (fun v => iprop(⌜v = oldVal⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)))
      hwf_fn hargs hptr_ty hptr_no hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term
      hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %h, Hp⟩; iexists ap; isplitr; · ipureintro; exact h
    iexists ⊤; imodintro; iexists dq, oldVal; isplitl [Hp]; · iexact Hp
    iintro Hp'; imodintro; isplitr; · ipureintro; rfl
    iexact Hp'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hp'⟩; subst hov; isplitr; · ipureintro; exact hrv
    iexact Hp'

/-- Invariant-opening `live_fn_spec` for `atomic:load` at `Ty.Bool`. -/
theorem live_fn_spec_specialOp_atomicLoad_bool {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (Q : Bool → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some .Bool)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq b,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool
              ={E, ⊤}=∗ Q b)))
      (fun v => iprop(∃ b, ⌜v = .Bool b⌝ ∗ Q b)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicLoad_bool hwide env TermPost func ptrLoc ptrTy bb1 valStmts b0 b1 ptr Q
      hwf_fn hargs hptr_ty hptr_no hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hmax)
    ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %h, Hvs⟩
  iexists ap; isplitr; · ipureintro; exact h
  iapply (live_place_pts_read_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    .Bool Value.Bool Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicLoad_bool`. -/
theorem live_fn_spec_specialOp_atomicLoad_bool_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (b : Bool)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some .Bool)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool))
      (fun v => iprop(⌜v = .Bool b⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool)) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicLoad_bool hwide env TermPost func ptrLoc ptrTy bb1 valStmts b0 b1 ptr
      (fun v => iprop(⌜v = b⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool))
      hwf_fn hargs hptr_ty hptr_no hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hmax)
    ?_ ?_
  · intro args; iintro ⟨%ap, %h, Hp⟩; iexists ap; isplitr; · ipureintro; exact h
    iexists ⊤; imodintro; iexists dq, b; isplitl [Hp]; · iexact Hp
    iintro Hp'; imodintro; isplitr; · ipureintro; rfl
    iexact Hp'
  · intro v; iintro ⟨%bv, %hrv, %hbv, Hp'⟩; subst hbv; isplitr; · ipureintro; exact hrv
    iexact Hp'

/-- Invariant-opening `live_fn_spec` for `atomic:load` at any thin non-safe pointer `Ty.Ptr pt`. -/
theorem live_fn_spec_specialOp_atomicLoad_ptr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (pt : PtrType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align)
    (Q : ThinPointer (BasicProvenance Unit) → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hret_ty : func.locals.get func.ret = some (.Ptr pt))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq valPtr,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)
              ={E, ⊤}=∗ Q valPtr)))
      (fun v => iprop(∃ valPtr, ⌜v = .Ptr (valPtr.widen none)⌝ ∗ Q valPtr)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicLoad_ptr hwide env TermPost func ptrLoc ptrTy pt bb1 valStmts b0 b1 ptr
      atomicAlign Q hwf_fn hargs hptr_ty hptr_no hmeta hsafe hret_ty hblk0 hb0_stmts hb0_term
      hblk1 hb1_stmts hb1_term hval hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %h, Hvs⟩
  iexists ap; isplitr; · ipureintro; exact h
  iapply (live_place_pts_read_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    (.Ptr pt) (fun (vp : ThinPointer (BasicProvenance Unit)) => .Ptr (vp.widen none)) Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicLoad_ptr`. -/
theorem live_fn_spec_specialOp_atomicLoad_ptr_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (pt : PtrType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr valPtr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hret_ty : func.locals.get func.ret = some (.Ptr pt))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)))
      (fun v => iprop(⌜v = .Ptr (valPtr.widen none)⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt))) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicLoad_ptr hwide env TermPost func ptrLoc ptrTy pt bb1 valStmts b0 b1
      ptr atomicAlign (fun vp => iprop(⌜vp = valPtr⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)))
      hwf_fn hargs hptr_ty hptr_no hmeta hsafe hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term
      hval hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %h, Hp⟩; iexists ap; isplitr; · ipureintro; exact h
    iexists ⊤; imodintro; iexists dq, valPtr; isplitl [Hp]; · iexact Hp
    iintro Hp'; imodintro; isplitr; · ipureintro; rfl
    iexact Hp'
  · intro v; iintro ⟨%vp, %hrv, %hvp, Hp'⟩; subst hvp; isplitr; · ipureintro; exact hrv
    iexact Hp'

end AtomicLoadLiveSpecs

section AtomicStoreLiveSpecs

/-- Invariant-opening `live_fn_spec` for `atomic:store` at an integer type `Ty.Int int_ty`. -/
theorem live_fn_spec_specialOp_atomicStore_int {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (val : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int val, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty)
              ={E, ⊤}=∗ Q)))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicStore_int hwide env TermPost func ptrLoc valLoc ptrTy int_ty
      retTy bb1 valStmts b0 b1 ptr val size tyAlign atomicAlign Q
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hvs⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iapply (live_place_pts_store_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    (.Int val) (.Int int_ty) Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicStore_int`. -/
theorem live_fn_spec_specialOp_atomicStore_int_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal : Value (BasicProvenance Unit)) (val : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int val, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty)))
      (fun v => iprop(⌜v = unitValue⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty))) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicStore_int hwide env TermPost func ptrLoc valLoc ptrTy int_ty
      retTy bb1 valStmts b0 b1 ptr val size tyAlign atomicAlign
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty))
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hpts⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iexists ⊤; imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; imodintro; iexact Hpts'

/-- Invariant-opening `live_fn_spec` for `atomic:store` at `Ty.Bool`. -/
theorem live_fn_spec_specialOp_atomicStore_bool {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (b : Bool) (Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some .Bool)
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Bool ∨ IsAbiThinTarget .Bool)) →
      ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Bool b, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Bool ∨ IsAbiThinTarget .Bool)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
              ={E, ⊤}=∗ Q)))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicStore_bool hwide env TermPost func ptrLoc valLoc ptrTy
      retTy bb1 valStmts b0 b1 ptr b Q hwf_fn hargs hptr_ty hptr_no hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hmax) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hvs⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iapply (live_place_pts_store_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    (.Bool b) .Bool Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicStore_bool`. -/
theorem live_fn_spec_specialOp_atomicStore_bool_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal : Value (BasicProvenance Unit)) (b : Bool)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some .Bool)
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Bool ∨ IsAbiThinTarget .Bool)) →
      ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Bool b, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Bool ∨ IsAbiThinTarget .Bool)⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool))
      (fun v => iprop(⌜v = unitValue⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool)) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicStore_bool hwide env TermPost func ptrLoc valLoc ptrTy
      retTy bb1 valStmts b0 b1 ptr b
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool)
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hmax) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hpts⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iexists ⊤; imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; imodintro; iexact Hpts'

/-- Invariant-opening `live_fn_spec` for `atomic:store` at any thin non-safe pointer `Ty.Ptr pt`. -/
theorem live_fn_spec_specialOp_atomicStore_ptr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (pt : PtrType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr valPtr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align) (Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hval_ty : func.locals.get valLoc = some (.Ptr pt))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))) →
      ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Ptr (valPtr.widen none), argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
              ={E, ⊤}=∗ Q)))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicStore_ptr hwide env TermPost func ptrLoc valLoc ptrTy pt
      retTy bb1 valStmts b0 b1 ptr valPtr atomicAlign Q
      hwf_fn hargs hptr_ty hptr_no hmeta hsafe hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hvs⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iapply (live_place_pts_store_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    (.Ptr (valPtr.widen none)) (.Ptr pt) Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicStore_ptr`. -/
theorem live_fn_spec_specialOp_atomicStore_ptr_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (pt : PtrType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal : Value (BasicProvenance Unit))
    (valPtr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hval_ty : func.locals.get valLoc = some (.Ptr pt))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))) →
      ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Ptr (valPtr.widen none), argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt)))
      (fun v => iprop(⌜v = unitValue⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt))) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicStore_ptr hwide env TermPost func ptrLoc valLoc ptrTy pt
      retTy bb1 valStmts b0 b1 ptr valPtr atomicAlign
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt))
      hwf_fn hargs hptr_ty hptr_no hmeta hsafe hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hpts⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iexists ⊤; imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; imodintro; iexact Hpts'

end AtomicStoreLiveSpecs

section AtomicFetchAndOpLiveSpecs

/-- Invariant-opening `live_fn_spec` for `atomic:xadd` / `atomic:xsub` (`AtomicFetchAndOp op`). -/
theorem live_fn_spec_specialOp_atomicFetchAndOp {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (op : IntBinOp) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic (.AtomicFetchAndOp op) [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal newVal,
            ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
              int_ty.canRepresent newVal = true⌝ ∗
            live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)))
      (fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicFetchAndOp hwide env TermPost func ptrLoc valLoc ptrTy int_ty
      op bb1 valStmts b0 b1 ptr deltaVal size tyAlign atomicAlign Q
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hvs⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  iapply (live_place_pts_fetchAndOp_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    op deltaVal int_ty Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicFetchAndOp`. -/
theorem live_fn_spec_specialOp_atomicFetchAndOp_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (op : IntBinOp) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal deltaVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic (.AtomicFetchAndOp op) [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true)
    (heval : GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal))
    (hnew_rep : int_ty.canRepresent newVal = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = .Int oldVal⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty))) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicFetchAndOp hwide env TermPost func ptrLoc valLoc ptrTy int_ty
      op bb1 valStmts b0 b1 ptr deltaVal size tyAlign atomicAlign
      (fun ov => iprop(⌜ov = oldVal⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty)))
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Hpts⟩
    iexists ap, av; isplitr; · ipureintro; exact h
    iexists ⊤; imodintro; iexists oldVal, newVal
    isplitr; · ipureintro; exact ⟨heval, hnew_rep⟩
    isplitl [Hpts]; · iexact Hpts
    iintro Hpts'; imodintro; isplitr; · ipureintro; rfl
    iexact Hpts'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hpts'⟩; subst hov; isplitr; · ipureintro; exact hrv
    iexact Hpts'

end AtomicFetchAndOpLiveSpecs

section MultiBlockAtomicLiveSpecs

/-- Invariant-opening `live_fn_spec` for `atomic:cxchg` / `atomic:cxchgweak`. -/
theorem live_fn_spec_specialOp_atomicCompareExchange {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc oldLoc newLoc prevLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout) (boolFirst : Bool)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (currVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, oldLoc, newLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hold_ty : func.locals.get oldLoc = some (.Int int_ty))
    (hnew_ty : func.locals.get newLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hprev_ne_ret : prevLoc ≠ func.ret) (hprev_notin_args : prevLoc ∉ func.args)
    (hret_eq : retTy = cxchgRetTy int_ty o0 o1 hl boolFirst)
    (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive prevLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)] (.Local prevLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements =
      [.Assign (.Local func.ret) (.Tuple (cxchgTupElems prevLoc oldLoc boolFirst) retTy), .StorageDead prevLoc])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = oldLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
        (p.1 = newLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argOldTy argNewTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int currVal, argOldTy), (.Int newVal, argNewTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argOldTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
          (argNewTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            ⌜currVal = oldVal → dq = .own 1⌝ ∗
            live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
              (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)))
      (fun v => iprop(∃ oldVal, ⌜v = cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst⌝ ∗ Q oldVal)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicCompareExchange hwide env TermPost func ptrLoc oldLoc newLoc prevLoc
      ptrTy int_ty o0 o1 hl boolFirst retTy bb1 valStmts b0 b1 ptr currVal newVal size tyAlign atomicAlign Q
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hold_ty hnew_ty hprev_ty hprev_ne_ret hprev_notin_args
      hret_eq hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal)
    ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %ao, %an, %h, Hvs⟩
  iexists ap, ao, an; isplitr; · ipureintro; exact h
  iapply (live_place_pts_cas_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
    int_ty currVal newVal Q) $$ Hvs

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicCompareExchange`. -/
theorem live_fn_spec_specialOp_atomicCompareExchange_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc oldLoc newLoc prevLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout) (boolFirst : Bool)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (oldVal currVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, oldLoc, newLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hold_ty : func.locals.get oldLoc = some (.Int int_ty))
    (hnew_ty : func.locals.get newLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hprev_ne_ret : prevLoc ≠ func.ret) (hprev_notin_args : prevLoc ∉ func.args)
    (hret_eq : retTy = cxchgRetTy int_ty o0 o1 hl boolFirst)
    (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive prevLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)] (.Local prevLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements =
      [.Assign (.Local func.ret) (.Tuple (cxchgTupElems prevLoc oldLoc boolFirst) retTy), .StorageDead prevLoc])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = oldLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
        (p.1 = newLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true)
    (hdq : currVal = oldVal → dq = .own 1) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argOldTy argNewTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int currVal, argOldTy), (.Int newVal, argNewTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argOldTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
          (argNewTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty))) := by
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicCompareExchange hwide env TermPost func ptrLoc oldLoc newLoc prevLoc
      ptrTy int_ty o0 o1 hl boolFirst retTy bb1 valStmts b0 b1 ptr currVal newVal size tyAlign atomicAlign
      (fun ov => iprop(⌜ov = oldVal⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)))
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hold_ty hnew_ty hprev_ty hprev_ne_ret hprev_notin_args
      hret_eq hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %ao, %an, %h, Hpts⟩
    iexists ap, ao, an; isplitr; · ipureintro; exact h
    iexists ⊤; imodintro; iexists dq, oldVal; isplitr; · ipureintro; exact hdq
    isplitl [Hpts]; · iexact Hpts
    iintro Hpts'; imodintro; isplitr; · ipureintro; rfl
    iexact Hpts'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hpts'⟩; subst hov; isplitr; · ipureintro; exact hrv
    iexact Hpts'

/-- Invariant-opening `live_fn_spec` for the 5-block CAS loop
    (`atomic:xchg`, `atomic:or`, `atomic:and`, `atomic:xor`). -/
theorem live_fn_spec_specialOp_atomicCasLoop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc curLoc prevLoc nextLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (op : CasLoopOp)
    (bb1 bb2 bb3 bb4 : BbName) (cases : SpecMap Int BbName)
    (valStmts : List Statement) (b0 b1 b2 b3 b4 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (R : IProp GF) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hcur_ty : func.locals.get curLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hnext_ty : func.locals.get nextLoc = some (.Int int_ty))
    (hcp : curLoc ≠ prevLoc) (hcn : curLoc ≠ nextLoc) (hpn : prevLoc ≠ nextLoc)
    (hcr : curLoc ≠ func.ret) (hpr : prevLoc ≠ func.ret) (hnr : nextLoc ≠ func.ret)
    (hca : curLoc ∉ func.args) (hpa : prevLoc ∉ func.args) (hna : nextLoc ∉ func.args)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements = [.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc valLoc)])
    (hb1_term : b1.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] (.Local prevLoc) (some bb2))
    (hblk2 : func.blocks.get bb2 = some b2) (hb2_stmts : b2.statements = [])
    (hb2_term : b2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
      (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))) cases bb3)
    (hcases0 : cases.get 0 = none) (hcases1 : cases.get 1 = some bb4)
    (hblk3 : func.blocks.get bb3 = some b3)
    (hb3_stmts : b3.statements = [.Assign (.Local curLoc) (.Load (.Local prevLoc))])
    (hb3_term : b3.terminator = .Goto bb1)
    (hblk4 : func.blocks.get bb4 = some b4)
    (hb4_stmts : b4.statements =
      [.Assign (.Local func.ret) (.Load (.Local prevLoc)),
       .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc])
    (hb4_term : b4.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        R ∗
        (□ (R -∗ ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq c0,
            live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty)
              ={E, ⊤}=∗ R))) ∗
        (□ (∀ curVal : Int, R -∗ ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            ⌜curVal = oldVal → dq = .own 1⌝ ∗
            live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
              (.Int (if curVal = oldVal then evalCasLoopOp op curVal deltaVal int_ty else oldVal))
              (.Int int_ty)
              ={E, ⊤}=∗ if curVal = oldVal then Q oldVal else R)))))
      (fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)) := by
  refine live_fn_spec_of_fn_spec_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicCasLoop hwide env TermPost func ptrLoc valLoc curLoc prevLoc nextLoc
      ptrTy int_ty op bb1 bb2 bb3 bb4 cases valStmts b0 b1 b2 b3 b4 ptr deltaVal size tyAlign atomicAlign R Q
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hcur_ty hprev_ty hnext_ty
      hcp hcn hpn hcr hpr hnr hca hpa hna
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hblk2 hb2_stmts hb2_term hcases0 hcases1
      hblk3 hb3_stmts hb3_term hblk4 hb4_stmts hb4_term hval hlay hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, HR, #Hload, #Hcas⟩
  iexists ap, av; isplitr; · ipureintro; exact h
  isplitl [HR]; · iexact HR
  isplitr
  · imodintro; iintro HR_in
    iapply (live_place_pts_read_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
      (.Int int_ty) Value.Int (fun _ => R))
    iapply Hload $$ HR_in
  · imodintro; iintro %curVal HR_in
    iapply (live_place_pts_cas_vs_to_place_pts env { ptr := ptr.widen none, aligned := true }
      int_ty curVal (evalCasLoopOp op curVal deltaVal int_ty)
      (fun oldVal => if curVal = oldVal then Q oldVal else R))
    iapply Hcas $$ %curVal HR_in

/-- Direct `live_place_pts` corollary of `live_fn_spec_specialOp_atomicCasLoop`. -/
theorem live_fn_spec_specialOp_atomicCasLoop_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc curLoc prevLoc nextLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (op : CasLoopOp)
    (bb1 bb2 bb3 bb4 : BbName) (cases : SpecMap Int BbName)
    (valStmts : List Statement) (b0 b1 b2 b3 b4 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hcur_ty : func.locals.get curLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hnext_ty : func.locals.get nextLoc = some (.Int int_ty))
    (hcp : curLoc ≠ prevLoc) (hcn : curLoc ≠ nextLoc) (hpn : prevLoc ≠ nextLoc)
    (hcr : curLoc ≠ func.ret) (hpr : prevLoc ≠ func.ret) (hnr : nextLoc ≠ func.ret)
    (hca : curLoc ∉ func.args) (hpa : prevLoc ∉ func.args) (hna : nextLoc ∉ func.args)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements = [.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc valLoc)])
    (hb1_term : b1.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] (.Local prevLoc) (some bb2))
    (hblk2 : func.blocks.get bb2 = some b2) (hb2_stmts : b2.statements = [])
    (hb2_term : b2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
      (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))) cases bb3)
    (hcases0 : cases.get 0 = none) (hcases1 : cases.get 1 = some bb4)
    (hblk3 : func.blocks.get bb3 = some b3)
    (hb3_stmts : b3.statements = [.Assign (.Local curLoc) (.Load (.Local prevLoc))])
    (hb3_term : b3.terminator = .Goto bb1)
    (hblk4 : func.blocks.get bb4 = some b4)
    (hb4_stmts : b4.statements =
      [.Assign (.Local func.ret) (.Load (.Local prevLoc)),
       .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc])
    (hb4_term : b4.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = .Int oldVal⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
          (.Int (evalCasLoopOp op oldVal deltaVal int_ty)) (.Int int_ty))) := by
  let R : IProp GF :=
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)
  let Q : Int → IProp GF := fun v => iprop(⌜v = oldVal⌝ ∗
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
      (.Int (evalCasLoopOp op oldVal deltaVal int_ty)) (.Int int_ty))
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicCasLoop hwide env TermPost func ptrLoc valLoc curLoc prevLoc nextLoc
      ptrTy int_ty op bb1 bb2 bb3 bb4 cases valStmts b0 b1 b2 b3 b4 ptr deltaVal size tyAlign atomicAlign R Q
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hcur_ty hprev_ty hnext_ty
      hcp hcn hpn hcr hpr hnr hca hpa hna
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hblk2 hb2_stmts hb2_term hcases0 hcases1
      hblk3 hb3_stmts hb3_term hblk4 hb4_stmts hb4_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Hpts⟩
    iexists ap, av; isplitr; · ipureintro; exact h
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · imodintro; iintro HR_in
      iexists ⊤; imodintro; iexists (.own 1), oldVal
      isplitl [HR_in]; · iexact HR_in
      iintro Hpts'; imodintro; iexact Hpts'
    · imodintro; iintro %curVal HR_in
      iexists ⊤; imodintro; iexists (.own 1), oldVal
      isplitr; · ipureintro; intro _; rfl
      isplitl [HR_in]; · iexact HR_in
      iintro Hpts'; imodintro
      by_cases hdec : curVal = oldVal
      · subst hdec
        have hres : (if curVal = curVal then Q curVal else R) = Q curVal := by simp
        rw [hres]
        have hq : live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
              (.Int (if curVal = curVal then evalCasLoopOp op curVal deltaVal int_ty else curVal)) (.Int int_ty) ⊢@{IProp GF}
            Q curVal := by
          simp only [↓reduceIte]; iintro H; isplitr; · ipureintro; rfl
          iexact H
        iapply hq; iexact Hpts'
      · have hres : (if curVal = oldVal then Q oldVal else R) = R := by simp [hdec]
        rw [hres]
        have hr : live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
              (.Int (if curVal = oldVal then evalCasLoopOp op curVal deltaVal int_ty else oldVal)) (.Int int_ty) ⊢ R := by
          simp only [hdec, ↓reduceIte]; exact .rfl
        iapply hr; iexact Hpts'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hpts'⟩; subst hov
    isplitr; · ipureintro; exact hrv
    iexact Hpts'

end MultiBlockAtomicLiveSpecs

/-! ## Section 3: End-to-End `MyArc<T>` SpecialOp Bridge (`CellAndArc` ↔ `AtomicSpecialWP`) -/

section MyArcSpecialOpBridge

open LLBC.Lib

/-- End-to-end `live_fn_spec` for `MyArc<T>::clone`'s `AtomicUsize::fetch_add(1)` specialOp,
    plugging `LLBC.Lib.arc_clone_acc` directly into `live_fn_spec_specialOp_atomicFetchAndOp`.
    Consumes `arcHandle ... q v P ∗ arcCredit γ 1` and returns `oldCount`
    (`1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧ canRepresent oldCount`) together with two
    half-handles `arcHandle ... q.half v P ∗ arcHandle ... q.half v P`. -/
theorem live_fn_spec_myArc_fetch_add_clone {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty)
    (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int (IntType.usizeTy T)))
    (hret_ty : func.locals.get func.ret = some (.Int (IntType.usizeTy T)))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic (.AtomicFetchAndOp .Add) [.Load (.Local ptrLoc), .Load (.Local valLoc)]
        (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr ((L.countPtr ptr).widen none), argPtrTy), (.Int 1, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))⌝ ∗
        arcHandle N env ptr L id cap γ q v P ∗
        arcCredit γ 1))
      (fun ret => iprop(∃ oldCount : Nat,
        ⌜ret = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
        arcHandle N env ptr L id cap γ q.half v P ∗
        arcHandle N env ptr L id cap γ q.half v P)) := by
  let Q : Int → IProp GF := fun oldVal => iprop(∃ oldCount : Nat,
    ⌜oldVal = Int.ofNat oldCount ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
    arcHandle N env ptr L id cap γ q.half v P ∗
    arcHandle N env ptr L id cap γ q.half v P)
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicFetchAndOp hwide env TermPost func ptrLoc valLoc ptrTy
      (IntType.usizeTy T) .Add bb1 valStmts b0 b1 (L.countPtr ptr) 1 size tyAlign atomicAlign Q
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Harc⟩
    iexists ap, av; isplitr; · ipureintro; exact h
    iexists (⊤ \ ↑N)
    imod (arc_clone_acc (Ms := ⊤) N env ptr L id cap γ q v P CoPset.subseteq_top) $$ Harc with
      ⟨%oldCount, %⟨hle1, hle_cap, hnRep, hsuccRep⟩, Hcnt, Hclose⟩
    have heq_int : Int.ofNat oldCount + 1 = Int.ofNat (oldCount + 1) := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    imodintro
    iexists (Int.ofNat oldCount), (Int.ofNat (oldCount + 1))
    isplitr
    · ipureintro
      refine ⟨?_, hsuccRep⟩
      rw [show GlobalEnv.evalIntBinOp .Add (Int.ofNat oldCount) 1 (IntType.usizeTy T) =
          .ret (.ok (Int.ofNat oldCount + 1)) from rfl, heq_int]
    rw [← L.countPlace_eq ptr]
    isplitl [Hcnt]; · iexact Hcnt
    iintro Hcnt'
    imod Hclose $$ Hcnt' with ⟨Ha, Hb⟩
    imodintro
    iexists oldCount
    isplitr; · ipureintro; exact ⟨rfl, hle1, hle_cap, hnRep⟩
    iframe Ha Hb
  · intro ret; iintro ⟨%oldVal, %hret, %oldCount, %⟨hold_eq, hle1, hle_cap, hnRep⟩, Ha, Hb⟩
    subst hold_eq
    iexists oldCount
    isplitr; · ipureintro; exact ⟨hret, hle1, hle_cap, hnRep⟩
    iframe Ha Hb

/-- End-to-end `live_fn_spec` for `MyArc<T>::drop`'s `AtomicUsize::fetch_sub(1)` specialOp,
    plugging `LLBC.Lib.arc_drop_acc` directly into `live_fn_spec_specialOp_atomicFetchAndOp`.
    Consumes `arcHandle ... q v P` and returns `prev`
    (`1 ≤ prev ∧ prev ≤ cap ∧ canRepresent prev`) together with either `arcCredit γ 1` (`prev > 1`)
    or full `stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
    live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple ...) L.innerTy ∗ ▷ P v` (`prev = 1`). -/
theorem live_fn_spec_myArc_fetch_sub_drop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty)
    (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int (IntType.usizeTy T)))
    (hret_ty : func.locals.get func.ret = some (.Int (IntType.usizeTy T)))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic (.AtomicFetchAndOp .Sub) [.Load (.Local ptrLoc), .Load (.Local valLoc)]
        (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    ⊢ live_fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr ((L.countPtr ptr).widen none), argPtrTy), (.Int 1, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int (IntType.usizeTy T) ∨ IsAbiThinTarget (.Int (IntType.usizeTy T)))⌝ ∗
        arcHandle N env ptr L id cap γ q v P))
      (fun ret => iprop(∃ prev : Nat,
        ⌜ret = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
        if prev = 1 then
          stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
          live_place_pts T env (L.innerPlace ptr) (.own 1)
            (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗
          ▷ P v
        else
          arcCredit γ 1)) := by
  let Q : Int → IProp GF := fun oldVal => iprop(∃ prev : Nat,
    ⌜oldVal = Int.ofNat prev ∧ 1 ≤ prev ∧ prev ≤ cap ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
    if prev = 1 then
      stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
      live_place_pts T env (L.innerPlace ptr) (.own 1)
        (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗
      ▷ P v
    else
      arcCredit γ 1)
  refine live_fn_spec_of_mono env TermPost func _ _ _ _
    (live_fn_spec_specialOp_atomicFetchAndOp hwide env TermPost func ptrLoc valLoc ptrTy
      (IntType.usizeTy T) .Sub bb1 valStmts b0 b1 (L.countPtr ptr) 1 size tyAlign atomicAlign Q
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Harc⟩
    iexists ap, av; isplitr; · ipureintro; exact h
    iexists (⊤ \ ↑N)
    imod (arc_drop_acc (Ms := ⊤) N env ptr L id cap γ q v P CoPset.subseteq_top) $$ Harc with
      ⟨%prev, %⟨hle1, hle_cap, hnRep, hpredRep⟩, Hcnt, Hclose⟩
    have heq_int : Int.ofNat prev - 1 = Int.ofNat (prev - 1) := (Int.ofNat_sub hle1).symm
    imodintro
    iexists (Int.ofNat prev), (Int.ofNat (prev - 1))
    isplitr
    · ipureintro
      refine ⟨?_, hpredRep⟩
      rw [show GlobalEnv.evalIntBinOp .Sub (Int.ofNat prev) 1 (IntType.usizeTy T) =
          .ret (.ok (Int.ofNat prev - 1)) from rfl, heq_int]
    rw [← L.countPlace_eq ptr]
    isplitl [Hcnt]; · iexact Hcnt
    iintro Hcnt'
    imod Hclose $$ Hcnt' with Hres
    imodintro
    iexists prev
    isplitr; · ipureintro; exact ⟨rfl, hle1, hle_cap, hnRep⟩
    iexact Hres
  · intro ret; iintro ⟨%oldVal, %hret, %prev, %⟨hold_eq, hle1, hle_cap, hnRep⟩, Hres⟩
    subst hold_eq
    iexists prev
    isplitr; · ipureintro; exact ⟨hret, hle1, hle_cap, hnRep⟩
    iexact Hres

end MyArcSpecialOpBridge

end LLBC.IrisExt
