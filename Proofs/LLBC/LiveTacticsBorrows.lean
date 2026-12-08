import Proofs.LLBC.LiveTactics
import Proofs.LLBC.RegionAbs
import Proofs.LLBC.Lib.CellAndArc
import Proofs.LLBC.LivePlaceDst

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open LLBC.IrisExt LLBC.Lib

/-!
# LiveTacticsBorrows

High-level `cfg_region_wp` combinators, tactic wrappers, and smoke tests for:
1. Borrows (`&T` / `&mut T`), pointer/reference deref loads/stores, reborrows, and `RegionAbs`
2. Struct/tuple fields, enums/discriminants, slices/`split_at_mut`, `Box<T>`, and `CellAndArc`
3. Ergonomic `live_*` borrow & ADT tactics
4. Compact end-to-end `live_fn_spec` smoke tests
-/

/-! ## Section 1: Pointee / Pointer Helpers, Borrows, & RegionAbs Combinators -/

section PointeeAndPtrHelpers

def sizedPointee (sz : Size) (al : Align) (inh : Bool := true)
    (uc : UnsafeCellStrategy := .Sized []) (frz unp : Bool := true) : PointeeInfo :=
  ⟨.Sized sz al, inh, uc, frz, unp⟩

def u64Pointee : PointeeInfo := sizedPointee ⟨8⟩ ⟨3⟩ true

def u8Pointee : PointeeInfo := sizedPointee ⟨1⟩ ⟨0⟩ true

def boolPointee : PointeeInfo := sizedPointee ⟨1⟩ ⟨0⟩ true

def unitPointee : PointeeInfo := sizedPointee ⟨0⟩ ⟨0⟩ true

def slicePointee (elemSz : Size) (elemAl : Align) (inh : Bool := true)
    (uc : UnsafeCellStrategy := .Slice []) (frz unp : Bool := true) : PointeeInfo :=
  ⟨.Slice elemSz elemAl, inh, uc, frz, unp⟩

abbrev refTy (mutbl : Mutability) (pointee : PointeeInfo) : Ty := .Ptr (.Ref mutbl pointee)

abbrev mutRefTy (pointee : PointeeInfo) : Ty := refTy .Mutable pointee

abbrev shrRefTy (pointee : PointeeInfo) : Ty := refTy .Immutable pointee

abbrev boxTy (pointee : PointeeInfo) : Ty := .Ptr (.Box pointee)

abbrev rawPtrTy (metaKind : PointerMetaKind := .None) : Ty := .Ptr (.Raw metaKind)

theorem sizedPointee_wf {T : Type} [Target T] {prog : Program}
    {sz : Size} {al : Align} {inh frz unp : Bool}
    (hvalid : Target.validSize T sz = true) :
    PointeeInfo.checkWf T prog (sizedPointee sz al inh (.Sized []) frz unp) = .ok () := by
  simp [sizedPointee, PointeeInfo.checkWf, LayoutStrategy.checkWf,
    UnsafeCellStrategy.checkWf, hvalid]
  rfl

theorem ty_wf_u64MutRef_X86_64 (prog : Program) :
    Ty.Wf X86_64 prog (mutRefTy u64Pointee) := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, u64Pointee, sizedPointee,
    PointeeInfo.checkWf, LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf,
    Target.validSize]
  rfl

theorem ty_wf_u64ShrRef_X86_64 (prog : Program) :
    Ty.Wf X86_64 prog (shrRefTy u64Pointee) := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, u64Pointee, sizedPointee,
    PointeeInfo.checkWf, LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf,
    Target.validSize]
  rfl

theorem ty_wf_u64Box_X86_64 (prog : Program) :
    Ty.Wf X86_64 prog (boxTy u64Pointee) := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, u64Pointee, sizedPointee,
    PointeeInfo.checkWf, LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf,
    Target.validSize]
  rfl

theorem ty_wf_rawThinPtr_X86_64 (prog : Program) :
    Ty.Wf X86_64 prog (rawPtrTy .None) := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf]
  rfl

theorem ty_layout_ptr_X86_64 (pt : PtrType)
    (hnone : pt.metaKind = .None) :
    Ty.layout? X86_64 (.Ptr pt) = some (.Sized ⟨8⟩ ⟨3⟩) := by
  simp [Ty.layout?, hnone, Target.ptrSize, Target.ptrAlign]
  rfl

theorem ty_hasNoSafePtrs_rawPtr (mk : PointerMetaKind) :
    (rawPtrTy mk).hasNoSafePtrs = true := by simp [rawPtrTy, Ty.hasNoSafePtrs, PtrType.safePointee]

theorem checkAbiCompatibility_ref_thin_refl (mutbl : Mutability) (pointee : PointeeInfo)
    (hnone : pointee.layout.metaKind = .None) :
    checkAbiCompatibility (refTy mutbl pointee) (refTy mutbl pointee) = .ret true := by
  simp [checkAbiCompatibility, refTy, PtrType.metaKind, hnone]
  rfl

theorem checkAbiCompatibility_thin_ptr_refl (pt : PtrType)
    (hnone : pt.metaKind = .None) :
    checkAbiCompatibility (.Ptr pt) (.Ptr pt) = .ret true := by
  simp [checkAbiCompatibility, hnone]
  rfl

theorem live_place_inbounds_of_stack
    {T : Type} [Target T] {p : MrPlace} {sz : Size} (hpos : 0 < p.ptr.thin_pointer.addr)
    (hinb : SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true) :
    SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true := by
  exact specInt_inBounds_unsigned_le (Int.le_of_lt hpos) (Int.le_add_of_nonneg_right (Int.natCast_nonneg sz.raw)) hinb

theorem live_ptr_valid_ref_sized
    {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (p : MrPlace) (mutbl : Mutability)
    (sz : Size) (al : Align) (uc : UnsafeCellStrategy) (frz unp : Bool)
    (hmeta : p.ptr.metadata = none) (hpos : p.ptr.thin_pointer.addr ≠ 0) (hal : al.isAligned p.ptr.thin_pointer.addr = true)
    (hinb_addr : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hinb_sz : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true) :
    ⊢@{IProp GF} ptr_valid T env p.ptr (.Ref mutbl (sizedPointee sz al true uc frz unp)) := by
  simp [ptr_valid, sizedPointee, LayoutStrategy.metaKind,
    PtrType.metaKind, PtrType.safePointee, hmeta, hpos, hinb_addr]
  isplitr; · exact BI.pure_intro trivial
  isplitr; · exact BI.pure_intro trivial
  iexists sz, al
  apply BI.pure_intro
  refine ⟨?_, ?_, hinb_sz, hal⟩
  · simp [GlobalEnv.computeSize]; rfl
  · simp [GlobalEnv.computeAlign]; rfl

theorem live_val_valid_ptr
    {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (pt : PtrType) :
    ptr_valid T env ptr pt ⊢@{IProp GF} val_valid T env (.Ptr ptr) (.Ptr pt) := by simp [val_valid]

theorem live_ptr_valid_of_val_valid
    {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (v : MrValue) (pt : PtrType) :
    val_valid T env v (.Ptr pt) ⊢@{IProp GF} ∃ ptr, ⌜v = .Ptr ptr⌝ ∗ ptr_valid T env ptr pt := by
  cases v <;> simp [val_valid]
  · iintro %H; exact False.elim H
  · iintro %H; exact False.elim H
  · iintro Hpv
    iexists _
    isplitr; · apply BI.pure_intro; rfl
    iexact Hpv
  · iintro %H; exact False.elim H
  · iintro %H; exact False.elim H
  · iintro %H; exact False.elim H

theorem live_checkValueDeref_ptr_sized
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset} (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (pointee_ty : Ty) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align)
    (hsafe : ptr_ty.safePointee = some pointee) (hsize : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : pointee_ty.layout? T = some (.Sized size al)) :
    iprop(live_place_pts T env p dq v pointee_ty ∗ live_place_inbounds T p size) ⊢
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr ptr_ty))) @>
        langH T SpawnOblig TermPost;
        Ms{{ _u, iprop(live_place_pts T env p dq v pointee_ty ∗ live_place_inbounds T p size) }} := by
  iintro ⟨Hpts, #Hinb⟩
  ihave Hchk := iwp_checkValueDerefLang_ptr_live SpawnOblig TermPost tid env p dq v pointee_ty ptr_ty
    pointee size al hsafe hsize hlay $$ [Hpts]
  · iframe Hpts Hinb
  iapply (IrisITree.wpi_wand (Φ := fun _ => live_place_pts T env p dq v pointee_ty)) $$ Hchk
  iintro %_ Hpts'
  iframe Hpts' Hinb

/-- `D` predicate bundling `live_place_pts` and persistent `live_place_inbounds` for a `mutRefHandle`. -/
def liveMutRefD
    (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (pt_ty : Ty) (sz : Size)
    (p : MrPlace) (v₀ : MrValue) (Back : MrValue → IProp GF) : IProp GF :=
  mutRefHandle (fun pl w => iprop(live_place_pts T env pl (.own 1) w pt_ty ∗ live_place_inbounds T pl sz))
    p v₀ Back

/-- Pack `live_place_pts`, `live_place_inbounds`, and a restoration wand into `liveMutRefD`. -/
theorem liveMutRefD_pack {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (pt_ty : Ty) (sz : Size) (p : MrPlace) (v₀ : MrValue) (Back : MrValue → IProp GF) :
    live_place_pts T env p (.own 1) v₀ pt_ty ∗ live_place_inbounds T p sz ∗
      (∀ v', live_place_pts T env p (.own 1) v' pt_ty ∗ live_place_inbounds T p sz ={⊤}=∗ Back v') ⊢
      liveMutRefD T env pt_ty sz p v₀ Back := by
  iintro ⟨Hp, #Hinb, Hback⟩; unfold liveMutRefD mutRefHandle; dsimp only; iframe Hp Hinb Hback

/-- Collapse a nested reborrowed `liveMutRefD` handle back to the outer `Back` continuation. -/
theorem liveMutRefD_collapse {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (pt_ty : Ty) (sz : Size) (p : MrPlace) (v₀ : MrValue) (Back : MrValue → IProp GF) :
    liveMutRefD T env pt_ty sz p v₀ (fun w => liveMutRefD T env pt_ty sz p w Back) ⊢ liveMutRefD T env pt_ty sz p v₀ Back := by
  unfold liveMutRefD; iintro Hh; iapply mutRefHandle_map_back $$ [] Hh
  unfold RegionAbs; iintro %w Hw; iapply (mutRefHandle_end _ p w Back) $$ Hw

theorem live_checkValueDeref_mutRefHandle
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset} (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v : MrValue)
    (pointee_ty : Ty) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align) (Back : MrValue → IProp GF)
    (hsafe : ptr_ty.safePointee = some pointee) (hsize : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : pointee_ty.layout? T = some (.Sized size al)) :
    liveMutRefD T env pointee_ty size p v Back ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr ptr_ty))) @>
        langH T SpawnOblig TermPost;
        Ms{{ _u, liveMutRefD T env pointee_ty size p v Back }} := by
  unfold liveMutRefD mutRefHandle; iintro ⟨⟨Hpts, #Hinb⟩, Hback⟩
  ihave Hchk := live_checkValueDeref_ptr_sized SpawnOblig TermPost tid env p (.own 1) v pointee_ty
    ptr_ty pointee size al hsafe hsize hlay $$ [Hpts]
  · iframe Hpts Hinb
  iapply (IrisITree.wpi_wand (Φ := fun _ => iprop(live_place_pts T env p (.own 1) v pointee_ty ∗ live_place_inbounds T p size))) $$ Hchk
  iintro %_ Hout
  iframe Hout Hback

theorem live_checkPtrDeref_ptr_sized
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset} (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align)
    (hsafe : ptr_ty.safePointee = some pointee) (hsize : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : ty.layout? T = some (.Sized size al)) :
    iprop(live_place_pts T env p dq v ty ∗ live_place_inbounds T p size) ⊢
      WPi embedLangStep tid (ExceptT.run (env.checkPtrDerefLang p.ptr ptr_ty)) @>
        langH T SpawnOblig TermPost;
        Ms{{ _u, iprop(live_place_pts T env p dq v ty ∗ live_place_inbounds T p size) }} := by
  iintro ⟨Hpts, #Hinb⟩
  ihave Hchk := iwp_checkPtrDerefLang_live SpawnOblig TermPost tid env p dq v ty ptr_ty pointee size al hsafe hsize hlay $$ [Hpts]
  · iframe Hpts Hinb
  iapply (IrisITree.wpi_wand (Φ := fun _ => live_place_pts T env p dq v ty)) $$ Hchk
  iintro %_ Hpts'
  iframe Hpts' Hinb

end PointeeAndPtrHelpers

section BorrowCombinators

private theorem wpi_evalPlace_local_pure
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {Ms : CoPset} (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hfty : fr.func.locals.get loc = some ty)
    (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env (.Local loc))) @>
          langH T (threadWP env TermPost) NoErrPost; Ms{{ res,
            iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty),
              { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} := by
  have hpl := iwp_evalPlace_local (T := T) (GF := GF) (threadWP env TermPost) NoErrPost tid
    (Ms := Ms) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc
  iapply hpl
  istop
  exact BI.entails_refl

/-- General `Statement.Validate (.Local loc) fnEntry` combinator supporting safe pointers (`&T`, `&mut T`, `Box<T>`)
    via an arbitrary deref-invariant resource `D`. -/
theorem live_wp_validate_local_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (fnEntry : Bool) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.Validate (.Local loc) fnEntry) hblk hne hstmt
    iprop(live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ?_
  apply iwp_evalStatement_validate_live
  iintro ⟨Hpts, HD, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up loc ty ptr hfty hloc
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only; iexists v, D
  isplitr; · apply BI.pure_intro; exact ⟨hwf, hwide, ⟨callers, fr, rfl⟩, hd⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hpts', HD'⟩; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hpts' HD'

/-- `Statement.Validate (.Local loc) fnEntry` specialized to a safe reference/box local
    backed by `live_place_pts T env p dq w pointee_ty ∗ live_place_inbounds T p size`. -/
theorem live_wp_validate_local_ref_sized
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (fnEntry : Bool) (ptr_ty : PtrType) (pointee : PointeeInfo) (pointee_ty : Ty) (size : Size) (al : Align)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p : MrPlace) (dq : DFrac) (w : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some (.Ptr ptr_ty)) (hloc : fr.locals.get loc = some r_ptr)
    (hwf : (Ty.Ptr ptr_ty).Wf T env.prog) (hsafe : ptr_ty.safePointee = some pointee)
    (hsize : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : pointee_ty.layout? T = some (.Sized size al)) :
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p dq w pointee_ty ∗ live_place_inbounds T p size ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p dq w pointee_ty -∗ live_place_inbounds T p size -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hr, Hp, #Hinb, Hk⟩
  iapply live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up blk loc fnEntry (.Ptr ptr_ty) r_ptr (.Ptr p.ptr)
    iprop(live_place_pts T env p dq w pointee_ty ∗ live_place_inbounds T p size)
    hblk hne hstmt hfty hloc hwf
    (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p dq w
      pointee_ty ptr_ty pointee size al hsafe hsize hlay)
  inext
  iframe Hr Hp Hinb
  iintro Hr' ⟨Hp', #Hinb'⟩
  iapply Hk $$ Hr' Hp' Hinb'

/-- `Statement.Validate (.Local loc) fnEntry` specialized to a mutable reference local
    backed by `liveMutRefD T env pointee_ty size p w Back`. -/
theorem live_wp_validate_local_mutRefHandle
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (fnEntry : Bool) (pointee : PointeeInfo) (pointee_ty : Ty) (size : Size) (al : Align)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p : MrPlace) (w : MrValue) (Back : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some (mutRefTy pointee)) (hloc : fr.locals.get loc = some r_ptr)
    (hwf : (mutRefTy pointee).Wf T env.prog)
    (hsize : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : pointee_ty.layout? T = some (.Sized size al)) :
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (mutRefTy pointee) ∗
      liveMutRefD T env pointee_ty size p w Back ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (mutRefTy pointee) -∗
        liveMutRefD T env pointee_ty size p w Back -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hr, Hh, Hk⟩
  iapply live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up blk loc fnEntry (mutRefTy pointee) r_ptr (.Ptr p.ptr)
    (liveMutRefD T env pointee_ty size p w Back)
    hblk hne hstmt hfty hloc hwf
    (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p w
      pointee_ty (.Ref .Mutable pointee) pointee size al Back rfl hsize hlay)
  inext
  iframe Hr Hh
  iintro Hr' Hh'
  iapply Hk $$ Hr' Hh'

/-- General `Statement.Assign dst src` over an uninitialized destination `PlaceExpr`. -/
theorem live_wp_assign_place_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : PlaceExpr) (src : ValueExpr) (P : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign dst src))
    (hwp : P ⊢
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env dst)) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ x,
          WPi embedLangStep tid (ExceptT.run (x.2.evalValueLang env src)) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤{{ y,
              iprop(⌜x.1.2 = y.1.2 ∧ Target.WidePtrWf T ∧ x.1.2.Wf T env.prog⌝ ∗
              live_place_pts_uninit T env x.1.1 (.own 1) x.1.2 ∗
              val_valid T env y.1.1 x.1.2 ∗
              (live_place_pts T env x.1.1 (.own 1) y.1.1 x.1.2 -∗
                ∃ init1 fr1, ⌜y.2.stack = init1 ++ [fr1] ∧ y.2.state = .Enabled⌝ ∗
                  cfg_region_wp env TermPost tid exits
                    { stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }],
                      state := y.2.state, unwind_payloads := y.2.unwind_payloads })) }} }}) :
    ▷ P ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.Assign dst src) hblk hne hstmt P ?_
  apply iwp_evalStatement_assign_uninit_live
  iintro HP
  ihave H1 := hwp $$ HP
  iapply IrisITree.wpi_wand $$ H1; iintro %⟨⟨p, ty_dst⟩, th1⟩ H2
  iapply IrisITree.wpi_wand $$ H2; iintro %⟨⟨v, ty_src⟩, th2⟩ ⟨%hc, Hu, Hv, Hk⟩
  isplitr; · apply BI.pure_intro; exact hc
  isplitl [Hu]; · iexact Hu
  isplitl [Hv]; · iexact Hv
  iintro Hpts
  iapply Hk $$ Hpts

/-- General `Statement.Assign dst src` over an already-initialized destination `PlaceExpr`. -/
theorem live_wp_assign_place
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : PlaceExpr) (src : ValueExpr) (P : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign dst src))
    (hwp : P ⊢
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env dst)) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ x,
          WPi embedLangStep tid (ExceptT.run (x.2.evalValueLang env src)) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤{{ y,
              iprop(∃ v_old,
                ⌜x.1.2 = y.1.2 ∧ Target.WidePtrWf T ∧ x.1.2.Wf T env.prog⌝ ∗
                live_place_pts T env x.1.1 (.own 1) v_old x.1.2 ∗
                val_valid T env y.1.1 x.1.2 ∗
                (live_place_pts T env x.1.1 (.own 1) y.1.1 x.1.2 -∗
                  ∃ init1 fr1, ⌜y.2.stack = init1 ++ [fr1] ∧ y.2.state = .Enabled⌝ ∗
                    cfg_region_wp env TermPost tid exits
                      { stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }],
                        state := y.2.state, unwind_payloads := y.2.unwind_payloads })) }} }}) :
    ▷ P ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.Assign dst src) hblk hne hstmt P ?_
  apply iwp_evalStatement_assign_live
  iintro HP
  ihave H1 := hwp $$ HP
  iapply IrisITree.wpi_wand $$ H1; iintro %⟨⟨p, ty_dst⟩, th1⟩ H2
  iapply IrisITree.wpi_wand $$ H2; iintro %⟨⟨v, ty_src⟩, th2⟩ ⟨%v_old, %hc, Hpts, Hv, Hk⟩
  iexists v_old
  isplitr; · apply BI.pure_intro; exact hc
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hv]; · iexact Hv
  iintro Hpts'
  iapply Hk $$ Hpts'

/-- Move/copy a pointer/reference local into an uninitialized local: `dst = Load (.Local src)`
    without `hasNoSafePtrs`, backed by deref-invariant resource `D`. -/
theorem live_wp_assign_load_local_ptr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (ty : Ty)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (D : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Local src))))
    (hfdst : fr.func.locals.get dst = some ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some ty) (hsrc : fr.locals.get src = some src_ptr) (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v ty ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Local src)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst ty dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq v ty $$ Hsrc with ⟨Hsrc, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src ty src_ptr dq v D
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf hd $$ [Hsrc HD]
  · iframe Hsrc HD
  iapply (IrisITree.wpi_wand (Φ := fun res =>
    iprop(⌜res = ((v, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v ty ∗ D))) $$ Hld
  iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc' HD'

/-- Create a reference/borrow local (`&T` / `&mut T`) from an initialized stack local:
    `dst = AddrOf (.Local src) ptr_ty` (works for both mutable and shared borrows). -/
theorem live_wp_assign_addrOf_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (src_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Local src) ptr_ty)))
    (hfdst : fr.func.locals.get dst = some (.Ptr ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some src_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf : (Ty.Ptr ptr_ty).Wf T env.prog) (hsafe : ptr_ty.safePointee = some pointee)
    (hsize : env.computeSize pointee.layout (src_ptr.widen none).metadata = .ret sz) (hlay : src_ty.layout? T = some (.Sized sz al))
    (hpv : ⊢@{IProp GF} ptr_valid T env (src_ptr.widen none) ptr_ty) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v src_ty ∗
      live_place_inbounds T { ptr := src_ptr.widen none, aligned := true } sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (src_ptr.widen none)) (.Ptr ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v src_ty -∗
        live_place_inbounds T { ptr := src_ptr.widen none, aligned := true } sz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Local src) ptr_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr ptr_ty) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Ptr ptr_ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  ihave Hsrc_pl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up src src_ty src_ptr hfsrc hsrc
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hrest, #Hsrc_pl⟩
  icases Hrest with ⟨⟨⟨⟨Hdst, Hsrc⟩, #Hinb⟩, Hk⟩, _⟩
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := src_ptr.widen none, aligned := true }, src_ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hsrc_pl
  iintro %res2 %hres2; subst hres2; dsimp only
  iexists callers, fr, iprop(live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v src_ty ∗
    live_place_inbounds T { ptr := src_ptr.widen none, aligned := true } sz)
  isplitr; · apply BI.pure_intro; exact ⟨rfl, live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env
      { ptr := src_ptr.widen none, aligned := true } dq v src_ty ptr_ty pointee sz al hsafe hsize hlay⟩
  isplitr; · iapply hpv
  isplitl [Hsrc]
  · iframe Hsrc Hinb
  iintro ⟨Hpv, ⟨Hsrc', #Hinb'⟩⟩
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf⟩
  isplitl [Hdst]; · iexact Hdst
  isplitl [Hpv]; · iapply live_val_valid_ptr $$ Hpv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc' Hinb'

/-- Mutable borrow of a stack local (`&mut src`), immediately packaging the target local into
    a `liveMutRefD` (`mutRefHandle`) whose backward wand restores `live_place_pts` + `live_place_inbounds`. -/
theorem live_wp_assign_addrOf_mut_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (pointee : PointeeInfo)
    (src_ty : Ty) (sz : Size) (al : Align) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Local src) (.Ref .Mutable pointee))))
    (hfdst : fr.func.locals.get dst = some (mutRefTy pointee)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some src_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf : (mutRefTy pointee).Wf T env.prog) (hsize : env.computeSize pointee.layout (src_ptr.widen none).metadata = .ret sz)
    (hlay : src_ty.layout? T = some (.Sized sz al))
    (hpv : ⊢@{IProp GF} ptr_valid T env (src_ptr.widen none) (.Ref .Mutable pointee)) :
    let sp : MrPlace := { ptr := src_ptr.widen none, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (mutRefTy pointee) ∗
      live_place_pts T env sp (.own 1) v src_ty ∗
      live_place_inbounds T sp sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
          (.Ptr sp.ptr) (mutRefTy pointee) -∗
        liveMutRefD T env src_ty sz sp v
          (fun w => iprop(live_place_pts T env sp (.own 1) w src_ty ∗ live_place_inbounds T sp sz)) -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro sp; iintro ⟨Hdst, Hsrc, #Hinb, Hk⟩
  iapply live_wp_assign_addrOf_local_uninit hwide env TermPost tid exits callers fr up blk dst src
    (.Ref .Mutable pointee) pointee src_ty sz al dst_ptr src_ptr (.own 1) v
    hblk hne hstmt hfdst hdst hfsrc hsrc hwf rfl hsize hlay hpv
  inext
  unfold mutRefTy refTy
  iframe Hdst Hsrc Hinb
  iintro Hdst' Hsrc' #Hinb'
  ihave Hh := mutRefHandle_of_pts (fun pl w => iprop(live_place_pts T env pl (.own 1) w src_ty ∗ live_place_inbounds T pl sz))
    sp v $$ [Hsrc']
  · iframe Hsrc' Hinb'
  iunfold liveMutRefD at Hk
  iapply Hk $$ Hdst' Hh

/-- Shared borrow of a stack local (`&src`), splitting `.own 1` into two `.own (1/2)` shares
    for concurrent reading while storing `&src` in `dst`. -/
theorem live_wp_assign_addrOf_shr_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (pointee : PointeeInfo)
    (src_ty : Ty) (sz : Size) (al : Align) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Local src) (.Ref .Immutable pointee))))
    (hfdst : fr.func.locals.get dst = some (shrRefTy pointee)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some src_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf : (shrRefTy pointee).Wf T env.prog) (hsize : env.computeSize pointee.layout (src_ptr.widen none).metadata = .ret sz)
    (hlay : src_ty.layout? T = some (.Sized sz al))
    (hpv : ⊢@{IProp GF} ptr_valid T env (src_ptr.widen none) (.Ref .Immutable pointee)) :
    let sp : MrPlace := { ptr := src_ptr.widen none, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (shrRefTy pointee) ∗
      live_place_pts T env sp (.own 1) v src_ty ∗
      live_place_inbounds T sp sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
          (.Ptr sp.ptr) (shrRefTy pointee) -∗
        live_place_pts T env sp (.own (Qp.half 1)) v src_ty -∗
        live_place_pts T env sp (.own (Qp.half 1)) v src_ty -∗
        live_place_inbounds T sp sz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro sp; iintro Hpre
  iapply live_wp_assign_addrOf_local_uninit hwide env TermPost tid exits callers fr up blk dst src
    (.Ref .Immutable pointee) pointee src_ty sz al dst_ptr src_ptr (.own (Qp.half 1)) v
    hblk hne hstmt hfdst hdst hfsrc hsrc hwf rfl hsize hlay hpv
  inext
  icases Hpre with ⟨Hdst, Hsrc, #Hinb, Hk⟩
  have hf := (live_place_pts_split_iff (GF := GF) env sp (Qp.half 1) (Qp.half 1) v src_ty).mp
  rw [Qp.half_add_half] at hf
  icases hf $$ Hsrc with ⟨Hs1, Hs2⟩
  unfold shrRefTy refTy
  iframe Hdst Hs1 Hinb
  iintro Hdst' Hs1' #Hinb'
  iapply Hk $$ Hdst' Hs1' Hs2 Hinb'

/-- Read through a reference/pointer local into an uninitialized destination local (`dst = *r`),
    when `pt_ty` has no safe pointers (`u64`, `bool`, `u8`, etc.). -/
theorem live_wp_assign_load_deref_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_p : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty))))
    (hfdst : fr.func.locals.get dst = some pt_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pt_ty ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p dq_p v pt_ty ∗
      live_place_inbounds T p sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v pt_ty -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p dq_p v pt_ty -∗
        live_place_inbounds T p sz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hp, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst pt_ty dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, pt_ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (.Ptr ptr_ty) r_ptr dq_r
    (.Ptr p_ptr) iprop(live_place_pts T env p dq_p v pt_ty ∗ live_place_inbounds T p sz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r
    (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p dq_p v pt_ty ptr_ty
      pointee sz al hsafe hsz_pt hlay) $$ [Hr Hp]
  · iframe Hr Hp Hinb
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hrest, Hld_r⟩
  icases Hrest with ⟨⟨⟨Hdst, #Hinb0⟩, Hk⟩, _⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only
  have hty_lay : pt_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  iexists p_ptr, ptr_ty, pointee, al, sz, (.Sized sz al), al, dq_p, v, pt_ty, al
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, hsafe, hal_pt, haligned, hsz_pt, hty_lay, ?_, hlay⟩
    rw [hmeta]; simp [GlobalEnv.computeAlign]; rfl
  simp only [haligned]
  isplitl [Hp']; · iexact Hp'
  isplitr; · iexact Hinb'
  iintro Hp''
  icases live_place_pts_extract_val_valid env p dq_p v pt_ty $$ Hp'' with ⟨Hp'', #Hv⟩
  iexists dq_p, v
  isplitr; · apply BI.pure_intro; exact ⟨hwf_pt, hno⟩
  isplitl [Hp'']; · iexact Hp''
  iintro Hp'''
  isplitr; · apply BI.pure_intro; exact ⟨trivial, hwide, hwf_pt⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, trivial⟩
  iapply Hk $$ Hdst' Hr' Hp''' Hinb'

/-- Write through a mutable reference/pointer local: `*r = src` (`Assign (.Deref (.Load (.Local r)) pt_ty) src`). -/
theorem live_wp_assign_deref_local_store
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r : LocalName) (src : ValueExpr) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v_old : MrValue)
    (Psrc : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) pt_ty) src))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hsafe : ptr_ty.safePointee = some pointee)
    (hmeta : p_ptr.metadata = none) (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true)
    (hsrc : Psrc ⊢
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env src)) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤{{ y,
            iprop(⌜pt_ty = y.1.2⌝ ∗ val_valid T env y.1.1 pt_ty ∗
              (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
               live_place_pts T env { ptr := p_ptr, aligned := true } (.own 1) y.1.1 pt_ty -∗
               live_place_inbounds T { ptr := p_ptr, aligned := true } sz -∗
                ∃ init1 fr1, ⌜y.2.stack = init1 ++ [fr1] ∧ y.2.state = .Enabled⌝ ∗
                  cfg_region_wp env TermPost tid exits
                    { stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }],
                      state := y.2.state, unwind_payloads := y.2.unwind_payloads })) }}) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p (.own 1) v_old pt_ty ∗
      live_place_inbounds T p sz ∗ Psrc) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine live_wp_assign_place env TermPost tid exits callers fr up blk (.Deref (.Load (.Local r)) pt_ty) src _ hblk hne hstmt ?_
  iintro ⟨Hr, Hp, #Hinb, HPsrc⟩
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (.Ptr ptr_ty) r_ptr dq_r
    (.Ptr p_ptr) iprop(live_place_pts T env p (.own 1) v_old pt_ty ∗ live_place_inbounds T p sz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r
    (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v_old pt_ty ptr_ty
      pointee sz al hsafe hsz_pt hlay) $$ [Hr Hp]
  · iframe Hr Hp Hinb
  apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨#Hinb0, HPsrc⟩, Hld_r⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only
  have hty_lay : pt_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  iexists p_ptr, ptr_ty, pointee, al, sz, (.Sized sz al), al, (.own 1), v_old, pt_ty, al
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, hsafe, hal_pt, haligned, hsz_pt, hty_lay, ?_, hlay⟩
    rw [hmeta]; simp [GlobalEnv.computeAlign]; rfl
  simp only [haligned]
  isplitl [Hp']; · iexact Hp'
  isplitr; · iexact Hinb'
  iintro Hp''
  ihave Hvs := hsrc $$ HPsrc
  iapply IrisITree.wpi_wand $$ Hvs; iintro %⟨⟨v_new, ty_src⟩, th2⟩ ⟨%hty_eq, #Hv_new, Hk⟩
  iexists v_old
  isplitr; · apply BI.pure_intro; exact ⟨hty_eq, hwide, hwf_pt⟩
  isplitl [Hp'']; · iexact Hp''
  isplitr; · iexact Hv_new
  iintro Hp'''
  iapply Hk $$ Hr' Hp''' Hinb'

/-- Store a `noSafePtrs` local through a mutable reference: `*r = Load (.Local src)`. -/
theorem live_wp_assign_deref_local_store_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r src : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_s : DFrac) (v_old v_new : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src))))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hfsrc : fr.func.locals.get src = some pt_ty) (hsrc_loc : fr.locals.get src = some src_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p (.own 1) v_old pt_ty ∗
      live_place_inbounds T p sz ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p (.own 1) v_new pt_ty -∗
        live_place_inbounds T p sz -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; iintro ⟨Hr, Hp, #Hinb, Hsrc, Hk⟩
  iapply live_wp_assign_deref_local_store hwide env TermPost tid exits callers fr up blk
    r (.Load (.Local src)) ptr_ty pointee pt_ty sz al r_ptr p_ptr dq_r v_old
    iprop(live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p (.own 1) v_new pt_ty -∗
        live_place_inbounds T p sz -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
    hblk hne hstmt hfr hr hwf_r hwf_pt hsafe hmeta hal_pt hsz_pt hlay haligned ?_
  · iintro ⟨Hsrc', Hk'⟩
    icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty
      $$ Hsrc' with ⟨Hsrc', #Hv_new⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src pt_ty src_ptr dq_s v_new
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc_loc hwf_pt hno $$ Hsrc'
    iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hsrc''⟩; subst hres
    isplitr; · apply BI.pure_intro; rfl
    isplitr; · iexact Hv_new
    iintro Hr' Hp' #Hinb'
    iexists callers, fr
    isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
    iapply Hk' $$ Hr' Hp' Hinb' Hsrc''
  · inext
    iframe Hr Hp Hinb Hsrc Hk

/-- Store an integer constant through a mutable reference: `*r = c`. -/
theorem live_wp_assign_deref_local_store_const_int
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r : LocalName) (c : Int) (it : IntType) (ptr_ty : PtrType) (pointee : PointeeInfo) (sz : Size) (al : Align)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v_old : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) (.Int it)) (.Constant (.Int c) (.Int it))))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_it : (Ty.Int it).Wf T env.prog) (hrep : it.canRepresent c = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : (Ty.Int it).layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p (.own 1) v_old (.Int it) ∗
      live_place_inbounds T p sz ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p (.own 1) (.Int c) (.Int it) -∗
        live_place_inbounds T p sz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; iintro ⟨Hr, Hp, #Hinb, Hk⟩
  iapply live_wp_assign_deref_local_store hwide env TermPost tid exits callers fr up blk
    r (.Constant (.Int c) (.Int it)) ptr_ty pointee (.Int it) sz al r_ptr p_ptr dq_r v_old
    iprop(live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
      live_place_pts T env p (.own 1) (.Int c) (.Int it) -∗
      live_place_inbounds T p sz -∗
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })
    hblk hne hstmt hfr hr hwf_r hwf_it hsafe hmeta hal_pt hsz_pt hlay haligned ?_
  · iintro Hk'
    have hci : ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang
          env (.Constant (.Int c) (.Int it)))) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
            iprop(⌜res = ((.Int c, .Int it),
              { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} := by
      iapply (iwp_evalValue_constant_int (T := T) (GF := GF) (threadWP env TermPost) NoErrPost tid
        (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env c (.Int it))
      istop; exact BI.entails_refl
    ihave Hci := hci
    iapply IrisITree.wpi_wand $$ Hci; iintro %res %hres; subst hres
    isplitr; · apply BI.pure_intro; rfl
    isplitr
    · unfold val_valid
      apply BI.pure_intro
      exact hrep
    · iintro Hr' Hp' #Hinb'
      iexists callers, fr
      isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
      iapply Hk' $$ Hr' Hp' Hinb'
  · inext
    iframe Hr Hp Hinb Hk

/-- Load through a mutable reference whose target is managed by `liveMutRefD`. -/
theorem live_wp_assign_deref_handle_load_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (Back : MrValue → IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty))))
    (hfdst : fr.func.locals.get dst = some pt_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pt_ty ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      liveMutRefD T env pt_ty sz p v Back ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v pt_ty -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        liveMutRefD T env pt_ty sz p v Back -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; iintro Hpre
  iapply live_wp_assign_load_deref_local_uninit hwide env TermPost tid exits callers fr up blk
    dst r ptr_ty pointee pt_ty sz al dst_ptr r_ptr p_ptr dq_r (.own 1) v
    hblk hne hstmt hfdst hdst hfr hr hwf_r hwf_pt hno hsafe hmeta hal_pt hsz_pt hlay haligned
  inext
  icases Hpre with ⟨Hdst, Hr, Hh, Hk⟩
  iunfold liveMutRefD at Hh; iunfold mutRefHandle at Hh
  icases Hh with ⟨⟨Hp, #Hinb⟩, Hback⟩
  iframe Hdst Hr Hp Hinb
  iintro Hdst' Hr' Hp' #Hinb'
  iapply Hk $$ Hdst' Hr'
  iunfold liveMutRefD; iunfold mutRefHandle; dsimp only [p]
  iframe Hp' Hinb' Hback

/-- Store a `noSafePtrs` local through a mutable reference managed by `liveMutRefD`,
    automatically updating the `liveMutRefD` current value to `v_new`. -/
theorem live_wp_assign_deref_handle_store_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r src : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_s : DFrac) (v_old v_new : MrValue)
    (Back : MrValue → IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src))))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hfsrc : fr.func.locals.get src = some pt_ty) (hsrc_loc : fr.locals.get src = some src_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      liveMutRefD T env pt_ty sz p v_old Back ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        liveMutRefD T env pt_ty sz p v_new Back -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; iintro Hpre
  iapply live_wp_assign_deref_local_store_local hwide env TermPost tid exits callers fr up blk
    r src ptr_ty pointee pt_ty sz al r_ptr src_ptr p_ptr dq_r dq_s v_old v_new
    hblk hne hstmt hfr hr hfsrc hsrc_loc hwf_r hwf_pt hno hsafe hmeta hal_pt hsz_pt hlay haligned
  inext
  icases Hpre with ⟨Hr, Hh, Hsrc, Hk⟩
  iunfold liveMutRefD at Hh; iunfold mutRefHandle at Hh
  icases Hh with ⟨⟨Hp, #Hinb⟩, Hback⟩
  iframe Hr Hp Hinb Hsrc
  iintro Hr' Hp' #Hinb' Hsrc'
  have hpack : iprop(live_place_pts T env p (.own 1) v_new pt_ty ∗ live_place_inbounds T p sz ∗
      (∀ v', iprop(live_place_pts T env p (.own 1) v' pt_ty ∗ live_place_inbounds T p sz) -∗ |={⊤}=> Back v')) ⊢
      liveMutRefD T env pt_ty sz p v_new Back := by
    iintro ⟨Hp0, #Hinb0, Hbk0⟩
    iunfold liveMutRefD; iunfold mutRefHandle
    dsimp only
    iframe Hp0 Hinb0 Hbk0
  ihave Hh' := hpack $$ [Hp' Hback]
  · dsimp only [p]
    iframe Hp' Hinb' Hback
  iapply Hk $$ Hr' Hh' Hsrc'

/-- Reborrow through an existing reference/pointer local (`dst = &mut *r` or `dst = &*r`):
    `Statement.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) out_ptr_ty)`. -/
theorem live_wp_assign_addrOf_deref_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (in_ptr_ty out_ptr_ty : PtrType) (in_pointee out_pointee : PointeeInfo)
    (pt_ty : Ty) (sz : Size) (al : Align) (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit))
    (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_p : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) out_ptr_ty)))
    (hfdst : fr.func.locals.get dst = some (.Ptr out_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr in_ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (Ty.Ptr out_ptr_ty).Wf T env.prog) (hwf_in : (Ty.Ptr in_ptr_ty).Wf T env.prog)
    (hsafe_in : in_ptr_ty.safePointee = some in_pointee) (hsafe_out : out_ptr_ty.safePointee = some out_pointee)
    (hmeta : p_ptr.metadata = none) (hal_in : env.computeAlign in_pointee.layout p_ptr.metadata = .ret al)
    (hal_out : env.computeAlign out_pointee.layout p_ptr.metadata = .ret al)
    (hsz_in : env.computeSize in_pointee.layout p_ptr.metadata = .ret sz)
    (hsz_out : env.computeSize out_pointee.layout p_ptr.metadata = .ret sz)
    (hlay : pt_ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr out_ptr_ty) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) ∗
      live_place_pts T env p dq_p v pt_ty ∗
      live_place_inbounds T p sz ∗
      ptr_valid T env p_ptr out_ptr_ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr out_ptr_ty) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr in_ptr_ty) -∗
        live_place_pts T env p dq_p v pt_ty -∗
        live_place_inbounds T p sz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) out_ptr_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hp, #Hinb, #Hpv_in, Hk⟩
  icases (show ptr_valid T env p_ptr out_ptr_ty ⊢@{IProp GF}
      ∃ sz_pv al_pv, ⌜env.computeSize out_pointee.layout p_ptr.metadata = .ret sz_pv ∧
        env.computeAlign out_pointee.layout p_ptr.metadata = .ret al_pv ∧
        al_pv.isAligned p_ptr.thin_pointer.addr = true⌝ from by
    unfold ptr_valid; rw [hsafe_out]
    iintro ⟨_, _, %sz_pv, %al_pv, %hp⟩
    iexists sz_pv, al_pv
    apply BI.pure_intro; exact ⟨hp.1, hp.2.1, hp.2.2.2.2.1⟩) $$ Hpv_in with ⟨%sz_pv, %al_pv, %⟨_, hal_pv, halign_pv⟩⟩
  have hal_eq : al_pv = al := ITree.ret.inj (hal_pv.symm.trans hal_out)
  have haligned : al.isAligned p_ptr.thin_pointer.addr = true := hal_eq ▸ halign_pv
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr out_ptr_ty) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true },
    .Ptr out_ptr_ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (.Ptr in_ptr_ty) r_ptr dq_r
    (.Ptr p_ptr) iprop(live_place_pts T env p dq_p v pt_ty ∗ live_place_inbounds T p sz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in
    (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p dq_p v pt_ty in_ptr_ty
      in_pointee sz al hsafe_in hsz_in hlay) $$ [Hr Hp]
  · iframe Hr Hp Hinb
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hrest, Hld_r⟩
  icases Hrest with ⟨⟨⟨⟨Hdst, #Hinb0⟩, #Hpv0⟩, Hk⟩, _⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only
  have hty_lay : pt_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  iexists p_ptr, in_ptr_ty, in_pointee, al, sz, (.Sized sz al), al, dq_p, v, pt_ty, al
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, rfl, hsafe_in, hal_in, haligned, hsz_in, hty_lay, ?_, hlay⟩
    rw [hmeta]; simp [GlobalEnv.computeAlign]; rfl
  simp only [haligned]
  isplitl [Hp']; · iexact Hp'
  isplitr; · iexact Hinb'
  iintro Hp''; iexists callers, fr, iprop(live_place_pts T env p dq_p v pt_ty ∗ live_place_inbounds T p sz)
  isplitr; · apply BI.pure_intro; exact ⟨rfl, live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env
      p dq_p v pt_ty out_ptr_ty out_pointee sz al hsafe_out hsz_out hlay⟩
  isplitr; · iexact Hpv0
  isplitl [Hp'']
  · iframe Hp'' Hinb'
  iintro ⟨Hpv, ⟨Hp''', #Hinb''⟩⟩
  isplitr; · apply BI.pure_intro; exact ⟨trivial, hwide, hwf_out⟩
  isplitl [Hdst]; · iexact Hdst
  isplitl [Hpv]; · iapply live_val_valid_ptr $$ Hpv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, trivial⟩
  iapply Hk $$ Hdst' Hr' Hp''' Hinb''

/-- Reborrow `&mut *r` on a `liveMutRefD` handle using `mutRefHandle_reborrow`, yielding
    a fresh nested `liveMutRefD` handle whose backward continuation restores the outer `liveMutRefD`. -/
theorem live_wp_assign_addrOf_deref_handle_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName) (pointee : PointeeInfo)
    (pt_ty : Ty) (sz : Size) (al : Align) (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit))
    (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (Back : MrValue → IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Mutable pointee))))
    (hfdst : fr.func.locals.get dst = some (mutRefTy pointee)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (mutRefTy pointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf : (mutRefTy pointee).Wf T env.prog) (hmeta : p_ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (mutRefTy pointee) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy pointee) ∗
      liveMutRefD T env pt_ty sz p v Back ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (mutRefTy pointee) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy pointee) -∗
        liveMutRefD T env pt_ty sz p v (fun w => liveMutRefD T env pt_ty sz p w Back) -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; iintro Hpre
  iapply live_wp_assign_addrOf_deref_local_uninit hwide env TermPost tid exits callers fr up blk
    dst r (.Ref .Mutable pointee) (.Ref .Mutable pointee) pointee pointee pt_ty sz al
    dst_ptr r_ptr p_ptr dq_r (.own 1) v hblk hne hstmt hfdst hdst hfr hr hwf hwf rfl rfl
    hmeta hal_pt hal_pt hsz_pt hsz_pt hlay
  inext
  icases Hpre with ⟨Hdst, Hr, Hh, Hk⟩
  icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r
    (.Ptr p_ptr) (mutRefTy pointee) $$ Hr with ⟨Hr, #Hv⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) (.Ref .Mutable pointee) $$ Hv with ⟨%p_ptr', %heq_p, #Hpv⟩
  cases heq_p
  iunfold liveMutRefD at Hh
  ihave Hreb := mutRefHandle_reborrow (fun pl w => iprop(live_place_pts T env pl (.own 1) w pt_ty ∗ live_place_inbounds T pl sz))
    p v Back $$ Hh
  iunfold mutRefHandle at Hreb
  icases Hreb with ⟨⟨Hp, #Hinb⟩, Hback⟩
  iframe Hdst Hr Hp Hinb Hpv
  iintro Hdst' Hr' Hp' #Hinb'
  iapply Hk $$ Hdst' Hr'
  iunfold liveMutRefD; iunfold mutRefHandle; dsimp only [p]
  isplitl [Hp']
  · iframe Hp' Hinb'
  · iintro %w Hpw
    imod Hback $$ %w Hpw with ⟨Hpw', Hbk'⟩
    imodintro
    iframe Hpw' Hbk'

/-- Function `Terminator.Return` returning a pointer/reference (`&T`, `&mut T`, `Box<T>`) backed by
    an arbitrary deref-invariant resource `D` (`cfg_region_wp_return_backToCaller_live`). -/
theorem live_wp_return_fn_ptr_live
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF) (Post : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty) (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest))
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang ret_val callee_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    D ∗
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
    live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
      threadWP env TermPost tid caller_th') ∗
    listSep (live_local_slot_res T env fr.func) rest ∗
    (D -∗ Post ret_val) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  rw [List.append_assoc, List.singleton_append]
  have hmem : (fr.func.ret, ret_local_ptr) ∈ fr.locals.entries := hperm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem hmem
  have hperm_rest : List.Perm rest (pref ++ suff) := by
    have h1 : List.Perm ((fr.func.ret, ret_local_ptr) :: rest) (pref ++ (fr.func.ret, ret_local_ptr) :: suff) :=
      hperm.symm.trans (by rw [hentries])
    exact (h1.trans List.perm_middle).cons_inv
  iintro ⟨HD, Htok, Hret_pts, Hcret_u, Hcaller_k, Hrest, Hpost⟩
  iapply cfg_region_wp_return_backToCaller_live hwide env TermPost tid exits caller_fr fr callers up
    blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D
    hblk heq hterm hpop hret hloc hentries hwf hd
  isplitl [HD]; · iexact HD
  isplitl [Htok]
  · iexists ret_id, ret_sz, ret_al
    isplitr; · apply BI.pure_intro; exact ⟨hprov, hlay⟩
    iexact Htok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hrest]; · iapply (listSep_perm (live_local_slot_res T env fr.func) hperm_rest).mp; iexact Hrest
  isplitl [Hcret_u]; · iexact Hcret_u
  iintro HD' Hcret
  iapply cfg_region_wp_of_threadWP
  ihave Hp := Hpost $$ HD'
  iapply Hcaller_k $$ [] Hp Hcret
  apply BI.pure_intro
  exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb

/-- Function `Terminator.Return` returning `&mut T` backed by `liveMutRefD`. -/
theorem live_wp_return_fn_mutRefHandle_live
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (pointee : PointeeInfo) (pt_ty : Ty) (sz ret_sz : Size) (al ret_al : Align) (p : MrPlace) (v : MrValue) (Back : MrValue → IProp GF)
    (ret_id : AllocId) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (Post : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some (mutRefTy pointee)) (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest)) (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hret_lay : (mutRefTy pointee).layout? T = some (.Sized ret_sz ret_al)) (hwf : (mutRefTy pointee).Wf T env.prog)
    (hsz_pt : env.computeSize pointee.layout p.ptr.metadata = .ret sz)
    (hlay_pt : pt_ty.layout? T = some (.Sized sz al)) :
    liveMutRefD T env pt_ty sz p v Back ∗
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
    live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (mutRefTy pointee) ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (mutRefTy pointee) ∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val (mutRefTy pointee) -∗
      threadWP env TermPost tid caller_th') ∗
    listSep (live_local_slot_res T env fr.func) rest ∗
    (liveMutRefD T env pt_ty sz p v Back -∗ Post (.Ptr p.ptr)) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } :=
  live_wp_return_fn_ptr_live hwide env TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_local_ptr (mutRefTy pointee) (.Ptr p.ptr) ret_id ret_sz ret_al rest
    (liveMutRefD T env pt_ty sz p v Back) Post hblk heq hterm hpop hret hloc hperm hprov hret_lay hwf
    (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p v pt_ty
      (.Ref .Mutable pointee) pointee sz al Back rfl hsz_pt hlay_pt)

/-- Evaluate an in-place pointer/reference call argument `ArgumentExpr.InPlace (.Local loc)`
    without `hasNoSafePtrs`, backed by deref-invariant resource `D`. -/
theorem evalArgsWP_inPlace_local_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (loc : LocalName) (rest : SpecList ArgumentExpr)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr) (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        val_valid T env v ty -∗ D -∗
        evalArgsWP (threadWP env TermPost) tid env rest
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
          (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢
      evalArgsWP (threadWP env TermPost) tid env (.InPlace (.Local loc) :: rest)
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  dsimp only [evalArgsWP]
  apply iwp_evalArgumentLang_inPlace_live (threadWP env TermPost) NoErrPost tid
  iintro ⟨Hpts, HD, Hcont⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up loc ty ptr hfty hget
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  iexists v, D
  isplitr; · apply BI.pure_intro; exact ⟨hwf, hd⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hun', #Hv', HD'⟩
  iapply Hcont $$ Hun' Hv' HD'

end BorrowCombinators

/-! ## Section 2: Struct/Tuple, Enum, Slice/`split_at_mut`, `Box<T>`, & `CellAndArc` Combinators -/

section StructAndTupleCombinators

/-- Helper 2-field tuple/struct `Ty` constructor (e.g., `(u64, u64)` with `off1 = ⟨8⟩`, `sz = ⟨16⟩`, `al = ⟨3⟩` for 8-byte alignment). -/
abbrev tuple2Ty (ty0 ty1 : Ty) (off1 : Offset) (sz : Size) (al : Align) : Ty :=
  .Tuple [(Size.ZERO, ty0), (off1, ty1)] ⟨⟨sz.raw⟩, al, none⟩ none

/-- Split a 2-field tuple/struct `live_place_pts` into its two field `live_place_pts` plus tuple metadata & reconstruction wand. -/
theorem live_place_pts_tuple2_split
    {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v0 v1 : MrValue) (ty0 ty1 : Ty) (off1 : Offset) (sz : Size) (al : Align) (hwf : (tuple2Ty ty0 ty1 off1 sz al).Wf T env.prog)
    (haligned : ∀ f ∈ ([(Size.ZERO, ty0), (off1, ty1)] : List (Offset × Ty)),
      ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    live_place_pts T env p dq (.Tuple [v0, v1]) (tuple2Ty ty0 ty1 off1 sz al) ⊢@{IProp GF}
      ∃ id off, place_meta T p (tuple2Ty ty0 ty1 off1 sz al) id off ∗
        live_place_pts T env (placeOffset p Size.ZERO) dq v0 ty0 ∗
        live_place_pts T env (placeOffset p off1) dq v1 ty1 ∗
        (∀ w0 w1,
          live_place_pts T env (placeOffset p Size.ZERO) dq w0 ty0 -∗
          live_place_pts T env (placeOffset p off1) dq w1 ty1 -∗
          live_place_pts T env p dq (.Tuple [w0, w1]) (tuple2Ty ty0 ty1 off1 sz al)) := by
  have hsp := (live_place_pts_tuple_split (GF := GF) env p dq [v0, v1] [(Size.ZERO, ty0), (off1, ty1)] ⟨⟨sz.raw⟩, al, none⟩ hwf haligned).mp
  unfold tuple2Ty; iintro Ht
  icases hsp $$ Ht with ⟨%id, %off, #Hm, %_, Hfields, Hpad⟩
  icases Hfields with ⟨Hf0, Hf1, _⟩
  iexists id, off
  isplitl [Hm]; · iexact Hm
  isplitl [Hf0]; · iexact Hf0
  isplitl [Hf1]; · iexact Hf1
  iintro %w0 %w1 Hw0 Hw1
  have hjn := (live_place_pts_tuple_split (GF := GF) env p dq [w0, w1]
    [(Size.ZERO, ty0), (off1, ty1)] ⟨⟨sz.raw⟩, al, none⟩ hwf haligned).mpr
  iapply hjn
  iexists id, off
  isplitl [Hm]; · iexact Hm
  isplitr; · apply BI.pure_intro; rfl
  isplitl [Hw0 Hw1]
  · isplitl [Hw0]; · iexact Hw0
    isplitl [Hw1]; · iexact Hw1
    istop; exact BI.affine
  · iexact Hpad

private theorem wpi_evalPlace_field_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {Ms : CoPset} (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (s : LocalName) (s_ptr : ThinPointer (BasicProvenance Unit))
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout) (vals : List MrValue)
    (field : Nat) (foff : Offset) (field_ty : Ty) (totalSz fieldSz : Size) (totalAl fieldAl : Align)
    (dq : DFrac) (hfty : fr.func.locals.get s = some (.Tuple sized_fields headLay none))
    (hget : fr.locals.get s = some s_ptr) (hfield : sized_fields[field]? = some (foff, field_ty))
    (hlay_tot : (Ty.Tuple sized_fields headLay none).layout? T = some (.Sized totalSz totalAl))
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl)) (hle : foff.raw ≤ totalSz.raw)
    (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds (s_ptr.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true }
    let ty := Ty.Tuple sized_fields headLay none
    let field_place := placeOffset root foff
    iprop(live_place_pts T env root dq (.Tuple vals) ty ∗ live_place_inbounds T root totalSz) ⊢
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env
          (.Field (.Local s) (Int.ofNat field)))) @>
          langH T (threadWP env TermPost) NoErrPost; Ms{{ res,
            iprop(⌜res = ((field_place, field_ty),
              { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗
              live_place_pts T env root dq (.Tuple vals) ty ∗ live_place_inbounds T root totalSz) }} := by
  intro root ty field_place
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hs, #Hinb⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := Ms) callers fr up s ty s_ptr hfty hget
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hacc := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env root dq (.Tuple vals) ty
    totalSz totalAl Size.ZERO foff hlay_tot (by simp [Size.ZERO]; exact hle)
  icases hacc $$ [Hs] with ⟨%dq_a, Hraw, Halive, Hclose⟩
  · iframe Hs Hinb
  have hlt : Int.ofNat field < SpecList.len sized_fields := by
    have ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hfield
    simp [SpecList.len]
    exact hlt'
  have hidx : SpecList.indexAtM sized_fields (Int.ofNat field) = .ret (foff, field_ty) := by
    simp [SpecList.indexAtM, hfield]
    rfl
  have hlay_tot_r : ty.layout T = .ret (.Sized totalSz totalAl) := Ty.layout_eq_ret_of_layout? T ty (.Sized totalSz totalAl) hlay_tot
  have hlay_fld_r : field_ty.layout T = .ret (.Sized fieldSz fieldAl) :=
    Ty.layout_eq_ret_of_layout? T field_ty (.Sized fieldSz fieldAl) hlay_fld
  have hcomp_sz : env.computeSize (.Sized totalSz totalAl) root.ptr.metadata = .ret totalSz := by
    simp [GlobalEnv.computeSize, root, ThinPointer.widen]; rfl
  have hplace_zero : (placeOffset root Size.ZERO).ptr.thin_pointer = root.ptr.thin_pointer := by
    simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  iexists sized_fields, headLay, none, foff, field_ty, (.Sized totalSz totalAl), totalSz,
    (.Sized fieldSz fieldAl), dq_a
  isplitr
  · apply BI.pure_intro; refine ⟨rfl, Int.natCast_nonneg field, hlt, hidx, hlay_tot_r, hcomp_sz, hle, hlay_fld_r,
      hinb_off, hinb_addr⟩
  isplitl [Halive]
  · rw [← hplace_zero]; iexact Halive
  iintro Halive'
  have his_sized : (!(LayoutStrategy.Sized fieldSz fieldAl).isSized) = false := rfl
  have hadd_zero : ({ addr := s_ptr.addr + Size.ZERO.bytes, provenance := s_ptr.provenance } :
      ThinPointer (BasicProvenance Unit)) = s_ptr := by
    simp [Size.ZERO, Size.bytes]
  simp [his_sized, Bool.false_eq_true, field_place, placeOffset, root, ThinPointer.widen]
  isplitr; · apply BI.pure_intro; exact trivial
  isplitl [Hraw Hclose Halive']
  · iapply Hclose $$ Hraw
    rw [hadd_zero]
    iexact Halive'
  · iexact Hinb

/-- Load a `noSafePtrs` field of a local tuple/struct into an uninitialized local: `dst = s.field`. -/
theorem live_wp_assign_field_load_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst s : LocalName) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (field : Nat) (foff : Offset) (field_ty : Ty) (totalSz fieldSz : Size) (totalAl fieldAl : Align)
    (dst_ptr s_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (vals : List MrValue) (v_f : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Field (.Local s) (Int.ofNat field)))))
    (hfdst : fr.func.locals.get dst = some field_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfs : fr.func.locals.get s = some (.Tuple sized_fields headLay none)) (hs : fr.locals.get s = some s_ptr)
    (hwf_tup : (Ty.Tuple sized_fields headLay none).Wf T env.prog) (hwf_fld : field_ty.Wf T env.prog)
    (hno : field_ty.hasNoSafePtrs = true) (hfield : sized_fields[field]? = some (foff, field_ty)) (hval_get : vals[field]? = some v_f)
    (hlay_tot : (Ty.Tuple sized_fields headLay none).layout? T = some (.Sized totalSz totalAl))
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl)) (hle : foff.raw ≤ totalSz.raw)
    (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds (s_ptr.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (s_ptr.addr + f.1.bytes) = true) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true }
    let ty := Ty.Tuple sized_fields headLay none
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) field_ty ∗
      live_place_pts T env root dq (.Tuple vals) ty ∗
      live_place_inbounds T root totalSz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_f field_ty -∗
        live_place_pts T env root dq (.Tuple vals) ty -∗
        live_place_inbounds T root totalSz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro root ty
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.Load (.Field (.Local s) (Int.ofNat field))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hs, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst field_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hfp := wpi_evalPlace_field_local env TermPost tid (Ms := ⊤) callers fr up s s_ptr sized_fields headLay vals
    field foff field_ty totalSz fieldSz totalAl fieldAl dq hfs hs hfield hlay_tot hlay_fld
    hle hinb_off hinb_addr $$ [Hs]
  · iframe Hs Hinb
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hrest, Hfp⟩
  icases Hrest with ⟨⟨⟨Hdst, #Hinb0⟩, Hk⟩, _⟩
  iapply IrisITree.wpi_wand $$ Hfp; iintro %res_f ⟨%hres_f, Hs', #Hinb'⟩; subst hres_f; dsimp only
  have hacc := live_place_pts_tuple_field_acc_read (GF := GF) env root dq vals sized_fields headLay
    field foff field_ty hwf_tup haligned hfield
  icases hacc $$ Hs' with ⟨%vi, %hvi, Hfld, Hclose⟩
  have hveq : vi = v_f := by
    rw [hval_get] at hvi
    cases hvi
    rfl
  subst hveq
  icases live_place_pts_extract_val_valid env (placeOffset root foff) dq vi field_ty $$ Hfld with ⟨Hfld, #Hv⟩
  iexists dq, vi
  isplitr; · apply BI.pure_intro; exact ⟨hwf_fld, hno⟩
  isplitl [Hfld]; · iexact Hfld
  iintro Hfld'
  ihave Hs'' := Hclose $$ Hfld'
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_fld⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hs'' Hinb'

/-- Store a `noSafePtrs` local into a field of a local tuple/struct: `s.field = src`. -/
theorem live_wp_assign_field_store_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (s src : LocalName) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (field : Nat) (foff : Offset) (field_ty : Ty) (totalSz fieldSz : Size) (totalAl fieldAl : Align)
    (s_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_s : DFrac) (vals : List MrValue) (v_new : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Field (.Local s) (Int.ofNat field)) (.Load (.Local src))))
    (hfs : fr.func.locals.get s = some (.Tuple sized_fields headLay none)) (hs : fr.locals.get s = some s_ptr)
    (hfsrc : fr.func.locals.get src = some field_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_tup : (Ty.Tuple sized_fields headLay none).Wf T env.prog) (hwf_fld : field_ty.Wf T env.prog)
    (hno : field_ty.hasNoSafePtrs = true) (hfield : sized_fields[field]? = some (foff, field_ty))
    (hlay_tot : (Ty.Tuple sized_fields headLay none).layout? T = some (.Sized totalSz totalAl))
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl)) (hle : foff.raw ≤ totalSz.raw)
    (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds (s_ptr.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (s_ptr.addr + f.1.bytes) = true) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true }
    let ty := Ty.Tuple sized_fields headLay none
    ▷ (live_place_pts T env root (.own 1) (.Tuple vals) ty ∗
      live_place_inbounds T root totalSz ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new field_ty ∗
      (live_place_pts T env root (.own 1) (.Tuple (vals.set field v_new)) ty -∗
        live_place_inbounds T root totalSz -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new field_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro root ty
  refine live_wp_assign_place env TermPost tid exits callers fr up blk
    (.Field (.Local s) (Int.ofNat field)) (.Load (.Local src)) _ hblk hne hstmt ?_
  iintro ⟨Hs, #Hinb, Hsrc, Hk⟩
  ihave Hfp := wpi_evalPlace_field_local env TermPost tid callers fr up s s_ptr sized_fields headLay vals
    field foff field_ty totalSz fieldSz totalAl fieldAl (.own 1) hfs hs hfield hlay_tot hlay_fld
    hle hinb_off hinb_addr $$ [Hs]
  · iframe Hs Hinb
  iapply IrisITree.wpi_wand $$ Hfp; iintro %res_f ⟨%hres_f, Hs', #Hinb'⟩; subst hres_f; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_s v_new field_ty $$ Hsrc with ⟨Hsrc, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src field_ty src_ptr dq_s v_new
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_fld hno $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res_v ⟨%hres_v, Hsrc'⟩; subst hres_v; dsimp only
  have hacc := live_place_pts_tuple_field_acc_write (GF := GF) env root vals sized_fields headLay
    field foff field_ty hwf_tup haligned hfield
  icases hacc $$ Hs' with ⟨%v_old, %_, Hfld, Hclose⟩
  iexists v_old
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_fld⟩
  isplitl [Hfld]; · iexact Hfld
  isplitr; · iexact Hv
  iintro Hfld'
  ihave Hs'' := Hclose $$ %v_new Hfld'
  iexists callers, fr
  isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hs'' Hinb' Hsrc'

end StructAndTupleCombinators

section EnumSliceBoxCellCombinators

/-- Construct an enum variant value from a `noSafePtrs` payload local into an uninitialized local. -/
theorem live_wp_assign_variant_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (discr : Int) (enum_ty data_ty : Ty)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Variant discr (.Load (.Local src)) enum_ty)))
    (hfdst : fr.func.locals.get dst = some enum_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some data_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_enum : enum_ty.Wf T env.prog) (hwf_data : data_ty.Wf T env.prog) (hno : data_ty.hasNoSafePtrs = true)
    (hval_var : val_valid T env v data_ty ⊢@{IProp GF} val_valid T env (.Variant discr v) enum_ty) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) enum_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v data_ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Variant discr v) enum_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v data_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.Variant discr (.Load (.Local src)) enum_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up dst enum_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq v data_ty $$ Hsrc with ⟨Hsrc, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src data_ty src_ptr dq v
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_data hno $$ Hsrc
  apply (iwp_evalValue_variant (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, Hk⟩, _⟩, #Hv⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_enum⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hval_var; iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Set the discriminant of a local enum whose variant payload is already initialized in-place. -/
theorem live_wp_setDiscriminant_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : LocalName) (value : Int)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (size : Size) (align : Align) (var : Variant)
    (dst_ptr : ThinPointer (BasicProvenance Unit)) (data : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.SetDiscriminant (.Local dst) value))
    (hfdst : fr.func.locals.get dst = some (.Enum variants discr_ty disc size align))
    (hdst : fr.locals.get dst = some dst_ptr) (hwf : (Ty.Enum variants discr_ty disc size align).Wf T env.prog)
    (hvar : variants.get value = some var) (hal : align.isAligned dst_ptr.addr = true)
    (hsz_s : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (haddr_u : SpecInt.inBounds dst_ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hend_u : SpecInt.inBounds (dst_ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    let dp : MrPlace := { ptr := dst_ptr.widen none, aligned := true }
    let ety := Ty.Enum variants discr_ty disc size align
    ▷ (live_place_pts T env dp (.own 1) data var.ty ∗ live_place_inbounds T dp size ∗
      (live_place_pts T env dp (.own 1) (.Variant value data) ety -∗ live_place_inbounds T dp size -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro dp ety
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.SetDiscriminant (.Local dst) value) hblk hne hstmt
    _ ?_
  apply (iwp_evalStatement_setDiscriminant_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hp, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up dst ety dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  iexists variants, discr_ty, disc, size, align, var, data
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwf, hvar, hal, hsz_s, haddr_u, hend_u⟩
  isplitl [Hp]; · iexact Hp
  isplitr; · iexact Hinb
  iintro Hp'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hp' Hinb

/-- Read the discriminant of a local enum into an uninitialized integer local: `dst = GetDiscriminant (.Local e)`. -/
theorem live_wp_assign_getDiscriminant_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst e : LocalName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (dst_ptr e_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (d : Int) (data : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.GetDiscriminant (.Local e))))
    (hfdst : fr.func.locals.get dst = some (.Int discr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfe : fr.func.locals.get e = some (.Enum variants discr_ty disc size align)) (he : fr.locals.get e = some e_ptr)
    (hwf_d : (Ty.Int discr_ty).Wf T env.prog) (hwf_e : (Ty.Enum variants discr_ty disc size align).Wf T env.prog)
    (hrep : discr_ty.canRepresent d = true) (hsz_s : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (haddr_u : SpecInt.inBounds e_ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hend_u : SpecInt.inBounds (e_ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    let ep : MrPlace := { ptr := e_ptr.widen none, aligned := true }
    let ety := Ty.Enum variants discr_ty disc size align
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int discr_ty) ∗
      live_place_pts T env ep dq (.Variant d data) ety ∗ live_place_inbounds T ep size ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int d) (.Int discr_ty) -∗
        live_place_pts T env ep dq (.Variant d data) ety -∗ live_place_inbounds T ep size -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro ep ety
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.GetDiscriminant (.Local e)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, He, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up dst (.Int discr_ty) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_getDiscriminant_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, He⟩, #Hinb0⟩, Hk⟩, _⟩
  ihave Hpl_e := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up e ety e_ptr hfe he
  iapply IrisITree.wpi_wand $$ Hpl_e; iintro %res2 %hres2; subst hres2; dsimp only
  iexists variants, discr_ty, disc, size, align, dq, d, data
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwf_e, hsz_s, haddr_u, hend_u⟩
  isplitl [He]; · iexact He
  isplitr; · iexact Hinb0
  iintro He'
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_d⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; apply BI.pure_intro; exact hrep
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' He' Hinb0

/-- `split_at_mut` helper on a `mutRefHandle`-managed typed slice (`RegionAbs.live_typed_slice_pts_split_at_mut_handle`),
    exposing the prefix `[0..k)` and suffix `[k..len)` slices alongside the full restoration wand. -/
theorem live_slice_split_at_mut_handle
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (vals : List MrValue)
    (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (Back : List MrValue → IProp GF)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k ≤ vals.length) :
    ⊢@{IProp GF}
      mutRefHandle (fun pl vs => live_typed_slice_pts T env pl (.own 1) vs elem) p vals Back -∗
      live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) (vals.take k) elem ∗
      live_typed_slice_pts T env
        (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) (vals.drop k) elem ∗
      (∀ (vals₁ vals₂ : List MrValue),
        RegionAbs
          iprop(live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) vals₁ elem ∗
                live_typed_slice_pts T env
                  (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) vals₂ elem)
          (Back (vals₁ ++ vals₂))) :=
  live_typed_slice_pts_split_at_mut_handle env p vals elem elemSz elemAl k Back hwf helay hk

/-- `Box<T>` heap allocation (`Terminator.Intrinsic .Allocate [szExpr, alExpr] (.Local ret) (some nb)`),
    evaluating `[szExpr, alExpr]` with spatial preconditions `Psz`, `Pal` (producing `Qsz`, `Qal`) to constant
    sizes `(sz.bytes, al.bytes)` and yielding a fresh heap `stackSlotTok` alongside `live_place_pts_uninit`. -/
theorem live_wp_allocate_box_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr fr' : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (szExpr alExpr : ValueExpr) (retLoc : LocalName) (nb : BbName)
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (szTy alTy ty : Ty) (sz : Size) (al : Align)
    (Psz Qsz Pal Qal : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Allocate [szExpr, alExpr] (.Local retLoc) (some nb))
    (hwf_raw : (Ty.Ptr (.Raw .None)).Wf T env.prog) (hfret : fr.func.locals.get retLoc = some (Ty.Ptr (.Raw .None)))
    (hret : fr.locals.get retLoc = some ret_ptr) (hsz_from : Size.fromBytes sz.bytes = some sz)
    (hal_from : Align.fromBytes al.bytes = some al) (hlay : ty.layout? T = some (.Sized sz al))
    (hvalid : Target.validSize T sz = true) (hjump : fr.jumpToBlock nb = fr')
    (hsz_eval : Psz ⊢ WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env szExpr)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Int sz.bytes, szTy),
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qsz) }})
    (hal_eval : Pal ⊢ WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env alExpr)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Int al.bytes, alTy),
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qal) }}) :
    ▷ (live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (Ty.Ptr (.Raw .None)) ∗
      Psz ∗ Pal ∗
      (∀ id addr,
        ⌜addr > 0 ∧ al.isAligned addr = true ∧
          SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
        stackSlotTok T id .Heap addr sz al -∗
        live_place_pts_uninit T env
          { ptr := ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
            aligned := true } (.own 1) ty -∗
        live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none))
          (Ty.Ptr (.Raw .None)) -∗
        Qsz -∗ Qal -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_allocate_live_place_uninit hwide env TermPost tid exits callers fr up blk
    [szExpr, alExpr] (.Local retLoc) nb hwf_raw hblk heq hterm _ ?_
  iintro ⟨Hret_u, HPsz, HPal, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up retLoc (Ty.Ptr (.Raw .None)) ret_ptr hfret hret
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  dsimp only [SpecList.mapStateM]
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hsz := hsz_eval $$ HPsz
  iapply IrisITree.wpi_wand $$ Hsz; iintro %rsz ⟨%hrsz, HQsz⟩; subst hrsz; dsimp only
  simp only [pure_bind]
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hal := hal_eval $$ HPal
  iapply IrisITree.wpi_wand $$ Hal; iintro %ral ⟨%hral, HQal⟩; subst hral; dsimp only
  rw [embedLangStep_pure]
  iapply (wpi_pure (PROP := IProp GF))
  rw [embedLangStep_pure]
  iapply (wpi_pure (PROP := IProp GF))
  iexists sz.bytes, al.bytes, szTy, alTy, sz, al, ty,
    { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up }
  isplitr
  · apply BI.pure_intro
    have hjb : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb =
        ITree.ret { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up } := by
      rw [← hjump]
      exact Thread.jumpToBlock_append_singleton callers fr .Enabled up nb
    exact ⟨trivial, rfl, hsz_from, hal_from, hlay, hvalid, hjb, rfl⟩
  isplitl [Hret_u]; · iexact Hret_u
  iintro %id %addr %hb Htok
  ihave Hk1 := Hk $$ %id %addr %hb Htok
  dsimp only [ThinPointer.widen]
  iintro Hpts_u Hret_p
  iapply Hk1 $$ Hpts_u Hret_p HQsz HQal

/-- `Box<T>` heap deallocation (`Terminator.Intrinsic .Deallocate [ptr, sz, al] (.Local ret) (some nb)`). -/
theorem live_wp_deallocate_box_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (retLoc : LocalName) (nb : BbName)
    (P : IProp GF) (hwf_unit : unitTy.Wf T env.prog) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Intrinsic .Deallocate arguments (.Local retLoc) (some nb))
    (hwp : P ⊢
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env (.Local retLoc))) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤{{ x,
            WPi embedLangStep tid (ExceptT.run (arguments.mapStateM x.2 fun arg th => th.evalValueLang env arg)) @>
              langH T (threadWP env TermPost) NoErrPost; ⊤{{ y,
                iprop(∃ ptr : ThinPointer (BasicProvenance Unit), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
                  ⌜x.1.2 = unitTy ∧
                    y.1 = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                    Size.fromBytes sizeBytes = some size ∧ Align.fromBytes alignBytes = some align ∧
                    ptr.provenance = some (id, ()) ∧ ty.layout? T = some (.Sized size align) ∧
                    y.2.jumpToBlock nb = .ret th4 ∧ th4.state = .Enabled⌝ ∗
                  stackSlotTok T id .Heap ptr.addr size align ∗
                  live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
                  live_place_pts_uninit T env x.1.1 (.own 1) unitTy ∗
                  (live_place_pts T env x.1.1 (.own 1) unitValue unitTy -∗
                    cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_deallocate_live_place hwide env TermPost tid exits callers fr up blk
    arguments (.Local retLoc) nb hwf_unit hblk heq hterm P hwp

private theorem wpi_evalPlace_deref_raw_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (r : LocalName)
    (ptr_ty : PtrType) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hsafe : ptr_ty.safePointee = none)
    (hmeta : p_ptr.metadata = none) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalPlaceLang env (.Deref (.Load (.Local r)) pt_ty))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
          iprop(⌜res = ((p, pt_ty), th)⌝ ∗
            live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty)) }} := by
  intro th p
  have hno_r : (Ty.Ptr ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  have hty_lay : pt_ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  have hal_p : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by
    rw [hmeta]; simp [GlobalEnv.computeAlign]; rfl
  apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env (.Load (.Local r)) pt_ty)
  iintro Hr
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    th env fr r (.Ptr ptr_ty) r_ptr dq_r (.Ptr p_ptr)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r hno_r $$ Hr
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hr'⟩; subst hres; dsimp only
  iexists p_ptr, ptr_ty, (.Sized sz al), al
  isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl, hsafe, hty_lay, hal_p⟩
  simp only [haligned]
  isplitr; · apply BI.pure_intro; rfl
  iexact Hr'

/-- Read a `noSafePtrs` value through a raw pointer local (`dst = *r`, `r : *mut T` / `*const T`). -/
theorem live_wp_assign_raw_deref_load_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (ptr_ty : PtrType) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_p : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty))))
    (hfdst : fr.func.locals.get dst = some pt_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = none) (hmeta : p_ptr.metadata = none)
    (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pt_ty ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p dq_p v pt_ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v pt_ty -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p dq_p v pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hp, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst pt_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hrp := wpi_evalPlace_deref_raw_local env TermPost tid callers fr up r ptr_ty pt_ty sz al
    r_ptr p_ptr dq_r hfr hr hwf_r hsafe hmeta hlay haligned $$ Hr
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, Hp⟩, Hk⟩, _⟩, Hrp⟩
  iapply IrisITree.wpi_wand $$ Hrp; iintro %res_r ⟨%hres_r, Hr'⟩; subst hres_r; dsimp only
  icases live_place_pts_extract_val_valid env p dq_p v pt_ty $$ Hp with ⟨Hp, #Hv⟩
  iexists dq_p, v
  isplitr; · apply BI.pure_intro; exact ⟨hwf_pt, hno⟩
  isplitl [Hp]; · iexact Hp
  iintro Hp'
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_pt⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hr' Hp'

/-- Write a `ValueExpr` through a raw pointer local into an uninitialized destination (`*r = src`,
    e.g. initializing `Box<T>` or `MyArc<T>` immediately after `Allocate`). -/
theorem live_wp_assign_raw_deref_store_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r : LocalName) (src : ValueExpr) (ptr_ty : PtrType) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (Psrc : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) pt_ty) src))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog)
    (hsafe : ptr_ty.safePointee = none) (hmeta : p_ptr.metadata = none)
    (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true)
    (hsrc : Psrc ⊢
      WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env src)) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤{{ y,
            iprop(⌜pt_ty = y.1.2⌝ ∗ val_valid T env y.1.1 pt_ty ∗
              (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
               live_place_pts T env { ptr := p_ptr, aligned := true } (.own 1) y.1.1 pt_ty -∗
                ∃ init1 fr1, ⌜y.2.stack = init1 ++ [fr1] ∧ y.2.state = .Enabled⌝ ∗
                  cfg_region_wp env TermPost tid exits
                    { stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }],
                      state := y.2.state, unwind_payloads := y.2.unwind_payloads })) }}) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts_uninit T env p (.own 1) pt_ty ∗ Psrc) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Deref (.Load (.Local r)) pt_ty) src _ hblk hne hstmt ?_
  iintro ⟨Hr, Hp_u, HPsrc⟩
  ihave Hrp := wpi_evalPlace_deref_raw_local env TermPost tid callers fr up r ptr_ty pt_ty sz al
    r_ptr p_ptr dq_r hfr hr hwf_r hsafe hmeta hlay haligned $$ Hr
  iapply IrisITree.wpi_wand $$ Hrp; iintro %res_r ⟨%hres_r, Hr'⟩; subst hres_r; dsimp only
  ihave Hvs := hsrc $$ HPsrc
  iapply IrisITree.wpi_wand $$ Hvs; iintro %⟨⟨v_new, ty_src⟩, th2⟩ ⟨%hty_eq, #Hv_new, Hk⟩
  isplitr; · apply BI.pure_intro; exact ⟨hty_eq, hwide, hwf_pt⟩
  isplitl [Hp_u]; · iexact Hp_u
  isplitr; · iexact Hv_new
  iintro Hp'
  iapply Hk $$ Hr' Hp'

/-- Store a `noSafePtrs` local through a raw pointer local into an uninitialized destination (`*r = Load (.Local src)`). -/
theorem live_wp_assign_raw_deref_store_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r src : LocalName) (ptr_ty : PtrType) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_s : DFrac) (v_new : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src))))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hfsrc : fr.func.locals.get src = some pt_ty) (hsrc_loc : fr.locals.get src = some src_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = none) (hmeta : p_ptr.metadata = none)
    (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts_uninit T env p (.own 1) pt_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p (.own 1) v_new pt_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; iintro ⟨Hr, Hp_u, Hsrc, Hk⟩
  iapply live_wp_assign_raw_deref_store_uninit hwide env TermPost tid exits callers fr up blk
    r (.Load (.Local src)) ptr_ty pt_ty sz al r_ptr p_ptr dq_r
    iprop(live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p (.own 1) v_new pt_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
    hblk hne hstmt hfr hr hwf_r hwf_pt hsafe hmeta hlay haligned ?_
  · iintro ⟨Hsrc', Hk'⟩
    icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty
      $$ Hsrc' with ⟨Hsrc', #Hv_new⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src pt_ty src_ptr dq_s v_new
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc_loc hwf_pt hno $$ Hsrc'
    iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hsrc''⟩; subst hres
    isplitr; · apply BI.pure_intro; rfl
    isplitr; · iexact Hv_new
    iintro Hr' Hp'
    iexists callers, fr
    isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
    iapply Hk' $$ Hr' Hp' Hsrc''
  · inext
    iframe Hr Hp_u Hsrc Hk

/-- Store a `noSafePtrs` local through a raw pointer local into an already-initialized destination (`*r = Load (.Local src)`). -/
theorem live_wp_assign_raw_deref_store_local
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r src : LocalName) (ptr_ty : PtrType) (pt_ty : Ty) (sz : Size) (al : Align)
    (r_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r dq_s : DFrac) (v_old v_new : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src))))
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hfsrc : fr.func.locals.get src = some pt_ty) (hsrc_loc : fr.locals.get src = some src_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hno : pt_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = none) (hmeta : p_ptr.metadata = none)
    (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p (.own 1) v_old pt_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty ∗
      (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p (.own 1) v_new pt_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine live_wp_assign_place env TermPost tid exits callers fr up blk (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src)) _ hblk hne hstmt ?_
  iintro ⟨Hr, Hp, Hsrc, Hk⟩
  ihave Hrp := wpi_evalPlace_deref_raw_local env TermPost tid callers fr up r ptr_ty pt_ty sz al
    r_ptr p_ptr dq_r hfr hr hwf_r hsafe hmeta hlay haligned $$ Hr
  iapply IrisITree.wpi_wand $$ Hrp; iintro %res_r ⟨%hres_r, Hr'⟩; subst hres_r; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_s v_new pt_ty
    $$ Hsrc with ⟨Hsrc, #Hv_new⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src pt_ty src_ptr dq_s v_new
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc_loc hwf_pt hno $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hsrc'⟩; subst hres
  iexists v_old
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf_pt⟩
  isplitl [Hp]; · iexact Hp
  isplitr; · iexact Hv_new
  iintro Hp'
  iexists callers, fr
  isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hr' Hp' Hsrc'

private theorem wpi_evalValue_load_by_placeLoad
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (srcPlace : PlaceExpr) (p : MrPlace) (ty : Ty) (v : MrValue) (Psrc Qsrc Q Q' : IProp GF)
    (hpl : Psrc ⊢ WPi embedLangStep tid (ExceptT.run (self.evalPlaceLang env srcPlace)) @>
      langH T SpawnOblig NoErrPost; ⊤{{ res, iprop(⌜res = ((p, ty), self)⌝ ∗ Qsrc) }})
    (hload : Q ⊢ WPi embedLangStep tid (ExceptT.run (env.placeLoadLang p ty)) @>
      langH T SpawnOblig NoErrPost; ⊤{{ res, iprop(⌜res = v⌝ ∗ Q') }}) :
    iprop(Psrc ∗ Q) ⊢ WPi embedLangStep tid (ExceptT.run (self.evalValueLang env (.Load srcPlace))) @>
      langH T SpawnOblig TermPost; ⊤{{ res, iprop(⌜res = ((v, ty), self)⌝ ∗ Qsrc ∗ Q') }} := by
  unfold Thread.evalValueLang; iintro ⟨HPsrc, HQ⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hpl := hpl $$ HPsrc
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res ⟨%hres, HQsrc⟩; subst hres; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hld := hload $$ HQ
  iapply IrisITree.wpi_wand $$ Hld; iintro %res_v ⟨%hv, HQ'⟩; subst hv
  rw [embedLangStep_pure]
  iapply (wpi_pure (PROP := IProp GF))
  isplitr; · apply BI.pure_intro; rfl
  iframe HQsrc HQ'

/-- `MyCell<T>::get` wrapper (`Assign (.Local dst) (.Load srcPlace)`) via `CellAndArc.cell_get_acc`,
    parameterized by spatial precondition `Psrc` and postcondition `Qsrc` for `evalPlaceLang env srcPlace`,
    and extracting `val_valid T env v ty` directly from `live_place_pts` inside `cell_get_acc`. -/
theorem live_wp_cell_get_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (pool : NaInvPoolName) (N : Namespace) {F : CoPset}
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (srcPlace : PlaceExpr) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (v : MrValue) (Pinv : MrValue → IProp GF) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (Psrc Qsrc : IProp GF)
    (hmask : ↑N ⊆ F) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load srcPlace)))
    (hfdst : fr.func.locals.get dst = some ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hsrc_pl : Psrc ⊢ WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env srcPlace)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        iprop(⌜res = ((p, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qsrc) }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ty ∗
      Psrc ∗ cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v ty -∗
        Qsrc -∗ cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load srcPlace) _ hblk hne hstmt ?_
  iintro ⟨Hdst, HPsrc, Hc, Hcv, Hna, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up dst ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hcell_wp :
      iprop(cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F) ⊢
        WPi embedLangStep tid (ExceptT.run (env.placeLoadLang p ty)) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
            iprop(⌜res = v⌝ ∗ val_valid T env v ty ∗
              cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F) }} := by
    iintro Hcell
    imod (cell_get_acc pool N env p ty γ q v Pinv CoPset.subseteq_top hmask) $$ Hcell with
      ⟨Hpts, HP, Hpool_diff, Hclose⟩
    icases live_place_pts_extract_val_valid env p (.own 1) v ty $$ Hpts with ⟨Hpts, #Hv⟩
    ihave Hwp := iwp_placeLoad_noSafePtrs_live (threadWP env TermPost) NoErrPost tid env p (.own 1) v ty hwf hno $$ Hpts
    iapply wpi_fupd
    iapply IrisITree.wpi_wand $$ Hwp
    iintro %res ⟨%hres, Hpts'⟩
    imod Hclose $$ [Hpts' HP Hpool_diff] with ⟨Hshr, Hval, Hpool⟩
    · iframe Hpts' HP Hpool_diff
    imodintro
    isplitr; · apply BI.pure_intro; exact hres
    isplitr; · iexact Hv
    iframe Hshr Hval Hpool
  have hload := wpi_evalValue_load_by_placeLoad (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env srcPlace p ty v Psrc Qsrc
    iprop(cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F)
    iprop(val_valid T env v ty ∗ cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F)
    hsrc_pl hcell_wp
  ihave Hld := hload $$ [HPsrc Hc Hcv Hna]
  · iframe HPsrc Hc Hcv Hna
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, HQsrc, #Hv, Hc', Hcv', Hna'⟩; subst hres2; dsimp only
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' HQsrc
  iframe Hc' Hcv' Hna'

/-- Convenience `MyCell<T>::get` combinator for the direct MIR pattern `dst = *r`
    (`Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) ty))`) where `r : *mut ty` / `*const ty`. -/
theorem live_wp_cell_get_deref_raw_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (pool : NaInvPoolName) (N : Namespace) {F : CoPset}
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (ptr_ty : PtrType) (ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac)
    (γ : CellName) (q : Qp) (v : MrValue) (Pinv : MrValue → IProp GF)
    (hmask : ↑N ⊆ F) (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = none) (hmeta : p_ptr.metadata = none)
    (hlay : ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) ty))))
    (hfdst : fr.func.locals.get dst = some ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ty ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v ty -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        cellShr T pool N env p ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  exact live_wp_cell_get_local_uninit hwide pool N env TermPost tid exits callers fr up blk dst
    (.Deref (.Load (.Local r)) ty) p ty γ q v Pinv dst_ptr
    (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty))
    (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty))
    hmask hwf hno hblk hne hstmt hfdst hdst
    (wpi_evalPlace_deref_raw_local env TermPost tid callers fr up r ptr_ty ty sz al r_ptr p_ptr dq_r
      hfr hr hwf_r hsafe hmeta hlay haligned)

/-- `MyArc<T>` shared deref read wrapper (`Assign (.Local dst) (.Load srcPlace)`) via `CellAndArc.arc_deref_read`,
    parameterized by spatial precondition `Psrc` and postcondition `Qsrc` for `evalPlaceLang env srcPlace`,
    and extracting `val_valid T env v L.dataTy` directly from `live_place_pts` inside `arc_deref_read`. -/
theorem live_wp_arc_deref_load_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [ArcLibGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : LocalName) (srcPlace : PlaceExpr)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (Pinv : MrValue → IProp GF)
    (dst_ptr : ThinPointer (BasicProvenance Unit)) (Psrc Qsrc : IProp GF)
    (hwf : L.dataTy.Wf T env.prog) (hno : L.dataTy.hasNoSafePtrs = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load srcPlace)))
    (hfdst : fr.func.locals.get dst = some L.dataTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hsrc_pl : Psrc ⊢ WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env srcPlace)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        iprop(⌜res = ((L.dataPlace ptr, L.dataTy), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qsrc) }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) L.dataTy ∗
      Psrc ∗ arcHandle N env ptr L id cap γ q v Pinv ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v L.dataTy -∗
        Qsrc -∗ arcHandle N env ptr L id cap γ q v Pinv -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load srcPlace) _ hblk hne hstmt ?_
  iintro ⟨Hdst, HPsrc, Ha, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid (Ms := ⊤) callers fr up dst L.dataTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have harc_wp :
      arcHandle N env ptr L id cap γ q v Pinv ⊢
        WPi embedLangStep tid (ExceptT.run (env.placeLoadLang (L.dataPlace ptr) L.dataTy)) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
            iprop(⌜res = v⌝ ∗ val_valid T env v L.dataTy ∗ arcHandle N env ptr L id cap γ q v Pinv) }} := by
    iintro Hhandle
    icases arc_deref_read N env ptr L id cap γ q v Pinv $$ Hhandle with ⟨Hdata, Hrestore⟩
    icases live_place_pts_extract_val_valid env (L.dataPlace ptr) (.own q) v L.dataTy $$ Hdata with ⟨Hdata, #Hv⟩
    ihave Hwp := iwp_placeLoad_noSafePtrs_live (threadWP env TermPost) NoErrPost tid env
      (L.dataPlace ptr) (.own q) v L.dataTy hwf hno $$ Hdata
    iapply IrisITree.wpi_wand $$ Hwp
    iintro %res ⟨%hres, Hdata'⟩
    isplitr; · apply BI.pure_intro; exact hres
    isplitr; · iexact Hv
    iapply Hrestore $$ Hdata'
  have hload := wpi_evalValue_load_by_placeLoad (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env srcPlace
    (L.dataPlace ptr) L.dataTy v Psrc Qsrc
    (arcHandle N env ptr L id cap γ q v Pinv)
    iprop(val_valid T env v L.dataTy ∗ arcHandle N env ptr L id cap γ q v Pinv)
    hsrc_pl harc_wp
  ihave Hld := hload $$ [HPsrc Ha]
  · iframe HPsrc Ha
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, HQsrc, #Hv, Ha'⟩; subst hres2; dsimp only
  isplitr; · apply BI.pure_intro; exact ⟨rfl, hwide, hwf⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · apply BI.pure_intro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' HQsrc Ha'

/-- Convenience `MyArc<T>` deref-load combinator for the direct MIR pattern `dst = *r`
    where `r : *const L.dataTy` (`Ty.Ptr ptr_ty`, `ptr_ty.safePointee = none`). -/
theorem live_wp_arc_deref_load_raw_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [ArcLibGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName)
    (ptr_ty : PtrType) (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (Pinv : MrValue → IProp GF)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (dq_r : DFrac)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf : L.dataTy.Wf T env.prog) (hno : L.dataTy.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = none) (hmeta : (L.dataPlace ptr).ptr.metadata = none)
    (hlay : L.dataTy.layout? T = some (.Sized sz al))
    (haligned : al.isAligned (L.dataPlace ptr).ptr.thin_pointer.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) L.dataTy))))
    (hfdst : fr.func.locals.get dst = some L.dataTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) L.dataTy ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr (L.dataPlace ptr).ptr) (.Ptr ptr_ty) ∗
      arcHandle N env ptr L id cap γ q v Pinv ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v L.dataTy -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr (L.dataPlace ptr).ptr) (.Ptr ptr_ty) -∗
        arcHandle N env ptr L id cap γ q v Pinv -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  live_wp_arc_deref_load_uninit hwide N env TermPost tid exits callers fr up blk dst
    (.Deref (.Load (.Local r)) L.dataTy) ptr L id cap γ q v Pinv dst_ptr
    (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr (L.dataPlace ptr).ptr) (.Ptr ptr_ty))
    (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr (L.dataPlace ptr).ptr) (.Ptr ptr_ty))
    hwf hno hblk hne hstmt hfdst hdst
    (wpi_evalPlace_deref_raw_local env TermPost tid callers fr up r ptr_ty L.dataTy sz al
      r_ptr (L.dataPlace ptr).ptr dq_r hfr hr hwf_r hsafe hmeta hlay haligned)

/-- Convenience `MyArc<T>` deref-load combinator for the direct MIR pattern `dst = *r`
    where `r : &L.dataTy` (`Ty.Ptr ptr_ty`, `ptr_ty.safePointee = some pointee`), e.g. from `MyArc::deref`. -/
theorem live_wp_arc_deref_load_ref_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [ArcLibGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName)
    (ptr_ty : PtrType) (pointee : PointeeInfo) (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (Pinv : MrValue → IProp GF)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (dq_r : DFrac)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf : L.dataTy.Wf T env.prog) (hno : L.dataTy.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : (L.dataPlace ptr).ptr.metadata = none)
    (hal_pt : env.computeAlign pointee.layout (L.dataPlace ptr).ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout (L.dataPlace ptr).ptr.metadata = .ret sz)
    (hlay : L.dataTy.layout? T = some (.Sized sz al))
    (haligned : al.isAligned (L.dataPlace ptr).ptr.thin_pointer.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) L.dataTy))))
    (hfdst : fr.func.locals.get dst = some L.dataTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) L.dataTy ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr (L.dataPlace ptr).ptr) (.Ptr ptr_ty) ∗
      arcHandle N env ptr L id cap γ q v Pinv ∗
      live_place_inbounds T (L.dataPlace ptr) sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v L.dataTy -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr (L.dataPlace ptr).ptr) (.Ptr ptr_ty) -∗
        arcHandle N env ptr L id cap γ q v Pinv -∗
        live_place_inbounds T (L.dataPlace ptr) sz -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply live_wp_assign_load_deref_local_uninit hwide env TermPost tid exits callers fr up blk
    dst r ptr_ty pointee L.dataTy sz al dst_ptr r_ptr (L.dataPlace ptr).ptr dq_r (.own q) v
    hblk hne hstmt hfdst hdst hfr hr hwf_r hwf hno hsafe hmeta hal_pt hsz_pt hlay haligned
  inext
  icases Hpre with ⟨Hdst, Hr, Ha, #Hinb, Hk⟩
  have hdp : L.dataPlace ptr = { ptr := (L.dataPlace ptr).ptr, aligned := true } := rfl
  icases arc_deref_read N env ptr L id cap γ q v Pinv $$ Ha with ⟨Hdata, Hrestore⟩
  isplitl [Hdst]; · iexact Hdst
  isplitl [Hr]; · iexact Hr
  isplitl [Hdata]; · rw [← hdp]; iexact Hdata
  isplitr; · rw [← hdp]; iexact Hinb
  iintro Hdst' Hr' Hdata' #Hinb'
  ihave Ha' := Hrestore $$ [Hdata']
  · rw [← hdp]; iexact Hdata'
  iapply Hk $$ Hdst' Hr' Ha'
  rw [hdp]; iexact Hinb'

end EnumSliceBoxCellCombinators

/-! ## Section 3: Ergonomic `live_*` Borrow & ADT Tactics -/

section BorrowTactics

/-- Extended side-condition tactic covering pointer/reference/box well-formedness & layouts. -/
macro "live_borrow_side" : tactic => `(tactic| (
  first
    | live_side | exact ty_wf_u64MutRef_X86_64 _ | exact ty_wf_u64ShrRef_X86_64 _
    | exact ty_wf_u64Box_X86_64 _ | exact ty_wf_rawThinPtr_X86_64 _ | exact ty_hasNoSafePtrs_rawPtr _
    | exact ty_layout_u64_X86_64 | exact ty_layout_bool_X86_64 | exact ty_layout_u8_X86_64
    | exact ty_layout_unit_X86_64 | exact ty_layout_ptr_X86_64 _ rfl
    | (try dsimp only; (try simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign, Size.fromBytes, Align.fromBytes, ThinPointer.widen]); first | rfl | assumption | decide)))

/-- Step `Statement.StorageLive loc` on a fresh local `loc`, preserving the bounds hypothesis
    `hb : addr > 0 ∧ align.isAligned addr = true ∧ SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true`. -/
macro "live_storage_live_bounds" hlive:ident ptr:ident id:ident hprov:ident hb:ident Htok:ident Hun:ident "at" loc:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get_none (by rfl)
  · rfl
  inext; iintro %$id %addr %$hb $Htok:ident $Hun:ident
  let $ptr:ident : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by decide) (by rfl)).2
  try dsimp only))

/-- Step `Statement.Validate (.Local loc) fnEntry` on a sized reference `&T` / `&mut T`. -/
macro "live_validate_ref" hwide:ident hlive:ident Hr:ident Hp:ident Hinb:ident : tactic => `(tactic| (
  iapply (live_wp_validate_local_ref_sized $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus live_borrow_side); (focus rfl)
  rotate_left 2
  inext; try dsimp only [mutRefTy, shrRefTy, refTy]
  isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hp]; (focus iexact $Hp)
  isplitr; (focus iexact $Hinb)
  rotate_right 2; (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hr:ident $Hp:ident #$Hinb:ident; try dsimp only))

/-- Step `Statement.Validate (.Local loc) fnEntry` on a mutable reference backed by `liveMutRefD`. -/
macro "live_validate_handle" hwide:ident hlive:ident Hr:ident Hh:ident : tactic => `(tactic| (
  iapply (live_wp_validate_local_mutRefHandle $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus live_borrow_side)
  rotate_left 2
  inext
  isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hh]; (focus iexact $Hh)
  rotate_right 2; (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hr:ident $Hh:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.AddrOf (.Local src) (.Ref .Mutable pointee))` into uninit `dst`. -/
macro "live_addr_of_mut_uninit" hwide:ident hlive:ident Hdst:ident Hsrc:ident Hinb:ident Hh:ident
    "by" hpv:tacticSeq : tactic => `(tactic| (
  iapply (live_wp_assign_addrOf_mut_local_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus live_borrow_side)
  rotate_left 3
  inext; isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hsrc]; (focus iexact $Hsrc)
  isplitr; (focus iexact $Hinb)
  rotate_right 3; (focus live_borrow_side); (focus live_borrow_side); (focus ($hpv))
  iintro $Hdst:ident $Hh:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.AddrOf (.Local src) (.Ref .Immutable pointee))` into uninit `dst`. -/
macro "live_addr_of_shr_uninit" hwide:ident hlive:ident Hdst:ident Hsrc1:ident Hsrc2:ident Hinb:ident
    "by" hpv:tacticSeq : tactic => `(tactic| (
  iapply (live_wp_assign_addrOf_shr_local_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus live_borrow_side)
  rotate_left 3
  inext; isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hsrc1]; (focus iexact $Hsrc1)
  isplitr; (focus iexact $Hinb)
  rotate_right 3; (focus live_borrow_side); (focus live_borrow_side); (focus ($hpv))
  iintro $Hdst:ident $Hsrc1:ident $Hsrc2:ident #$Hinb:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty))` (`dst = *r`). -/
macro "live_deref_load_uninit" hwide:ident hlive:ident Hdst:ident Hr:ident Hp:ident Hinb:ident : tactic => `(tactic| (
  iapply (live_wp_assign_load_deref_local_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus rfl)
  rotate_left 5
  inext; try dsimp only [mutRefTy, shrRefTy, refTy]
  isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hp]; (focus iexact $Hp)
  isplitr; (focus iexact $Hinb)
  rotate_right 5; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hdst:ident $Hr:ident $Hp:ident #$Hinb:ident; try dsimp only))

/-- Step `Assign (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src))` (`*r = src`). -/
macro "live_deref_store_local" hwide:ident hlive:ident Hr:ident Hp:ident Hinb:ident Hsrc:ident : tactic => `(tactic| (
  iapply (live_wp_assign_deref_local_store_local $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus rfl)
  rotate_left 5
  inext; try dsimp only [mutRefTy, shrRefTy, refTy]
  isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hp]; (focus iexact $Hp)
  isplitr; (focus iexact $Hinb)
  isplitl [$Hsrc]; (focus iexact $Hsrc)
  rotate_right 5; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hr:ident $Hp:ident #$Hinb:ident $Hsrc:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty))` on a `liveMutRefD` handle. -/
macro "live_deref_handle_load_uninit" hwide:ident hlive:ident Hdst:ident Hr:ident Hh:ident : tactic => `(tactic| (
  iapply (live_wp_assign_deref_handle_load_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus rfl)
  rotate_left 5
  inext; try dsimp only [mutRefTy, shrRefTy, refTy]
  isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hh]; (focus iexact $Hh)
  rotate_right 5; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hdst:ident $Hr:ident $Hh:ident; try dsimp only))

/-- Step `Assign (.Deref (.Load (.Local r)) pt_ty) (.Load (.Local src))` on a `liveMutRefD` handle. -/
macro "live_deref_handle_store_local" hwide:ident hlive:ident Hr:ident Hh:ident Hsrc:ident : tactic => `(tactic| (
  iapply (live_wp_assign_deref_handle_store_local $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus rfl)
  rotate_left 5
  inext; isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hh]; (focus iexact $Hh)
  isplitl [$Hsrc]; (focus iexact $Hsrc)
  rotate_right 5; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hr:ident $Hh:ident $Hsrc:ident; try dsimp only))

/-- Step reborrow `Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Mutable pointee))` on a `liveMutRefD` handle. -/
macro "live_reborrow_mut_uninit" hwide:ident hlive:ident Hdst:ident Hr:ident Hh:ident : tactic => `(tactic| (
  iapply (live_wp_assign_addrOf_deref_handle_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus live_borrow_side)
  rotate_left 4
  inext; try dsimp only [mutRefTy, shrRefTy, refTy]
  isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hr]; (focus iexact $Hr)
  isplitl [$Hh]; (focus iexact $Hh)
  rotate_right 4; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hdst:ident $Hr:ident $Hh:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.Load (.Field (.Local s) _))` on a tuple/struct local. -/
macro "live_field_load_uninit" hwide:ident hlive:ident Hdst:ident Hs:ident Hinb:ident : tactic => `(tactic| (
  iapply (live_wp_assign_field_load_local_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  rotate_left 8
  inext; isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hs]; (focus iexact $Hs)
  isplitr; (focus iexact $Hinb)
  rotate_right 8; (focus rfl); (focus rfl); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hdst:ident $Hs:ident #$Hinb:ident; try dsimp only))

/-- Step `Assign (.Field (.Local s) _) (.Load (.Local src))` on a tuple/struct local. -/
macro "live_field_store_local" hwide:ident hlive:ident Hs:ident Hinb:ident Hsrc:ident : tactic => `(tactic| (
  iapply (live_wp_assign_field_store_local $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  rotate_left 7
  inext; isplitl [$Hs]; (focus iexact $Hs)
  isplitr; (focus iexact $Hinb)
  isplitl [$Hsrc]; (focus iexact $Hsrc)
  rotate_right 7; (focus rfl); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hs:ident #$Hinb:ident $Hsrc:ident; try dsimp only))

/-- Step `Statement.SetDiscriminant (.Local dst) value`. -/
macro "live_set_discr" hlive:ident Hp:ident Hinb:ident : tactic => `(tactic| (
  iapply live_wp_setDiscriminant_local
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus live_borrow_side); (focus rfl)
  rotate_left 4
  inext; isplitl [$Hp]; (focus iexact $Hp)
  isplitr; (focus iexact $Hinb)
  rotate_right 4; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hp:ident #$Hinb:ident; try dsimp only))

/-- Step `Assign (.Local dst) (.GetDiscriminant (.Local e))`. -/
macro "live_get_discr_uninit" hwide:ident hlive:ident Hdst:ident He:ident Hinb:ident : tactic => `(tactic| (
  iapply (live_wp_assign_getDiscriminant_local_uninit $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem)); (focus rfl); (focus exact ($hlive).get (by live_mem))
  (focus live_borrow_side); (focus live_borrow_side)
  rotate_left 4
  inext; isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$He]; (focus iexact $He)
  isplitr; (focus iexact $Hinb)
  rotate_right 4; (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side); (focus live_borrow_side)
  iintro $Hdst:ident $He:ident #$Hinb:ident; try dsimp only))

private theorem borrow_removeLocal_nil {α : Type} (loc : LocalName) : removeLocal (α := α) loc [] = [] := rfl

private theorem borrow_removeLocal_eq {α : Type} (loc k : LocalName) (v : α) (tl rest : List (LocalName × α))
    (heq : removeLocal loc [(k, v)] = []) (hrec : removeLocal loc tl = rest) : removeLocal loc ((k, v) :: tl) = rest := by
  dsimp only [removeLocal] at heq ⊢; revert heq; split <;> simp_all

private theorem borrow_removeLocal_ne {α : Type} (loc k : LocalName) (v : α) (tl rest : List (LocalName × α))
    (hne : removeLocal loc [(k, v)] = [(k, v)]) (hrec : removeLocal loc tl = rest) :
    removeLocal loc ((k, v) :: tl) = (k, v) :: rest := by dsimp only [removeLocal] at hne ⊢; revert hne; split <;> simp_all

/-- Step function-level `Terminator.Return` returning `&mut T` backed by `liveMutRefD`. -/
macro "live_return_fn_mut" hwide:ident hlive:ident Hh:ident Htok:ident HretPts:ident Hdst:ident Hcont:ident : tactic => `(tactic| (
  iapply (live_wp_return_fn_mutRefHandle_live $hwide)
  (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus rfl); (focus exact ($hlive).get (by live_mem))
  · dsimp only; apply ($hlive).perm_ret
    · live_mem
    · repeat (first | exact borrow_removeLocal_nil _ | (apply borrow_removeLocal_eq; · rfl) | (apply borrow_removeLocal_ne; · rfl))
  (focus (first | assumption | rfl)); (focus live_borrow_side); (focus live_borrow_side)
  rotate_left 2
  try dsimp only [mutRefTy, shrRefTy, refTy, liveMutRefD]
  isplitl [$Hh]; (focus iexact $Hh)
  isplitl [$Htok]; (focus ((try simp [Target.ptrSize, Target.ptrAlign, Target.PTR_SIZE, Target.PTR_ALIGN, Size.fromBytesConst]); iexact $Htok))
  isplitl [$HretPts]; (focus ((try simp only [ite_true, ite_false, Bool.false_eq_true]); iexact $HretPts))
  isplitl [$Hdst]; (focus iexact $Hdst)
  isplitl [$Hcont]; (focus iexact $Hcont)
  rotate_right 2; (focus live_borrow_side); (focus live_borrow_side)))

end BorrowTactics

/-! ## Section 4: Smoke Tests (`swap_u64` & `choose_mut_u64`) -/

section LiveTacticsBorrowsTests

private def bLn (n : UInt32) : LocalName := ⟨⟨n⟩⟩
private def bBn (n : UInt32) : BbName := ⟨⟨n⟩⟩

private def swapU64Fn : Function :=
  { locals := SpecMap.mk [(bLn 0, unitTy), (bLn 1, mutRefTy u64Pointee), (bLn 2, mutRefTy u64Pointee), (bLn 3, u64Ty), (bLn 4, u64Ty)]
    args := [bLn 1, bLn 2], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk [(bBn 0,
      { statements :=
          [.Validate (.Local (bLn 1)) true, .Validate (.Local (bLn 2)) true,
           .StorageLive (bLn 3), .Assign (.Local (bLn 3)) (.Load (.Deref (.Load (.Local (bLn 1))) u64Ty)),
           .StorageLive (bLn 4), .Assign (.Local (bLn 4)) (.Load (.Deref (.Load (.Local (bLn 2))) u64Ty)),
           .Assign (.Deref (.Load (.Local (bLn 1))) u64Ty) (.Load (.Local (bLn 4))),
           .Assign (.Deref (.Load (.Local (bLn 2))) u64Ty) (.Load (.Local (bLn 3))),
           .StorageDead (bLn 4), .StorageDead (bLn 3), .Assign (.Local (bLn 0)) (.Tuple [] unitTy)]
        terminator := .Return, kind := .Regular })] }

theorem swap_u64_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (px py : ThinPointer (BasicProvenance Unit)) (vx vy : MrValue)
    (hax : (⟨3⟩ : Align).isAligned px.addr = true) (hay : (⟨3⟩ : Align).isAligned py.addr = true) :
    let plx : MrPlace := { ptr := px.widen none, aligned := true };
    let ply : MrPlace := { ptr := py.widen none, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost swapU64Fn
      (fun args => iprop(⌜args = [(.Ptr plx.ptr, mutRefTy u64Pointee), (.Ptr ply.ptr, mutRefTy u64Pointee)]⌝ ∗
        live_place_pts X86_64 env plx (.own 1) vx u64Ty ∗ live_place_inbounds X86_64 plx ⟨8⟩ ∗
        live_place_pts X86_64 env ply (.own 1) vy u64Ty ∗ live_place_inbounds X86_64 ply ⟨8⟩))
      (fun rv => iprop(⌜rv = unitValue⌝ ∗
        live_place_pts X86_64 env plx (.own 1) vy u64Ty ∗ live_place_inbounds X86_64 plx ⟨8⟩ ∗
        live_place_pts X86_64 env ply (.own 1) vx u64Ty ∗ live_place_inbounds X86_64 ply ⟨8⟩)) := by
  intro plx ply; unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some unitTy = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨⟨%hargs, Hx, #Hix, Hy, #Hiy⟩, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 unitTy ⟨0⟩ ⟨0⟩ ty_layout_unit_X86_64 $$ Hret_fr with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr swapU64Fn.args (bLn 1) [bLn 2] rfl p1 [p2]
      (.Ptr plx.ptr, mutRefTy u64Pointee) [(.Ptr ply.ptr, mutRefTy u64Pointee)] $$ Hargs_fr with ⟨Harg1, Hargs_fr⟩
    icases live_frame_args_pts_cons env callee_fr [bLn 2] (bLn 2) [] rfl p2 [] (.Ptr ply.ptr, mutRefTy u64Pointee) [] $$ Hargs_fr with ⟨Harg2, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 1) p1 (.Ptr plx.ptr) (mutRefTy u64Pointee) (mutRefTy u64Pointee) ⟨8⟩ ⟨3⟩
      rfl (ty_layout_ptr_X86_64 _ rfl) $$ Harg1 with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 2) p2 (.Ptr ply.ptr) (mutRefTy u64Pointee) (mutRefTy u64Pointee) ⟨8⟩ ⟨3⟩
      rfl (ty_layout_ptr_X86_64 _ rfl) $$ Harg2 with ⟨%id2, %⟨hloc2, _, hprov2, _, _⟩, Htok2, Hp2⟩
    have hlive : LiveLocals (bLn 3) fr_locals [(bLn 0, p0), (bLn 1, p1), (bLn 2, p2)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> first | exact hloc0 | exact hloc1 | exact hloc2)
    dsimp only [callee_fr]
    live_validate_ref widePtrWf_X86_64 hlive Hp1 Hx Hix
    live_validate_ref widePtrWf_X86_64 hlive Hp2 Hy Hiy
    live_storage_live hlive p3 id3 hprov3 Htok3 Hun3 at (bLn 3)
    live_deref_load_uninit widePtrWf_X86_64 hlive Hun3 Hp1 Hx Hix
    live_storage_live hlive p4 id4 hprov4 Htok4 Hun4 at (bLn 4)
    live_deref_load_uninit widePtrWf_X86_64 hlive Hun4 Hp2 Hy Hiy
    live_deref_store_local widePtrWf_X86_64 hlive Hp1 Hx Hix Hun4
    live_deref_store_local widePtrWf_X86_64 hlive Hp2 Hy Hiy Hun3
    live_storage_dead hlive Htok4 Hun4 at (bLn 4)
    live_storage_dead hlive Htok3 Hun3 at (bLn 3)
    live_assign_unit_uninit widePtrWf_X86_64 hlive Hun0 Hp0
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0 HdstU Hcont
    isplitl [Htok1 Hp1 Htok2 Hp2]
    · simp only [listSep]; isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts env swapU64Fn (bLn 1) p1 id1 ⟨8⟩ ⟨3⟩ (.Ptr plx.ptr) (Ty.Ptr (.Ref .Mutable u64Pointee)) rfl (ty_layout_ptr_X86_64 _ rfl) hprov1); iframe Htok1 Hp1
      · isplitl [Htok2 Hp2]
        · iapply (live_local_slot_res_of_pts env swapU64Fn (bLn 2) p2 id2 ⟨8⟩ ⟨3⟩ (.Ptr ply.ptr) (Ty.Ptr (.Ref .Mutable u64Pointee)) rfl (ty_layout_ptr_X86_64 _ rfl) hprov2); iframe Htok2 Hp2
        · iempintro
    · isplitr; · ipureintro; rfl
      iframe Hx Hix Hy Hiy

private def chooseMutFn : Function :=
  { locals := SpecMap.mk [(bLn 0, mutRefTy u64Pointee), (bLn 1, .Bool), (bLn 2, mutRefTy u64Pointee), (bLn 3, mutRefTy u64Pointee)]
    args := [bLn 1, bLn 2, bLn 3], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk
      [(bBn 0,
        { statements := [.Validate (.Local (bLn 1)) true, .Validate (.Local (bLn 2)) true, .Validate (.Local (bLn 3)) true]
          terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (bLn 1)))) (SpecMap.mk [(0, bBn 2)]) (bBn 1), kind := .Regular }),
       (bBn 1,
        { statements := [.Assign (.Local (bLn 0)) (.AddrOf (.Deref (.Load (.Local (bLn 2))) u64Ty) (.Ref .Mutable u64Pointee))]
          terminator := .Return, kind := .Regular }),
       (bBn 2,
        { statements := [.Assign (.Local (bLn 0)) (.AddrOf (.Deref (.Load (.Local (bLn 3))) u64Ty) (.Ref .Mutable u64Pointee))]
          terminator := .Return, kind := .Regular })] }

theorem choose_mut_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (b : Bool) (px py : ThinPointer (BasicProvenance Unit)) (vx vy : Int) (BackX BackY : MrValue → IProp GF) :
    let plx : MrPlace := { ptr := px.widen none, aligned := true };
    let ply : MrPlace := { ptr := py.widen none, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost chooseMutFn
      (fun args => iprop(⌜args = [(.Bool b, .Bool), (.Ptr plx.ptr, mutRefTy u64Pointee), (.Ptr ply.ptr, mutRefTy u64Pointee)]⌝ ∗
        liveMutRefD X86_64 env u64Ty ⟨8⟩ plx (.Int vx) BackX ∗ liveMutRefD X86_64 env u64Ty ⟨8⟩ ply (.Int vy) BackY))
      (fun rv => iprop(⌜rv = .Ptr (if b then plx.ptr else ply.ptr)⌝ ∗
        liveMutRefD X86_64 env u64Ty ⟨8⟩ (if b then plx else ply) (.Int (if b then vx else vy))
          (fun w => iprop(BackX (if b then w else .Int vx) ∗ BackY (if b then .Int vy else w))))) := by
  intro plx ply; unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some (mutRefTy u64Pointee) = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨⟨%hargs, Hhx, Hhy⟩, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 (mutRefTy u64Pointee) ⟨8⟩ ⟨3⟩ (ty_layout_ptr_X86_64 _ rfl) $$ Hret_fr
      with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr chooseMutFn.args (bLn 1) [bLn 2, bLn 3] rfl p1 [p2, p3]
      (.Bool b, .Bool) [(.Ptr plx.ptr, mutRefTy u64Pointee), (.Ptr ply.ptr, mutRefTy u64Pointee)] $$ Hargs_fr with ⟨Harg1, Hargs_fr⟩
    icases live_frame_args_pts_cons env callee_fr [bLn 2, bLn 3] (bLn 2) [bLn 3] rfl p2 [p3]
      (.Ptr plx.ptr, mutRefTy u64Pointee) [(.Ptr ply.ptr, mutRefTy u64Pointee)] $$ Hargs_fr with ⟨Harg2, Hargs_fr⟩
    icases live_frame_args_pts_cons env callee_fr [bLn 3] (bLn 3) [] rfl p3 [] (.Ptr ply.ptr, mutRefTy u64Pointee) [] $$ Hargs_fr with ⟨Harg3, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 1) p1 (.Bool b) .Bool .Bool ⟨1⟩ ⟨0⟩ rfl ty_layout_bool_X86_64 $$ Harg1
      with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 2) p2 (.Ptr plx.ptr) (mutRefTy u64Pointee) (mutRefTy u64Pointee) ⟨8⟩ ⟨3⟩
      rfl (ty_layout_ptr_X86_64 _ rfl) $$ Harg2 with ⟨%id2, %⟨hloc2, _, hprov2, _, _⟩, Htok2, Hp2⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 3) p3 (.Ptr ply.ptr) (mutRefTy u64Pointee) (mutRefTy u64Pointee) ⟨8⟩ ⟨3⟩
      rfl (ty_layout_ptr_X86_64 _ rfl) $$ Harg3 with ⟨%id3, %⟨hloc3, _, hprov3, _, _⟩, Htok3, Hp3⟩
    have hlive : LiveLocals (bLn 4) fr_locals [(bLn 0, p0), (bLn 1, p1), (bLn 2, p2), (bLn 3, p3)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> first | exact hloc0 | exact hloc1 | exact hloc2 | exact hloc3)
    dsimp only [callee_fr]
    live_validate widePtrWf_X86_64 hlive Hp1
    live_validate_handle widePtrWf_X86_64 hlive Hp2 Hhx
    live_validate_handle widePtrWf_X86_64 hlive Hp3 Hhy
    live_switch_bool hlive Hp1 hb
    · subst hb
      live_reborrow_mut_uninit widePtrWf_X86_64 hlive Hun0 Hp2 Hhx
      ihave Hhx' := liveMutRefD_collapse env u64Ty ⟨8⟩ plx (.Int vx) BackX $$ Hhx
      iunfold liveMutRefD at Hhx'; iunfold liveMutRefD at Hhy
      ihave Hch := mutRefHandle_choose_pair (fun pl w => iprop(live_place_pts X86_64 env pl (.own 1) w u64Ty ∗ live_place_inbounds X86_64 pl ⟨8⟩))
        true plx ply (.Int vx) (.Int vy) BackX BackY $$ Hhx' Hhy
      live_return_fn_mut widePtrWf_X86_64 hlive Hch Htok0 Hun0 HdstU Hcont
      isplitl [Htok1 Hp1 Htok2 Hp2 Htok3 Hp3]
      · simp only [listSep]; isplitl [Htok1 Hp1]
        · iapply (live_local_slot_res_of_pts env chooseMutFn (bLn 1) p1 id1 ⟨1⟩ ⟨0⟩ (.Bool true) .Bool rfl ty_layout_bool_X86_64 hprov1); iframe Htok1 Hp1
        · isplitl [Htok2 Hp2]
          · iapply (live_local_slot_res_of_pts env chooseMutFn (bLn 2) p2 id2 ⟨8⟩ ⟨3⟩ (.Ptr plx.ptr) (Ty.Ptr (.Ref .Mutable u64Pointee)) rfl (ty_layout_ptr_X86_64 _ rfl) hprov2); iframe Htok2 Hp2
          · isplitl [Htok3 Hp3]
            · iapply (live_local_slot_res_of_pts env chooseMutFn (bLn 3) p3 id3 ⟨8⟩ ⟨3⟩ (.Ptr ply.ptr) (Ty.Ptr (.Ref .Mutable u64Pointee)) rfl (ty_layout_ptr_X86_64 _ rfl) hprov3); iframe Htok3 Hp3
            · iempintro
      · iintro Hch'; simp only [ite_true]
        isplitr; · ipureintro; trivial
        iexact Hch'
    · subst hb
      live_reborrow_mut_uninit widePtrWf_X86_64 hlive Hun0 Hp3 Hhy
      ihave Hhy' := liveMutRefD_collapse env u64Ty ⟨8⟩ ply (.Int vy) BackY $$ Hhy
      iunfold liveMutRefD at Hhx; iunfold liveMutRefD at Hhy'
      ihave Hch := mutRefHandle_choose_pair (fun pl w => iprop(live_place_pts X86_64 env pl (.own 1) w u64Ty ∗ live_place_inbounds X86_64 pl ⟨8⟩))
        false plx ply (.Int vx) (.Int vy) BackX BackY $$ Hhx Hhy'
      live_return_fn_mut widePtrWf_X86_64 hlive Hch Htok0 Hun0 HdstU Hcont
      isplitl [Htok1 Hp1 Htok2 Hp2 Htok3 Hp3]
      · simp only [listSep]; isplitl [Htok1 Hp1]
        · iapply (live_local_slot_res_of_pts env chooseMutFn (bLn 1) p1 id1 ⟨1⟩ ⟨0⟩ (.Bool false) .Bool rfl ty_layout_bool_X86_64 hprov1); iframe Htok1 Hp1
        · isplitl [Htok2 Hp2]
          · iapply (live_local_slot_res_of_pts env chooseMutFn (bLn 2) p2 id2 ⟨8⟩ ⟨3⟩ (.Ptr plx.ptr) (Ty.Ptr (.Ref .Mutable u64Pointee)) rfl (ty_layout_ptr_X86_64 _ rfl) hprov2); iframe Htok2 Hp2
          · isplitl [Htok3 Hp3]
            · iapply (live_local_slot_res_of_pts env chooseMutFn (bLn 3) p3 id3 ⟨8⟩ ⟨3⟩ (.Ptr ply.ptr) (Ty.Ptr (.Ref .Mutable u64Pointee)) rfl (ty_layout_ptr_X86_64 _ rfl) hprov3); iframe Htok3 Hp3
            · iempintro
      · iintro Hch'; simp only [Bool.false_eq_true, ite_false]
        isplitr; · ipureintro; trivial
        iexact Hch'

private def borrowMutShrSmokeFn : Function :=
  { locals := SpecMap.mk
      [(bLn 0, u64Ty), (bLn 1, u64Ty), (bLn 2, u64Ty),
       (bLn 3, mutRefTy u64Pointee), (bLn 4, u64Ty),
       (bLn 5, shrRefTy u64Pointee), (bLn 6, u64Ty)]
    args := [bLn 1], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk [(bBn 0,
      { statements :=
          [.Validate (.Local (bLn 1)) true,
           .StorageLive (bLn 2),
           .Assign (.Local (bLn 2)) (.Load (.Local (bLn 1))),
           .StorageLive (bLn 3),
           .Assign (.Local (bLn 3)) (.AddrOf (.Local (bLn 2)) (.Ref .Mutable u64Pointee)),
           .StorageLive (bLn 4),
           .Assign (.Local (bLn 4)) (.Load (.Deref (.Load (.Local (bLn 3))) u64Ty)),
           .Assign (.Deref (.Load (.Local (bLn 3))) u64Ty) (.Load (.Local (bLn 1))),
           .StorageLive (bLn 5),
           .Assign (.Local (bLn 5)) (.AddrOf (.Local (bLn 2)) (.Ref .Immutable u64Pointee)),
           .StorageLive (bLn 6),
           .Assign (.Local (bLn 6)) (.Load (.Deref (.Load (.Local (bLn 5))) u64Ty)),
           .Assign (.Local (bLn 0)) (.Load (.Local (bLn 6))),
           .StorageDead (bLn 6), .StorageDead (bLn 5), .StorageDead (bLn 4),
           .StorageDead (bLn 3), .StorageDead (bLn 2)]
        terminator := .Return, kind := .Regular })] }

theorem borrow_mut_shr_smoke_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (vx : MrValue) :
    ⊢@{IProp GF} live_fn_spec env TermPost borrowMutShrSmokeFn
      (fun args => iprop(⌜args = [(vx, u64Ty)]⌝))
      (fun rv => iprop(⌜rv = vx⌝)) := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some u64Ty = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨%hargs, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 u64Ty ⟨8⟩ ⟨3⟩ ty_layout_u64_X86_64 $$ Hret_fr with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr borrowMutShrSmokeFn.args (bLn 1) [] rfl p1 []
      (vx, u64Ty) [] $$ Hargs_fr with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 1) p1 vx u64Ty u64Ty ⟨8⟩ ⟨3⟩ rfl ty_layout_u64_X86_64 $$ Harg1
      with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    have hlive : LiveLocals (bLn 2) fr_locals [(bLn 0, p0), (bLn 1, p1)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> first | exact hloc0 | exact hloc1)
    dsimp only [callee_fr]
    live_validate widePtrWf_X86_64 hlive Hp1
    live_storage_live_bounds hlive p2 id2 hprov2 hb2 Htok2 Hun2 at (bLn 2)
    have hal2_al : (⟨3⟩ : Align).isAligned (p2.widen none).thin_pointer.addr = true := hb2.2.1
    ihave ⟨Htok2, #Hinb2⟩ := stackSlotTok_to_live_place_inbounds id2 .Stack p2.addr _ _ $$ Htok2
    live_assign_load_uninit widePtrWf_X86_64 hlive Hun2 Hp1 Hp2
    live_storage_live hlive p3 id3 hprov3 Htok3 Hun3 at (bLn 3)
    live_addr_of_mut_uninit widePtrWf_X86_64 hlive Hun3 Hp2 Hinb2 Hh3 by
      (exact live_ptr_valid_ref_sized env { ptr := p2.widen none, aligned := true } .Mutable ⟨8⟩ ⟨3⟩ (.Sized []) true true
        rfl (Int.ne_of_gt hb2.1) hal2_al (live_place_inbounds_of_stack (T := X86_64) (sz := ⟨8⟩) hb2.1 hb2.2.2) (by decide))
    live_storage_live hlive p4 id4 hprov4 Htok4 Hun4 at (bLn 4)
    live_deref_handle_load_uninit widePtrWf_X86_64 hlive Hun4 Hun3 Hh3
    live_deref_handle_store_local widePtrWf_X86_64 hlive Hun3 Hh3 Hp1
    iunfold liveMutRefD at Hh3
    iapply cfg_region_wp_fupd
    imod (mutRefHandle_end (fun pl w => iprop(live_place_pts X86_64 env pl (.own 1) w u64Ty ∗ live_place_inbounds X86_64 pl (Size.fromBytesConst 8)))
      { ptr := p2.widen none, aligned := true } vx
      (fun w => iprop(live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } (.own 1) w u64Ty ∗ live_place_inbounds X86_64 { ptr := p2.widen none, aligned := true } (Size.fromBytesConst 8)))) $$ Hh3 with ⟨Hp2', #Hinb2'⟩
    imodintro
    live_storage_live hlive p5 id5 hprov5 Htok5 Hun5 at (bLn 5)
    live_addr_of_shr_uninit widePtrWf_X86_64 hlive Hun5 Hp2' Hp2_s Hinb2' by
      (exact live_ptr_valid_ref_sized env { ptr := p2.widen none, aligned := true } .Immutable ⟨8⟩ ⟨3⟩ (.Sized []) true true
        rfl (Int.ne_of_gt hb2.1) hb2.2.1 (live_place_inbounds_of_stack (T := X86_64) (sz := ⟨8⟩) hb2.1 hb2.2.2) (by decide))
    live_storage_live hlive p6 id6 hprov6 Htok6 Hun6 at (bLn 6)
    live_deref_load_uninit widePtrWf_X86_64 hlive Hun6 Hun5 Hp2' Hinb2'
    live_assign_load_uninit widePtrWf_X86_64 hlive Hun0 Hun6 Hp0
    have hsplit_p2 := (live_place_pts_split_iff (GF := GF) env { ptr := p2.widen none, aligned := true } (Qp.half 1) (Qp.half 1) vx u64Ty).mpr
    rw [Qp.half_add_half] at hsplit_p2
    ihave Hp2_full := hsplit_p2 $$ [Hp2' Hp2_s]
    · iframe Hp2' Hp2_s
    live_storage_dead hlive Htok6 Hun6 at (bLn 6)
    live_storage_dead hlive Htok5 Hun5 at (bLn 5)
    live_storage_dead hlive Htok4 Hun4 at (bLn 4)
    live_storage_dead hlive Htok3 Hun3 at (bLn 3)
    live_storage_dead hlive Htok2 Hp2_full at (bLn 2)
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0 HdstU Hcont
    isplitl [Htok1 Hp1]
    · simp only [listSep]; isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts env borrowMutShrSmokeFn (bLn 1) p1 id1 ⟨8⟩ ⟨3⟩ vx u64Ty rfl ty_layout_u64_X86_64 hprov1); iframe Htok1 Hp1
      · iempintro
    · ipureintro; rfl

private abbrev tuple2U64Ty : Ty := tuple2Ty u64Ty u64Ty ⟨8⟩ ⟨16⟩ ⟨3⟩

private def tupleFieldSmokeFn : Function :=
  { locals := SpecMap.mk [(bLn 0, u64Ty), (bLn 1, tuple2U64Ty), (bLn 2, u64Ty)]
    args := [bLn 1], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk [(bBn 0,
      { statements :=
          [.StorageLive (bLn 2),
           .Assign (.Local (bLn 2)) (.Load (.Field (.Local (bLn 1)) 0)),
           .Assign (.Field (.Local (bLn 1)) 1) (.Load (.Local (bLn 2))),
           .Assign (.Local (bLn 0)) (.Load (.Local (bLn 2))),
           .StorageDead (bLn 2)]
        terminator := .Return, kind := .Regular })] }

theorem tuple_field_smoke_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (v0 v1 : MrValue) :
    ⊢@{IProp GF} live_fn_spec env TermPost tupleFieldSmokeFn
      (fun args => iprop(⌜args = [(.Tuple [v0, v1], tuple2U64Ty)]⌝))
      (fun rv => iprop(⌜rv = v0⌝)) := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some u64Ty = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨%hargs, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 u64Ty ⟨8⟩ ⟨3⟩ ty_layout_u64_X86_64 $$ Hret_fr with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr tupleFieldSmokeFn.args (bLn 1) [] rfl p1 []
      (.Tuple [v0, v1], tuple2U64Ty) [] $$ Hargs_fr with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 1) p1 (.Tuple [v0, v1]) tuple2U64Ty tuple2U64Ty ⟨16⟩ ⟨3⟩ rfl rfl $$ Harg1
      with ⟨%id1, %⟨hloc1, _, hprov1, hpos1, hal1, hinb1⟩, Htok1, Hp1⟩
    ihave ⟨Htok1, #Hinb1_raw⟩ := stackSlotTok_to_live_place_inbounds id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ $$ Htok1
    have hp1_eq : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := by
      cases p1; cases hprov1; rfl
    ihave #Hinb1 := (show live_place_inbounds X86_64 { ptr := ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } ⟨16⟩ ⊢@{IProp GF}
        live_place_inbounds X86_64 { ptr := p1.widen none, aligned := true } ⟨16⟩ from by rw [hp1_eq]) $$ Hinb1_raw
    have hlive : LiveLocals (bLn 2) fr_locals [(bLn 0, p0), (bLn 1, p1)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> first | exact hloc0 | exact hloc1)
    dsimp only [callee_fr]
    have hwf_tup : tuple2U64Ty.Wf X86_64 env.prog := by
      simp [Ty.Wf, Ty.checkWf, Ty.attachTupleFieldsWf, Ty.checkUnsizedFieldWf,
        TupleHeadLayout.checkWf, IntType.checkWf, u64Ty, u64IntTy]
      rfl
    have hal_fields : ∀ f ∈ ([(Size.ZERO, u64Ty), (⟨8⟩, u64Ty)] : List (Offset × Ty)),
        ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (p1.addr + f.1.bytes) = true := by
      intro f hf fsz fal hflay
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
      have h8 : (⟨3⟩ : Align).bytes = 8 := rfl
      rcases hf with rfl | rfl
      · cases hflay
        change Align.isAligned ⟨3⟩ (p1.addr + Size.ZERO.bytes) = true
        simp [Align.isAligned, Size.ZERO, Size.bytes] at hal1 ⊢; exact hal1
      · cases hflay
        change Align.isAligned ⟨3⟩ (p1.addr + (⟨8⟩ : Offset).bytes) = true
        simp [Align.isAligned, Size.bytes, h8] at hal1 ⊢
        change p1.addr % 8 = 0 at hal1
        change (p1.addr + 8) % 8 = 0
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
        exact hal1
    have hinb_f0 : SpecInt.inBounds (p1.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
      have hinb0 := live_place_inbounds_of_stack (T := X86_64) (p := { ptr := p1.widen none, aligned := true }) (sz := ⟨16⟩) hpos1 hinb1
      dsimp only [ThinPointer.widen] at hinb0
      simpa [Size.ZERO, Size.bytes] using hinb0
    have hinb_f1 : SpecInt.inBounds (p1.addr + (⟨8⟩ : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true := by
      have h8b : (⟨8⟩ : Offset).bytes = 8 := rfl
      rw [h8b]
      have h16b : (⟨16⟩ : Size).bytes = 16 := rfl
      rw [h16b] at hinb1
      exact specInt_inBounds_unsigned_le (Int.le_of_lt (Int.add_pos hpos1 (by decide)))
        (Int.add_le_add_left (by decide) p1.addr) hinb1
    live_storage_live hlive p2 id2 hprov2 Htok2 Hun2 at (bLn 2)
    live_field_load_uninit widePtrWf_X86_64 hlive Hun2 Hp1 Hinb1
    live_field_store_local widePtrWf_X86_64 hlive Hp1 Hinb1 Hun2
    live_assign_load_uninit widePtrWf_X86_64 hlive Hun0 Hun2 Hp0
    live_storage_dead hlive Htok2 Hun2 at (bLn 2)
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0 HdstU Hcont
    isplitl [Htok1 Hp1]
    · dsimp only [callee_fr]; simp only [listSep]; isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts env tupleFieldSmokeFn (bLn 1) p1 id1 ⟨16⟩ ⟨3⟩ _ tuple2U64Ty rfl rfl hprov1); iframe Htok1 Hp1
      · iempintro
    · ipureintro; rfl

private abbrev optU64Var0 : Variant :=
  { ty := .Tuple [] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := ⟨[(Size.ZERO, (u8IntTy, 0))]⟩ }

private abbrev optU64Var1 : Variant :=
  { ty := .Tuple [(⟨8⟩, u64Ty)] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := ⟨[(Size.ZERO, (u8IntTy, 1))]⟩ }

private abbrev optU64Ty : Ty :=
  .Enum ⟨[(0, optU64Var0), (1, optU64Var1)]⟩ u8IntTy
    (.Branch Size.ZERO u8IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩) ⟨16⟩ ⟨3⟩

private theorem optU64_uninit_to_var0 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace)
    (hal : (⟨3⟩ : Align).isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts_uninit X86_64 env p (.own 1) optU64Ty ⊢@{IProp GF}
      live_place_pts X86_64 env p (.own 1) (.Tuple []) optU64Var0.ty := by
  iintro Hun
  ihave Hc := live_place_pts_uninit_cast_ty env p (.own 1) optU64Ty optU64Var0.ty ⟨16⟩ ⟨3⟩ ⟨3⟩ rfl rfl hal $$ Hun
  unfold live_place_pts_uninit live_place_pts_raw
  icases Hc with ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
  have hsz16 : sz = ⟨16⟩ := by
    have h := hp.2.2.2.1; change some (LayoutStrategy.Sized ⟨16⟩ ⟨3⟩) = some (LayoutStrategy.Sized sz al) at h
    exact (LayoutStrategy.Sized.inj (Option.some.inj h)).1.symm
  have hlen16 : bs.length = 16 := by rw [hp.2.2.2.2.2.2, hsz16]; rfl
  have hdec : OptionT.run (optU64Var0.ty.decode X86_64 bs) = ITree.ret (some (.Tuple [])) := by
    have hne_len : (bs.len != ({ «end» := { raw := 16 }, align := { log2 := 3 }, packed_align := none } : TupleHeadLayout).headSizeAndAlign.fst.bytes) = false := by
      simp [SpecList.len, Size.bytes, hlen16]; rfl
    unfold optU64Var0 Ty.decode
    dsimp only
    simp [hne_len, Ty.decodeTupleFields]; rfl
  unfold live_place_pts live_place_pts_raw
  iexists bs
  isplitr; · ipureintro; exact hdec
  isplitl [Hsl]
  · iexists id, kind, ba, asz, aal, off, sz, al
    isplitr; · ipureintro; exact hp
    iframe Hi Hsl
  · unfold val_valid tuple_fields_valid; isplitr; · ipureintro; rfl
    dsimp only; itrivial

private def enumDiscrSmokeFn : Function :=
  { locals := SpecMap.mk [(bLn 0, u8Ty), (bLn 1, optU64Ty), (bLn 2, u8Ty)]
    args := [], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk [(bBn 0,
      { statements :=
          [.StorageLive (bLn 1),
           .SetDiscriminant (.Local (bLn 1)) 0,
           .StorageLive (bLn 2),
           .Assign (.Local (bLn 2)) (.GetDiscriminant (.Local (bLn 1))),
           .Assign (.Local (bLn 0)) (.Load (.Local (bLn 2))),
           .StorageDead (bLn 2),
           .StorageDead (bLn 1)]
        terminator := .Return, kind := .Regular })] }

theorem enum_discr_smoke_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost enumDiscrSmokeFn
      (fun args => iprop(⌜args = []⌝))
      (fun rv => iprop(⌜rv = .Int 0⌝)) := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some u8Ty = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨%hargs, Hret_fr, _, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | _ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 u8Ty ⟨1⟩ ⟨0⟩ ty_layout_u8_X86_64 $$ Hret_fr with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    have hlive : LiveLocals (bLn 1) fr_locals [(bLn 0, p0)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl; exact hloc0)
    dsimp only [callee_fr]
    have hwf_opt : optU64Ty.Wf X86_64 env.prog := by
      cbv
    live_storage_live_bounds hlive p1 id1 hprov1 hb1 Htok1 Hun1 at (bLn 1)
    have hal1_al : (⟨3⟩ : Align).isAligned (p1.widen none).thin_pointer.addr = true := hb1.2.1
    ihave ⟨Htok1, #Hinb1_raw⟩ := stackSlotTok_to_live_place_inbounds id1 .Stack p1.addr _ _ $$ Htok1
    have hp1_eq : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := rfl
    ihave #Hinb1 := (show live_place_inbounds X86_64 { ptr := ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } ⟨16⟩ ⊢@{IProp GF}
        live_place_inbounds X86_64 { ptr := p1.widen none, aligned := true } ⟨16⟩ from by rw [hp1_eq]) $$ Hinb1_raw
    ihave Hp1 := optU64_uninit_to_var0 env { ptr := p1.widen none, aligned := true } hal1_al $$ Hun1
    have haddr1_u : SpecInt.inBounds p1.addr .Unsigned (Target.ptrSize X86_64) = true :=
      live_place_inbounds_of_stack (T := X86_64) (p := { ptr := p1.widen none, aligned := true }) (sz := ⟨16⟩) hb1.1 hb1.2.2
    have hend1_u : SpecInt.inBounds (p1.addr + (⟨16⟩ : Size).bytes) .Unsigned (Target.ptrSize X86_64) = true := hb1.2.2
    live_set_discr hlive Hp1 Hinb1
    live_storage_live hlive p2 id2 hprov2 Htok2 Hun2 at (bLn 2)
    live_get_discr_uninit widePtrWf_X86_64 hlive Hun2 Hp1 Hinb1
    live_assign_load_uninit widePtrWf_X86_64 hlive Hun0 Hun2 Hp0
    live_storage_dead hlive Htok2 Hun2 at (bLn 2)
    live_storage_dead hlive Htok1 Hp1 at (bLn 1)
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0 HdstU Hcont
    isplitr
    · simp only [listSep]; iempintro
    · ipureintro; rfl

private def cellGetSmokeFn : Function :=
  { locals := SpecMap.mk [(bLn 0, u64Ty), (bLn 1, rawPtrTy .None)]
    args := [bLn 1], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk [(bBn 0,
      { statements := [.Assign (.Local (bLn 0)) (.Load (.Deref (.Load (.Local (bLn 1))) u64Ty))]
        terminator := .Return, kind := .Regular })] }

theorem cell_get_deref_raw_smoke_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [CellLibGS GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (pool : NaInvPoolName) (N : Namespace) {F : CoPset}
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (p : MrPlace) (γ : CellName) (q : Qp) (v : MrValue) (Pinv : MrValue → IProp GF)
    (hmask : ↑N ⊆ F) (hmeta : p.ptr.metadata = none)
    (haligned : (⟨3⟩ : Align).isAligned p.ptr.thin_pointer.addr = true) (hp_al : p.aligned = true) :
    ⊢@{IProp GF} live_fn_spec env TermPost cellGetSmokeFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, rawPtrTy .None)]⌝ ∗
        cellShr X86_64 pool N env p u64Ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F))
      (fun rv => iprop(⌜rv = v⌝ ∗
        cellShr X86_64 pool N env p u64Ty γ q Pinv ∗ cellVal γ.val v ∗ na_own pool F)) := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some u64Ty = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨⟨%hargs, Hc, Hcv, Hna⟩, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 u64Ty ⟨8⟩ ⟨3⟩ ty_layout_u64_X86_64 $$ Hret_fr with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr cellGetSmokeFn.args (bLn 1) [] rfl p1 []
      (.Ptr p.ptr, rawPtrTy .None) [] $$ Hargs_fr with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 1) p1 (.Ptr p.ptr) (rawPtrTy .None) (rawPtrTy .None) ⟨8⟩ ⟨3⟩
      rfl (ty_layout_ptr_X86_64 _ rfl) $$ Harg1 with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    have hlive : LiveLocals (bLn 2) fr_locals [(bLn 0, p0), (bLn 1, p1)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> first | exact hloc0 | exact hloc1)
    dsimp only [callee_fr]
    rcases p with ⟨p_ptr, p_al⟩
    dsimp only at hp_al; subst hp_al
    iapply (live_wp_cell_get_deref_raw_local_uninit widePtrWf_X86_64 pool N env TermPost tid _
      (callers ++ [caller_fr]) _ up _ (bLn 0) (bLn 1) (.Raw .None) u64Ty ⟨8⟩ ⟨3⟩ p0 p1 p_ptr (.own 1)
      γ q v Pinv hmask (ty_wf_rawThinPtr_X86_64 _) (ty_wf_u64_X86_64 _) ty_hasNoSafePtrs_u64 rfl hmeta
      ty_layout_u64_X86_64 haligned rfl rfl rfl rfl hloc0 rfl hloc1)
    inext; iframe Hun0 Hp1 Hc Hcv Hna
    iintro Hp0 Hp1' ⟨Hc', Hcv', Hna'⟩
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0 HdstU Hcont
    isplitl [Htok1 Hp1']
    · dsimp only [callee_fr]; simp only [listSep]; isplitl [Htok1 Hp1']
      · iapply (live_local_slot_res_of_pts env cellGetSmokeFn (bLn 1) p1 id1 ⟨8⟩ ⟨3⟩ (.Ptr p_ptr) (rawPtrTy .None) rfl (ty_layout_ptr_X86_64 _ rfl) hprov1); iframe Htok1 Hp1'
      · iempintro
    · isplitr; · ipureintro; rfl
      iframe Hc' Hcv' Hna'

private def arcDerefSmokeFn : Function :=
  { locals := SpecMap.mk [(bLn 0, u64Ty), (bLn 1, shrRefTy u64Pointee)]
    args := [bLn 1], ret := bLn 0, calling_convention := .Rust, implicit_writes := true, start := bBn 0
    blocks := SpecMap.mk [(bBn 0,
      { statements := [.Assign (.Local (bLn 0)) (.Load (.Deref (.Load (.Local (bLn 1))) u64Ty))]
        terminator := .Return, kind := .Regular })] }

theorem arc_deref_load_smoke_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout X86_64)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (Pinv : MrValue → IProp GF)
    (hdata : L.dataTy = u64Ty) (hmeta : (L.dataPlace ptr).ptr.metadata = none)
    (haligned : (⟨3⟩ : Align).isAligned (L.dataPlace ptr).ptr.thin_pointer.addr = true) :
    ⊢@{IProp GF} live_fn_spec env TermPost arcDerefSmokeFn
      (fun args => iprop(⌜args = [(.Ptr (L.dataPlace ptr).ptr, shrRefTy u64Pointee)]⌝ ∗
        arcHandle N env ptr L id cap γ q v Pinv ∗
        live_place_inbounds X86_64 (L.dataPlace ptr) ⟨8⟩))
      (fun rv => iprop(⌜rv = v⌝ ∗
        arcHandle N env ptr L id cap γ q v Pinv)) := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg
  intro fr_locals p0 arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 _hsorted callee_fr
  change some u64Ty = some callee_ret_ty at hret_ty; cases hret_ty
  iintro ⟨⟨%hargs, Ha, #Hinb⟩, Hret_fr, Hargs_fr, HdstU, Hcont⟩; subst hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · icases live_frame_ret_pts_unpack env callee_fr p0 u64Ty ⟨8⟩ ⟨3⟩ ty_layout_u64_X86_64 $$ Hret_fr with ⟨%id0, %⟨hloc0, hprov0, _, _⟩, Htok0, Hun0⟩
    icases live_frame_args_pts_cons env callee_fr arcDerefSmokeFn.args (bLn 1) [] rfl p1 []
      (.Ptr (L.dataPlace ptr).ptr, shrRefTy u64Pointee) [] $$ Hargs_fr with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr (bLn 1) p1 (.Ptr (L.dataPlace ptr).ptr) (shrRefTy u64Pointee) (shrRefTy u64Pointee) ⟨8⟩ ⟨3⟩
      rfl (ty_layout_ptr_X86_64 _ rfl) $$ Harg1 with ⟨%id1, %⟨hloc1, _, hprov1, _, _⟩, Htok1, Hp1⟩
    have hlive : LiveLocals (bLn 2) fr_locals [(bLn 0, p0), (bLn 1, p1)] :=
      LiveLocals.of_fn_entry hperm (by rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> first | exact hloc0 | exact hloc1)
    dsimp only [callee_fr]
    have hwf_d : L.dataTy.Wf X86_64 env.prog := by rw [hdata]; exact ty_wf_u64_X86_64 _
    have hno_d : L.dataTy.hasNoSafePtrs = true := by rw [hdata]; exact ty_hasNoSafePtrs_u64
    have hlay_d : L.dataTy.layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := by rw [hdata]; exact ty_layout_u64_X86_64
    have hstmt_d : arcDerefSmokeFn.blocks.get arcDerefSmokeFn.start = some _ := rfl
    iapply (live_wp_arc_deref_load_ref_local_uninit widePtrWf_X86_64 N env TermPost tid _
      (callers ++ [caller_fr]) _ up _ (bLn 0) (bLn 1) (.Ref .Immutable u64Pointee) u64Pointee ⟨8⟩ ⟨3⟩
      ptr L id cap γ q v Pinv p0 p1 (.own 1) (ty_wf_u64ShrRef_X86_64 _) hwf_d hno_d rfl hmeta
      (by rw [hmeta]; simp [GlobalEnv.computeAlign, u64Pointee, sizedPointee]; rfl)
      (by rw [hmeta]; simp [GlobalEnv.computeSize, u64Pointee, sizedPointee]; rfl)
      hlay_d haligned rfl rfl (by rw [hdata]; rfl) (by rw [hdata]; rfl) hloc0 rfl hloc1)
    inext
    isplitl [Hun0]; · rw [hdata]; iexact Hun0
    isplitl [Hp1]; · iexact Hp1
    isplitl [Ha]; · iexact Ha
    isplitr; · iexact Hinb
    iintro Hp0 Hp1' Ha' _
    ihave Hp0' := (show live_place_pts X86_64 env { ptr := p0.widen none, aligned := true } (.own 1) v L.dataTy ⊢@{IProp GF}
        live_place_pts X86_64 env { ptr := p0.widen none, aligned := true } (.own 1) v u64Ty from by rw [hdata]) $$ Hp0
    live_return_fn widePtrWf_X86_64 hlive Htok0 Hp0' HdstU Hcont
    isplitl [Htok1 Hp1']
    · dsimp only [callee_fr]; simp only [listSep]; isplitl [Htok1 Hp1']
      · iapply (live_local_slot_res_of_pts env arcDerefSmokeFn (bLn 1) p1 id1 ⟨8⟩ ⟨3⟩ (.Ptr (L.dataPlace ptr).ptr) (shrRefTy u64Pointee) rfl (ty_layout_ptr_X86_64 _ rfl) hprov1); iframe Htok1 Hp1'
      · iempintro
    · isplitr; · ipureintro; rfl
      iexact Ha'

end LiveTacticsBorrowsTests

end LLBC
