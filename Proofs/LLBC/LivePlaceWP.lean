/-
  Live Place Weakest-Precondition Liftings (`LLBC/LivePlaceWP.lean`).

  Companion WP-lifting module to `LLBC/LivePlaceAlgebra.lean`. Lifts MiniRust Iris's
  `place_pts` / `place_pts_uninit` / `place_pts_raw` / `alloc_alive` WP rules
  (`MiniRust.Iris.{LangWPBase,LangWP,ExprWP,EnumUnionWP,CallWP,CfgWP,AtomicWP}` and
  `LLBC.IrisExt.{StorageLiveReuse,DivergingCallWP,AtomicExtWP,VTableWP}`) to
  `LLBC.GhostState`'s proportional-`alloc_alive` predicates (`live_place_pts`,
  `live_place_pts_uninit`, `live_place_pts_raw`, `live_typed_slice_pts`, and `stackSlotTok`):

  - Section 1: Uniform ZST/non-ZST accessors & Memory/Statement WP Liftings
    (`Load`, `Store`/`Assign`, `Deinit`, `Validate`, `SetDiscriminant`, `GetDiscriminant`).
  - Section 2: Stack Allocation Lifecycle & Frame/Call Bridges
    (`StorageLive` fresh & reuse & `_any` & `_sorted`, `StorageDead`, `stackSlotTok`,
    `live_local_slot_res`, `live_frame_ret_pts`, `live_frame_args_pts`,
    `teardownLocalsLang`, `createFrameLang`, `evalCallLang`, `Return`, `Call`, `live_fn_spec`).
  - Section 3: Pointer Deref, `live_place_inbounds` Bridges, and Atomic WP Liftings.
-/
import Proofs.LLBC.LivePlaceAlgebra
import Proofs.LLBC.IrisExt.StorageLiveReuse
import Proofs.LLBC.IrisExt.DivergingCallWP
import Proofs.LLBC.IrisExt.AtomicExtWP
import Proofs.LLBC.IrisExt.VTableWP
import Proofs.MiniRust.Iris.ExprWP
import Proofs.MiniRust.Iris.EnumUnionWP
import Proofs.MiniRust.Iris.CallWP
import Proofs.MiniRust.Iris.CfgWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open LLBC.IrisExt

/-! ## Section 1: Uniform Accessors & Memory/Statement WP Liftings -/

section LivePlaceAccessors

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-- Extract layout/alignment pure facts from `live_place_pts_raw` without consuming it. -/
theorem live_place_pts_raw_extract_layout (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      ∃ sz al,
        ⌜ty.layout? T = some (.Sized sz al) ∧
          ty.layout T = .ret (.Sized sz al) ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.aligned = true ∧
          bs.length = sz.bytesNat⌝ ∗
        live_place_pts_raw T env p dq bs ty := by
  unfold live_place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
  iexists sz, al
  isplitr; · ipureintro; exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.1, hp.2.2.2.2.2.2⟩
  iexists id, kind, ba, asz, aal, off, sz, al
  isplitr; · ipureintro; exact hp
  iframe Hi Hsl

/-- Extract layout/alignment pure facts from `live_place_pts_uninit` without consuming it. -/
theorem live_place_pts_uninit_extract_layout (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (ty : Ty) :
    live_place_pts_uninit T env p dq ty ⊢@{IProp GF}
      ∃ sz al,
        ⌜ty.layout? T = some (.Sized sz al) ∧
          ty.layout T = .ret (.Sized sz al) ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.aligned = true⌝ ∗
        live_place_pts_uninit T env p dq ty := by
  unfold live_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  icases live_place_pts_raw_extract_layout env p dq bs ty $$ Hraw with
    ⟨%sz, %al, %hp, Hraw'⟩
  iexists sz, al
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  iexists bs; iexact Hraw'

/-- Extract layout/alignment pure facts from `live_place_pts` without consuming it. -/
theorem live_place_pts_extract_layout (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      ∃ sz al,
        ⌜ty.layout? T = some (.Sized sz al) ∧
          ty.layout T = .ret (.Sized sz al) ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.aligned = true⌝ ∗
        live_place_pts T env p dq v ty := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  icases live_place_pts_raw_extract_layout env p dq bs ty $$ Hraw with
    ⟨%sz, %al, %hp, Hraw'⟩
  iexists sz, al
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  iexists bs; isplitr; · ipureintro; exact hdec
  iframe Hraw' Hv

/-- Uniform ZST/non-ZST accessor splitting `live_place_pts_raw` into `place_pts_raw` plus a
    write-back wand for any byte list of matching length. -/
theorem live_place_pts_raw_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      place_pts_raw T env p dq bs ty ∗
      (∀ bs', ⌜bs'.length = bs.length⌝ -∗
        place_pts_raw T env p dq bs' ty -∗ live_place_pts_raw T env p dq bs' ty) := by
  iintro Hlive
  icases live_place_pts_raw_extract_layout env p dq bs ty $$ Hlive with
    ⟨%sz, %al, ⟨%hlay, _, _, _, _⟩, Hlive'⟩
  by_cases hz : sz.bytesNat = 0
  · isplitl [Hlive']
    · iapply (live_place_pts_raw_zst env p dq bs ty sz al hlay hz).mp; iexact Hlive'
    · iintro %bs' _ Hraw'
      iapply (live_place_pts_raw_zst env p dq bs' ty sz al hlay hz).mpr; iexact Hraw'
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    icases (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mp $$ Hlive' with
      ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
    isplitl [Hraw]; · iexact Hraw
    iintro %bs' _ Hraw'
    iapply (live_place_pts_raw_to_raw_and_alive env p dq bs' ty sz al hlay hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hraw' Hal

/-- Uniform ZST/non-ZST read accessor splitting `live_place_pts` into `place_pts` plus a closing wand. -/
theorem live_place_pts_acc_read (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      place_pts T env p dq v ty ∗
      (place_pts T env p dq v ty -∗ live_place_pts T env p dq v ty) := by
  iintro Hlive
  icases live_place_pts_extract_layout env p dq v ty $$ Hlive with
    ⟨%sz, %al, ⟨%hlay, _, _, _⟩, Hlive'⟩
  by_cases hz : sz.bytesNat = 0
  · isplitl [Hlive']
    · iapply (live_place_pts_zst env p dq v ty sz al hlay hz).mp; iexact Hlive'
    · iintro Hpts'
      iapply (live_place_pts_zst env p dq v ty sz al hlay hz).mpr; iexact Hpts'
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    icases live_place_pts_with_alive_acc env p dq v ty sz al hlay hpos $$ Hlive' with
      ⟨%id, %kind, %ba, %asz, %aal, _, _, Hpts, Hal, Hclose⟩
    isplitl [Hpts]; · iexact Hpts
    iintro Hpts'
    iapply Hclose $$ Hpts' Hal

/-- Uniform ZST/non-ZST write accessor splitting `live_place_pts` into `place_pts` plus closing wands
    either to `live_place_pts ... v' ty` or to `live_place_pts_uninit`. -/
theorem live_place_pts_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      place_pts T env p dq v ty ∗
      ((∀ v', place_pts T env p dq v' ty -∗ live_place_pts T env p dq v' ty) ∧
       (place_pts_uninit T env p dq ty -∗ live_place_pts_uninit T env p dq ty)) := by
  iintro Hlive
  icases live_place_pts_extract_layout env p dq v ty $$ Hlive with
    ⟨%sz, %al, ⟨%hlay, _, _, _⟩, Hlive'⟩
  by_cases hz : sz.bytesNat = 0
  · isplitl [Hlive']
    · iapply (live_place_pts_zst env p dq v ty sz al hlay hz).mp; iexact Hlive'
    · isplit
      · iintro %v' Hpts'
        iapply (live_place_pts_zst env p dq v' ty sz al hlay hz).mpr; iexact Hpts'
      · iintro Hun'
        iapply (live_place_pts_uninit_zst env p dq ty sz al hlay hz).mpr; iexact Hun'
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    icases live_place_pts_with_alive_acc_write env p dq v ty sz al hlay hpos $$ Hlive' with
      ⟨%id, %kind, %ba, %asz, %aal, _, _, Hpts, Hal, Hclose⟩
    isplitl [Hpts]; · iexact Hpts
    isplit
    · iintro %v' Hpts'
      ihave Hw := BI.and_elim_l $$ Hclose
      iapply Hw $$ %v' Hpts' Hal
    · iintro Hun'
      ihave Hw := BI.and_elim_r $$ Hclose
      iapply Hw $$ Hun' Hal

/-- Uniform ZST/non-ZST write accessor splitting `live_place_pts_uninit` into `place_pts_uninit`
    plus closing wands either to `live_place_pts ... v' ty` or to `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (ty : Ty) :
    live_place_pts_uninit T env p dq ty ⊢@{IProp GF}
      place_pts_uninit T env p dq ty ∗
      ((∀ v', place_pts T env p dq v' ty -∗ live_place_pts T env p dq v' ty) ∧
       (place_pts_uninit T env p dq ty -∗ live_place_pts_uninit T env p dq ty)) := by
  iintro Hlive
  icases live_place_pts_uninit_extract_layout env p dq ty $$ Hlive with
    ⟨%sz, %al, ⟨%hlay, _, _, _⟩, Hlive'⟩
  by_cases hz : sz.bytesNat = 0
  · isplitl [Hlive']
    · iapply (live_place_pts_uninit_zst env p dq ty sz al hlay hz).mp; iexact Hlive'
    · isplit
      · iintro %v' Hpts'
        iapply (live_place_pts_zst env p dq v' ty sz al hlay hz).mpr; iexact Hpts'
      · iintro Hun'
        iapply (live_place_pts_uninit_zst env p dq ty sz al hlay hz).mpr; iexact Hun'
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    icases live_place_pts_uninit_with_alive_acc env p dq ty sz al hlay hpos $$ Hlive' with
      ⟨%id, %kind, %ba, %asz, %aal, _, _, Hun, Hal, Hclose⟩
    isplitl [Hun]; · iexact Hun
    isplit
    · iintro %v' Hpts'
      ihave Hw := BI.and_elim_l $$ Hclose
      iapply Hw $$ %v' Hpts' Hal
    · iintro Hun'
      ihave Hw := BI.and_elim_r $$ Hclose
      iapply Hw $$ Hun' Hal

end LivePlaceAccessors

section MemoryAndStmtWP

/-! ### 1.1 Load WP Liftings -/

/-- Typed memory load WP rule lifted to `live_place_pts` for arbitrary `dq : DFrac`,
    threading a dereferenceability side condition `D`. -/
theorem iwp_placeLoad_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty) (D : IProp GF)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    live_place_pts T env p dq v ty ∗ D ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ live_place_pts T env p dq v ty ∗ D }} := by
  iintro ⟨Hlive, HD⟩
  icases live_place_pts_acc_read env p dq v ty $$ Hlive with ⟨Hp, Hclose⟩
  ihave Hwp := iwp_placeLoad SpawnOblig TermPost tid env p dq v ty D hwf hDeref $$ [Hp HD]
  · iframe Hp HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hp', HD'⟩
  isplitr; · ipureintro; exact hres
  isplitl [Hp' Hclose]
  · iapply Hclose $$ Hp'
  · iexact HD'

/-- Alias for `iwp_placeLoad_live`. -/
abbrev iwp_load_live := @iwp_placeLoad_live

/-- Convenience `iwp_placeLoad_live` for types with `ty.hasNoSafePtrs = true`. -/
theorem iwp_placeLoad_noSafePtrs_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    live_place_pts T env p dq v ty ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ live_place_pts T env p dq v ty }} := by
  iintro Hlive
  icases live_place_pts_acc_read env p dq v ty $$ Hlive with ⟨Hp, Hclose⟩
  ihave Hwp := iwp_placeLoad_noSafePtrs SpawnOblig TermPost tid env p dq v ty hwf hno $$ Hp
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hp'⟩
  isplitr; · ipureintro; exact hres
  iapply Hclose $$ Hp'

/-- Alias for `iwp_placeLoad_noSafePtrs_live`. -/
abbrev iwp_load_noSafePtrs_live := @iwp_placeLoad_noSafePtrs_live

/-- `typedLoadLang` WP rule lifted to `live_place_pts`. -/
theorem iwp_typedLoadLang_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align) (dq : DFrac)
    (v : MrValue) (ty : Ty) (D : IProp GF)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D ⊢
      WPi (embedLangStep tid (env.typedLoadLang ptr ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D }} := by
  iintro ⟨Hlive, HD⟩
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq v ty $$ Hlive with
    ⟨Hp, Hclose⟩
  ihave Hwp := iwp_typedLoadLang SpawnOblig TermPost tid env ptr al dq v ty D hal hwf hDeref $$ [Hp HD]
  · iframe Hp HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hp', HD'⟩
  isplitr; · ipureintro; exact hres
  isplitl [Hp' Hclose]
  · iapply Hclose $$ Hp'
  · iexact HD'

/-- Convenience `iwp_typedLoadLang_live` for types with `ty.hasNoSafePtrs = true`. -/
theorem iwp_typedLoadLang_noSafePtrs_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align) (dq : DFrac)
    (v : MrValue) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢
      WPi (embedLangStep tid (env.typedLoadLang ptr ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty }} := by
  iintro Hlive
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq v ty $$ Hlive with
    ⟨Hp, Hclose⟩
  ihave Hwp := iwp_typedLoadLang_noSafePtrs SpawnOblig TermPost tid env ptr al dq v ty hal hwf hno $$ Hp
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hp'⟩
  isplitr; · ipureintro; exact hres
  iapply Hclose $$ Hp'

/-- `ValueExpr.Load` WP rule lifted to `live_place_pts`. -/
theorem iwp_evalValue_load_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (source : PlaceExpr)
    (Φ : (MrValue × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env source).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ dq v D,
        ⌜ty.Wf T env.prog ∧
          (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
            langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        live_place_pts T env p dq v ty ∗ D ∗
        (live_place_pts T env p dq v ty ∗ D -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.Load source)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalValue_load SpawnOblig TermPost tid self env source Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%dq, %v, %D, %hp, Hlive, HD, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases live_place_pts_acc_read env p dq v ty $$ Hlive with ⟨Hpts, Hclose⟩
  iexists dq, v, D
  isplitr; · ipureintro; exact hp
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hpts', HD'⟩
  iapply Hwand
  isplitl [Hpts' Hclose]
  · iapply Hclose $$ Hpts'
  · iexact HD'

/-- Convenience `iwp_evalValue_load_live` for types with `ty.hasNoSafePtrs = true`. -/
theorem iwp_evalValue_load_noSafePtrs_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (source : PlaceExpr)
    (Φ : (MrValue × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env source).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ dq v, ⌜ty.Wf T env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
        live_place_pts T env p dq v ty ∗
        (live_place_pts T env p dq v ty -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.Load source)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalValue_load_noSafePtrs SpawnOblig TermPost tid self env source Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%dq, %v, %hp, Hlive, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases live_place_pts_acc_read env p dq v ty $$ Hlive with ⟨Hpts, Hclose⟩
  iexists dq, v
  isplitr; · ipureintro; exact hp
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hwand
  iapply Hclose $$ Hpts'

/-- Direct `ValueExpr.Load (.Local name)` WP rule lifted to `live_place_pts`. -/
theorem iwp_evalValue_load_local_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (name : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue) (D : IProp GF)
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Load (.Local name))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((v, ty), self)⌝ ∗
          live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D }} := by
  iintro ⟨Hlive, HD⟩
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq v ty $$ Hlive with
    ⟨Hpts, Hclose⟩
  ihave Hwp := iwp_evalValue_load_local SpawnOblig TermPost tid self env frame name ty ptr dq v D
    hcur hfty hget hwf hDeref $$ [Hpts HD]
  · iframe Hpts HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hpts', HD'⟩
  isplitr; · ipureintro; exact hres
  isplitl [Hpts' Hclose]
  · iapply Hclose $$ Hpts'
  · iexact HD'

/-- Direct `ValueExpr.Load (.Local name)` WP rule lifted to `live_place_pts` for `hasNoSafePtrs = true`. -/
theorem iwp_evalValue_load_local_noSafePtrs_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (name : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Load (.Local name))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((v, ty), self)⌝ ∗
          live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty }} := by
  iintro Hlive
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq v ty $$ Hlive with
    ⟨Hpts, Hclose⟩
  ihave Hwp := iwp_evalValue_load_local_noSafePtrs SpawnOblig TermPost tid self env frame name ty ptr dq v
    hcur hfty hget hwf hno $$ Hpts
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hpts'⟩
  isplitr; · ipureintro; exact hres
  iapply Hclose $$ Hpts'

/-! ### 1.2 Store & Assign WP Liftings -/

/-- Raw memory store WP rule lifted to `live_place_pts_raw` with explicit encoding `new_bs`. -/
theorem iwp_placeStore_raw_enc_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (old_bs new_bs : SpecList ByteVal) (v : MrValue) (ty : Ty)
    (hwf : ty.Wf T env.prog) (henc : Ty.encode T ty v = .ret new_bs) :
    val_valid T env v ty ∗ live_place_pts_raw T env p (.own 1) old_bs ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(live_place_pts_raw T env p (.own 1) new_bs ty ∗ val_valid T env v ty) }} := by
  iintro ⟨Hv, Hlive⟩
  icases live_place_pts_raw_extract_layout env p (.own 1) old_bs ty $$ Hlive with
    ⟨%sz, %al, ⟨%hlay, _, _, _, %hold_len⟩, Hlive'⟩
  have hnew_len : new_bs.length = old_bs.length :=
    (Ty.encode_length env.prog ty v new_bs sz al hwf hlay ((runPanic_eq_ok_iff _ _).mpr henc)).trans
      hold_len.symm
  icases live_place_pts_raw_acc_write env p (.own 1) old_bs ty $$ Hlive' with ⟨Hraw, Hclose⟩
  ihave Hwp := iwp_placeStore_raw_enc SpawnOblig TermPost tid env p old_bs new_bs v ty hwf henc $$ [Hv Hraw]
  · iframe Hv Hraw
  iapply wpi_wand $$ Hwp
  iintro %u ⟨Hraw', Hv'⟩; cases u
  isplitl [Hraw' Hclose]
  · iapply Hclose $$ %new_bs %hnew_len Hraw'
  · iexact Hv'

/-- Raw memory store WP rule lifted from `live_place_pts_raw` to `live_place_pts`. -/
theorem iwp_placeStore_raw_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (old_bs : SpecList ByteVal) (v : MrValue) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ live_place_pts_raw T env p (.own 1) old_bs ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts T env p (.own 1) v ty }} := by
  iintro ⟨Hv, Hlive⟩
  icases (val_valid_imp_ValueValid T env v ty) $$ Hv with ⟨%hvv, Hv'⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty v hwf hvv
  ihave Hwp := iwp_placeStore_raw_enc_live SpawnOblig TermPost tid env p old_bs new_bs v ty hwf henc $$ [Hv' Hlive]
  · iframe Hv' Hlive
  iapply wpi_wand $$ Hwp
  iintro %u ⟨Hraw', Hv''⟩; cases u
  iapply live_place_pts_of_encode env p (.own 1) v new_bs ty hwf henc $$ Hraw' Hv''

/-- Typed memory store WP rule lifted from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_placeStore_uninit_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (v : MrValue) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ live_place_pts_uninit T env p (.own 1) ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts T env p (.own 1) v ty }} := by
  iintro ⟨Hv, Hlive⟩
  icases live_place_pts_uninit_acc_write env p (.own 1) ty $$ Hlive with ⟨Hun, Hclose⟩
  ihave Hwp := iwp_placeStore_uninit hwide SpawnOblig TermPost tid env p v ty hwf $$ [Hv Hun]
  · iframe Hv Hun
  iapply wpi_wand $$ Hwp
  iintro %u Hp'; cases u
  ihave Hw := BI.and_elim_l $$ Hclose
  iapply Hw $$ %v Hp'

/-- Alias for `iwp_placeStore_uninit_live`. -/
abbrev iwp_store_uninit_live := @iwp_placeStore_uninit_live

/-- Typed memory store WP rule overwriting an existing `live_place_pts`. -/
theorem iwp_placeStore_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (v_old v : MrValue) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ live_place_pts T env p (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts T env p (.own 1) v ty }} := by
  iintro ⟨Hv, Hlive⟩
  iapply (iwp_placeStore_uninit_live hwide SpawnOblig TermPost tid env p v ty hwf)
  isplitl [Hv]; · iexact Hv
  iapply live_place_pts_to_uninit env p (.own 1) v_old ty $$ Hlive

/-- Alias for `iwp_placeStore_live`. -/
abbrev iwp_store_live := @iwp_placeStore_live

/-- Typed memory store WP returning both `live_place_pts` and a duplicate `val_valid` token. -/
theorem iwp_placeStore_valid_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (v_old v : MrValue) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ live_place_pts T env p (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(live_place_pts T env p (.own 1) v ty ∗ val_valid T env v ty) }} := by
  iintro ⟨#Hv, Hlive⟩
  ihave Hwp := iwp_placeStore_live hwide SpawnOblig TermPost tid env p v_old v ty hwf $$ [Hlive]
  · isplitr; · iexact Hv
    iexact Hlive
  iapply wpi_wand $$ Hwp
  iintro %u Hlive'; cases u
  iframe Hlive' Hv

/-- `typedStoreLang` WP rule lifted from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_typedStoreLang_uninit_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align)
    (v : MrValue) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (env.typedStoreLang ptr v ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty }} := by
  iintro ⟨Hv, Hlive⟩
  icases live_place_pts_uninit_acc_write env { ptr := ptr.widen none, aligned := true } (.own 1) ty $$
    Hlive with ⟨Hun, Hclose⟩
  ihave Hwp := iwp_typedStoreLang_uninit hwide SpawnOblig TermPost tid env ptr al v ty hal hwf $$ [Hv Hun]
  · iframe Hv Hun
  iapply wpi_wand $$ Hwp
  iintro %u Hp'; cases u
  ihave Hw := BI.and_elim_l $$ Hclose
  iapply Hw $$ %v Hp'

/-- `typedStoreLang` WP rule overwriting an existing `live_place_pts`. -/
theorem iwp_typedStoreLang_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align)
    (v_old v : MrValue) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (env.typedStoreLang ptr v ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty }} := by
  iintro ⟨Hv, Hlive⟩
  iapply (iwp_typedStoreLang_uninit_live hwide SpawnOblig TermPost tid env ptr al v ty hal hwf)
  isplitl [Hv]; · iexact Hv
  iapply live_place_pts_to_uninit env _ (.own 1) v_old ty $$ Hlive

/-- `Statement.Assign` WP rule lifted from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_evalStatement_assign_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env dst).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty_dst), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env src).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun ((v, ty_src), th2) =>
            iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T env.prog⌝ ∗
              live_place_pts_uninit T env p (.own 1) ty_dst ∗ val_valid T env v ty_dst ∗
              (live_place_pts T env p (.own 1) v ty_dst -∗ Φ th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Assign dst src)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalStatement_assign SpawnOblig TermPost tid self env dst src Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hsrc
  rcases res1 with ⟨⟨p, ty_dst⟩, th1⟩
  iapply wpi_wand $$ Hsrc
  iintro %res2 ⟨%hp, Hlive, Hv, Hwand⟩
  rcases res2 with ⟨⟨v, ty_src⟩, th2⟩
  icases live_place_pts_uninit_acc_write env p (.own 1) ty_dst $$ Hlive with ⟨Hun, Hclose⟩
  isplitr; · ipureintro; exact hp
  isplitl [Hun]; · iexact Hun
  isplitl [Hv]; · iexact Hv
  iintro Hp'
  iapply Hwand
  ihave Hw := BI.and_elim_l $$ Hclose
  iapply Hw $$ %v Hp'

/-- `Statement.Assign` WP rule overwriting an existing `live_place_pts`. -/
theorem iwp_evalStatement_assign_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env dst).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty_dst), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env src).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun ((v, ty_src), th2) => ∃ v_old,
            iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T env.prog⌝ ∗
              live_place_pts T env p (.own 1) v_old ty_dst ∗ val_valid T env v ty_dst ∗
              (live_place_pts T env p (.own 1) v ty_dst -∗ Φ th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Assign dst src)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalStatement_assign_uninit_live SpawnOblig TermPost tid self env dst src Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hsrc
  rcases res1 with ⟨⟨p, ty_dst⟩, th1⟩
  iapply wpi_wand $$ Hsrc
  iintro %res2 ⟨%v_old, %hp, Hlive, Hv, Hwand⟩
  isplitr; · ipureintro; exact hp
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit env p (.own 1) v_old ty_dst $$ Hlive
  isplitl [Hv]; · iexact Hv
  iexact Hwand

/-! ### 1.3 Deinit WP Liftings -/

/-- `deinitLang` WP rule lifted to `live_place_pts_uninit`. -/
theorem iwp_deinitLang_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (ty : Ty) (sz : Size) (al : Align)
    (hal : al.isAligned p.ptr.thin_pointer.addr = true)
    (hlaysz : ∃ align, ty.layout? T = some (.Sized sz align)) :
    live_place_pts_uninit T env p (.own 1) ty ⊢
      WPi (embedLangStep tid (deinitLang (M := BasicMem T) p.ptr.thin_pointer sz al).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts_uninit T env p (.own 1) ty }} := by
  iintro Hlive
  icases live_place_pts_uninit_acc_write env p (.own 1) ty $$ Hlive with ⟨Hun, Hclose⟩
  ihave Hwp := iwp_deinitLang SpawnOblig TermPost tid env p ty sz al hal hlaysz $$ Hun
  iapply wpi_wand $$ Hwp
  iintro %u Hun'; cases u
  ihave Hw := BI.and_elim_r $$ Hclose
  iapply Hw $$ Hun'

/-- `Statement.Deinit` WP rule lifted to `live_place_pts_uninit`. -/
theorem iwp_evalStatement_deinit_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env place).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) =>
        iprop(live_place_pts_uninit T env p (.own 1) ty ∗
          (live_place_pts_uninit T env p (.own 1) ty -∗ Φ th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Deinit place)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalStatement_deinit SpawnOblig TermPost tid self env place Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨Hlive, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases live_place_pts_uninit_acc_write env p (.own 1) ty $$ Hlive with ⟨Hun, Hclose⟩
  isplitl [Hun]; · iexact Hun
  iintro Hun'
  iapply Hwand
  ihave Hw := BI.and_elim_r $$ Hclose
  iapply Hw $$ Hun'

/-- `Statement.Deinit` WP rule deinitializing an initialized `live_place_pts` to `live_place_pts_uninit`. -/
theorem iwp_evalStatement_deinit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env place).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => ∃ v,
        iprop(live_place_pts T env p (.own 1) v ty ∗
          (live_place_pts_uninit T env p (.own 1) ty -∗ Φ th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Deinit place)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalStatement_deinit_uninit_live SpawnOblig TermPost tid self env place Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%v, Hlive, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit env p (.own 1) v ty $$ Hlive
  iexact Hwand

/-! ### 1.4 Validate WP Lifting -/

/-- `Statement.Validate` WP rule lifted to `live_place_pts`. -/
theorem iwp_evalStatement_validate_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr) (fn_entry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env place).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) =>
        iprop(∃ (v : MrValue) (D : IProp GF),
          ⌜ty.Wf T env.prog ∧ Target.WidePtrWf T ∧
            (∃ init frame, th1.stack = init ++ [frame]) ∧
            (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          live_place_pts T env p (.own 1) v ty ∗ D ∗
          (live_place_pts T env p (.own 1) v ty ∗ D -∗ Φ th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Validate place fn_entry)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalStatement_validate SpawnOblig TermPost tid self env place fn_entry Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%v, %D, %hp, Hlive, HD, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases live_place_pts_acc_write env p (.own 1) v ty $$ Hlive with ⟨Hpts, Hclose⟩
  iexists v, D
  isplitr; · ipureintro; exact hp
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hpts', HD'⟩
  iapply Hwand
  isplitl [Hpts' Hclose]
  · ihave Hw := BI.and_elim_l $$ Hclose
    iapply Hw $$ %v Hpts'
  · iexact HD'

/-! ### 1.5 Enum SetDiscriminant & GetDiscriminant WP Liftings -/

/-- `Statement.SetDiscriminant` WP rule lifted to `live_place_pts`:
    consumes `live_place_pts T env p (.own 1) data var.ty` together with persistent
    `live_place_inbounds T p size` (providing `ptr_inbounds_alive` without extra `alloc_alive`!),
    writes the variant's tagger bytes, and produces
    `live_place_pts T env p (.own 1) (.Variant value data) (.Enum variants discr_ty disc size align)`. -/
theorem iwp_evalStatement_setDiscriminant_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (value : Int)
    (Φ : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hdst : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env dst).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align var data,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          variants.get value = some var ∧
          align.isAligned p.ptr.thin_pointer.addr = true ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        live_place_pts T env p (.own 1) data var.ty ∗
        live_place_inbounds T p size ∗
        (live_place_pts T env p (.own 1) (.Variant value data) ty -∗ Φ th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.SetDiscriminant dst value)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalStatement_setDiscriminant_place SpawnOblig TermPost tid self env dst value Φ P)
  iintro HP
  ihave H1 := hdst $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%variants, %discr_ty, %disc, %size, %align, %var, %data,
    ⟨%hty, %hwf, %hget, %hal, %hinb_sz, %hinb_base, %hinb_end⟩, Hdata, #Hinb, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  subst hty
  let enumTy := Ty.Enum variants discr_ty disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants discr_ty disc size align hwf value var hget
  by_cases hz : size.bytesNat = 0
  · have hze : size.bytes = 0 := by simp [Size.bytes]; exact hz
    ihave Hdata_pts := (live_place_pts_zst env p (.own 1) data var.ty size var_al hvlay hz).mp $$ Hdata
    iexists variants, discr_ty, disc, size, align, var, data, .discard
    isplitr; · ipureintro; exact ⟨rfl, hwf, hget, hal, hinb_sz, hinb_base, hinb_end⟩
    isplitl [Hdata_pts]; · iexact Hdata_pts
    isplitr
    · unfold ptr_inbounds_alive; simp only [hze, ↓reduceIte]; itrivial
    · iintro Henum _
      iapply Hwand
      iapply (live_place_pts_zst env p (.own 1) (.Variant value data) enumTy size align hlay_e hz).mpr
      iexact Henum
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : size.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hgt0 : size.bytes > 0 := by change (size.raw : Int) > 0; simp [Size.bytesNat] at hpos; omega
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) p size =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + size.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer size.bytes dq' : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - base_addr ∧
            (p.ptr.thin_pointer.addr - base_addr) + (size.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_alive (T := T) id kind alloc_sz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hne, hgt0, ↓reduceIte]
    have hinb_ent : live_place_inbounds (T := T) (GF := GF) p size ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + size.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      rw [hinb_eq]
    icases hinb_ent $$ Hinb with ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩
    icases live_place_pts_with_alive_acc env p (.own 1) data var.ty size var_al hvlay hpos $$ Hdata with
      ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hinfo, Hdata_pts, Hal, _⟩
    have hid : id = id0 := by rw [hprov0] at hprov; cases hprov; rfl
    rcases hid with rfl
    ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    let dq_al := scaleDFrac (.own 1) (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))
    iexists variants, discr_ty, disc, size, align, var, data, dq_al
    isplitr; · ipureintro; exact ⟨rfl, hwf, hget, hal, hinb_sz, hinb_base, hinb_end⟩
    isplitl [Hdata_pts]; · iexact Hdata_pts
    isplitl [Hal]
    · rw [hpi_eq dq_al]
      have hlen_nat : (size.bytes.natAbs : Int) = size.bytes := by simp [Size.bytes]
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; refine ⟨hprov0, hge0, ?_⟩; rw [hlen_nat]; exact hle0
      iframe Hinfo0 Hal
    · rw [hpi_eq dq_al]
      iintro Henum ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by rw [hprov'] at hprov; cases hprov; rfl
      rcases hid' with rfl
      ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      iapply Hwand
      iapply (live_place_pts_to_raw_and_alive env p (.own 1) (.Variant value data) enumTy size align hlay_e hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      iframe Hinfo0 Henum Hal'

/-- `ValueExpr.GetDiscriminant` WP rule lifted to `live_place_pts` using `live_place_inbounds`
    (consuming no extra `alloc_alive` resources). -/
theorem iwp_evalValue_getDiscriminant_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (placeExpr : PlaceExpr)
    (Φ : (MrValue × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env placeExpr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align dq d data,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        live_place_pts T env p dq (.Variant d data) ty ∗
        live_place_inbounds T p size ∗
        (live_place_pts T env p dq (.Variant d data) ty -∗ Φ ((.Int d, .Int discr_ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.GetDiscriminant placeExpr)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalValue_getDiscriminant SpawnOblig TermPost tid self env placeExpr Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%variants, %discr_ty, %disc, %size, %align, %dq, %d, %data,
    ⟨%hty, %hwf, %hinb_sz, %hinb_base, %hinb_end⟩, Hlive, Hinb, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  subst hty
  have hlay_e : (Ty.Enum variants discr_ty disc size align).layout? T = some (.Sized size align) := rfl
  icases live_place_pts_to_ptr_inbounds_acc env p dq (.Variant d data)
      (.Enum variants discr_ty disc size align) size align hlay_e $$ [Hlive Hinb] with
    ⟨%dq_alive, Hpts, Hal, Hclose⟩
  · iframe Hlive Hinb
  iexists variants, discr_ty, disc, size, align, dq, dq_alive, d, data
  isplitr; · ipureintro; exact ⟨rfl, hwf, hinb_sz, hinb_base, hinb_end⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hal]; · iexact Hal
  iintro Hpts' Hal'
  iapply Hwand
  iapply Hclose $$ Hpts' Hal'

end MemoryAndStmtWP

/-! ## Section 2: Stack Allocation Lifecycle & Frame / Call WP Liftings -/

section StackAllocationAndCallWP

/-! ### 2.1 `stackSlotTok` & `StorageLive` / `StorageDead` -/

/-- Extract the persistent `alloc_info` from `stackSlotTok` while retaining `stackSlotTok`. -/
theorem stackSlotTok_extract_info {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align) :
    stackSlotTok T id kind ba sz al ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗ alloc_info (T := T) id kind ba sz al := by
  unfold stackSlotTok
  iintro ⟨#Hinfo, Hal⟩
  isplitl [Hal]
  · isplitr; · iexact Hinfo
    iexact Hal
  · iexact Hinfo

private theorem alloc_slice_pts_zero_eq {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (dq : DFrac) (bs : SpecList ByteVal) :
    alloc_slice_pts (T := T) (GF := GF) id ⟨0⟩ dq bs =
      alloc_slice_pts (T := T) id Size.ZERO dq bs := rfl

private theorem live_listSep_mono {GF : BundledGFunctors} {α : Type}
    (P Q : α → IProp GF) (h : ∀ x, P x ⊢ Q x) :
    ∀ (l : List α), listSep P l ⊢ listSep Q l
  | [] => .rfl
  | x :: xs => sep_mono (h x) (live_listSep_mono P Q h xs)

private theorem place_widen_none_eq (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId)
    (hprov : ptr.provenance = some (id, ())) :
    ({ ptr := ptr.widen none, aligned := true } : MrPlace) =
      ⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ := by
  rcases ptr with ⟨addr, prov⟩
  simp only [ThinPointer.widen] at hprov ⊢
  subst hprov; rfl

private theorem live_place_pts_uninit_of_whole_alloc_ptr {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (sz : Size) (al : Align)
    (bs : SpecList ByteVal) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized sz al))
    (hlen : bs.length = sz.bytesNat)
    (hal : al.isAligned ptr.addr = true) :
    alloc_info (T := T) id kind ptr.addr sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs ⊢@{IProp GF}
      stackSlotTok T id kind ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty := by
  rw [place_widen_none_eq ptr id hprov]
  exact live_place_pts_uninit_of_whole_alloc env id kind ptr.addr sz al bs ty hlay hlen hal

private theorem live_place_pts_uninit_to_whole_alloc_ptr {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (sz : Size) (al : Align)
    (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    stackSlotTok T id kind ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      ∃ bs : SpecList ByteVal,
        ⌜bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id kind ptr.addr sz al ∗
        alloc_alive (T := T) id kind sz (.own 1) ∗
        alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  rw [place_widen_none_eq ptr id hprov]
  exact live_place_pts_uninit_to_whole_alloc env id kind ptr.addr sz al ty hlay

/-- Derive persistent `live_place_inbounds` for the base place of a `stackSlotTok`. -/
theorem stackSlotTok_to_live_place_inbounds {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align) :
    stackSlotTok T id kind ba sz al ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗
        live_place_inbounds T
          { ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
            aligned := true } sz := by
  iintro Htok
  icases stackSlotTok_extract_info id kind ba sz al $$ Htok with ⟨Htok', #Hinfo⟩
  isplitl [Htok']; · iexact Htok'
  dsimp only [ThinPointer.widen]
  iapply live_place_inbounds_of_whole_alloc
  iexact Hinfo

/-- Fresh `Statement.StorageLive` WP rule (`frame.locals.remove loc = (none, locals')`),
    producing `stackSlotTok ∗ live_place_pts_uninit` uniformly for `sz = 0` and `sz > 0`. -/
theorem iwp_evalStatement_storageLive_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          stackSlotTok T id .Stack addr size align ∗
          live_place_pts_uninit T env
            { ptr := ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty }} := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro Hemp
  ihave Hsl := iwp_evalStatement_storageLive SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty size align locals' hstack hfty hlay hrem hsz $$ Hemp
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, Hinfo, Halive, Hslice⟩
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  dsimp only [ThinPointer.widen]
  iapply (live_place_pts_uninit_of_whole_alloc env id .Stack addr size align
    (List.replicate size.bytesNat .Uninit) ty hlay_opt List.length_replicate hal)
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  rw [alloc_slice_pts_zero_eq]; iexact Hslice

/-- Reuse `Statement.StorageLive` WP rule (`frame.locals.get loc = some old_ptr`)
    lifted to `stackSlotTok ∗ live_place_pts_uninit`, working uniformly for ZSTs and non-ZSTs. -/
theorem iwp_evalStatement_storageLive_reuse_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro ⟨Htok, Huninit⟩
  icases live_place_pts_uninit_to_whole_alloc_ptr env old_ptr old_id .Stack sz al ty hprov hlay_opt $$
    [Htok Huninit] with ⟨%old_bs, %hlen, Hinfo, Halive, Hslice⟩
  · iframe Htok Huninit
  ihave Hraw := LLBC.IrisExt.iwp_evalStatement_storageLive_reuse_raw SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id old_bs
    hstack hfty hlay_opt hwf hloc hprov hlen $$ [Hinfo Halive Hslice]
  · iframe Hinfo Halive Hslice
  iapply wpi_wand $$ Hraw
  iintro %th ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hth⟩, #Hni, Hal, Hraw_new⟩
  iexists new_id, new_ptr
  isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, hth⟩
  unfold place_pts_raw
  icases Hraw_new with ⟨%nid', %nkind', %nba', %nasz', %naal', %noff', %nsz', %nal',
    ⟨_, %hnprov', %hnoff', %hnlay', _, _, %hnlen'⟩, #Hni', Hnsl⟩
  have hnid : nid' = new_id := by
    simp only [ThinPointer.widen] at hnp hnprov'
    rw [hnp] at hnprov'; cases hnprov'; rfl
  subst nid'
  ihave %heq := alloc_info_agree (T := T) new_id .Stack nkind' new_ptr.addr nba' sz nasz' al naal' $$
    Hni Hni'
  obtain ⟨_, rfl, _, _⟩ := heq
  have hoff0 : noff' = Size.ZERO := by
    cases noff' with | mk ob =>
    congr 1
    have hob : (ob : Int) = 0 := by simpa [Size.bytes, ThinPointer.widen] using hnoff'
    exact Int.ofNat.inj hob
  subst hoff0
  have hnsz : nsz' = sz := by rw [hlay_opt] at hnlay'; cases hnlay'; rfl
  subst nsz'
  have hlen_rep : (List.replicate sz.bytesNat (.Uninit : ByteVal)).length = sz.bytesNat :=
    List.length_replicate
  iapply (live_place_pts_uninit_of_whole_alloc_ptr env new_ptr new_id .Stack sz al
    (List.replicate sz.bytesNat (.Uninit : ByteVal)) ty hnp hlay_opt hlen_rep hal)
  isplitr; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iexact Hnsl

/-- Reuse `Statement.StorageLive` WP rule consuming initialized `stackSlotTok ∗ live_place_pts`. -/
theorem iwp_evalStatement_storageLive_reuse_pts_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts T env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro ⟨Htok, Hpts⟩
  iapply (iwp_evalStatement_storageLive_reuse_uninit_live SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id hstack hfty hlay_opt hwf hloc hprov)
  isplitl [Htok]; · iexact Htok
  iapply live_place_pts_to_uninit env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty $$ Hpts

/-- Unified `Statement.StorageLive loc` WP rule handling both dead (`none`) and live (`some old_ptr`)
    locals uniformly over `stackSlotTok ∗ live_place_pts_uninit` (for both ZSTs and non-ZSTs). -/
theorem iwp_evalStatement_storageLive_any_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) :
    (match frame.locals.get loc with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  cases hget : frame.locals.get loc with
  | none =>
    dsimp only
    have hidx : frame.func.locals.indexAtM loc = .ret ty := by
      dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
    have hsz : Target.validSize T sz = true :=
      LLBC.IrisExt.ty_wf_layout_sized_validSize T env.prog ty sz al hwf hlay_opt
    have hrem : frame.locals.remove loc = (none, frame.locals) :=
      LLBC.IrisExt.specMap_remove_none_of_get_none frame.locals loc hget
    have hrem2 : (frame.locals.remove loc).2 = frame.locals := by rw [hrem]
    iintro Hemp
    ihave Hsl := iwp_evalStatement_storageLive_live SpawnOblig TermPost tid (Ms := Ms)
      self env init frame loc ty sz al frame.locals hstack hidx hlay_opt hrem hsz $$ Hemp
    iapply wpi_wand $$ Hsl
    iintro %th ⟨%new_id, %new_addr, ⟨%hgt, %hal, %hinb, %hth⟩, Htok, Huninit⟩
    let new_ptr : ThinPointer (BasicProvenance Unit) :=
      { addr := new_addr, provenance := some (new_id, ()) }
    iexists new_id, new_ptr
    isplitr; · ipureintro; exact ⟨rfl, hgt, hal, hinb, by rw [hrem2]; exact hth⟩
    iframe Htok Huninit
  | some old_ptr =>
    dsimp only
    iintro ⟨%old_id, %hprov, Htok, Huninit⟩
    iapply (iwp_evalStatement_storageLive_reuse_uninit_live SpawnOblig TermPost tid (Ms := Ms)
      self env init frame loc ty sz al old_ptr old_id hstack hfty hlay_opt hwf hget hprov)
    iframe Htok Huninit

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_reuse_uninit_live`. -/
theorem iwp_evalStatement_storageLive_reuse_uninit_live_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_reuse_uninit_live SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id hstack hfty hlay_opt hwf hloc hprov $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hth⟩, Htok, Huninit⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    LLBC.IrisExt.specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : LLBC.IrisExt.specMapSorted (frame.locals.insert loc new_ptr).2 :=
    LLBC.IrisExt.specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  iframe Htok Huninit

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_reuse_pts_live`. -/
theorem iwp_evalStatement_storageLive_reuse_pts_live_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts T env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro ⟨Htok, Hpts⟩
  iapply (iwp_evalStatement_storageLive_reuse_uninit_live_sorted SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id hstack hsorted hfty hlay_opt hwf hloc hprov)
  isplitl [Htok]; · iexact Htok
  iapply live_place_pts_to_uninit env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty $$ Hpts

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_any_live`. -/
theorem iwp_evalStatement_storageLive_any_live_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) :
    (match frame.locals.get loc with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_any_live SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al hstack hfty hlay_opt hwf $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hth⟩, Htok, Huninit⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    LLBC.IrisExt.specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : LLBC.IrisExt.specMapSorted (frame.locals.insert loc new_ptr).2 :=
    LLBC.IrisExt.specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  iframe Htok Huninit

/-- `StackFrame.storageDeadLang` WP rule lifted to `stackSlotTok ∗ live_place_pts_uninit`. -/
theorem iwp_stackFrame_storageDeadLang_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId)
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr size align ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (frame.storageDeadLang loc).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ⌜frame' = { frame with locals := locals' }⌝ }} := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro ⟨Htok, Huninit⟩
  icases live_place_pts_uninit_to_whole_alloc_ptr env ptr id .Stack size align ty hprov hlay_opt $$
    [Htok Huninit] with ⟨%bs, %hlen, Hinfo, Halive, Hslice⟩
  · iframe Htok Huninit
  iapply (iwp_stackFrame_storageDeadLang SpawnOblig TermPost tid (Ms := Ms)
    frame loc ty size align ptr locals' id bs hfty hlay hrem hprov hlen)
  isplitr [Halive Hslice]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  rw [alloc_slice_pts_zero_eq]; iexact Hslice

/-- `Statement.StorageDead` WP rule consuming `stackSlotTok ∗ live_place_pts_uninit` uniformly
    for ZSTs and non-ZSTs. -/
theorem iwp_evalStatement_storageDead_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr size align ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro ⟨Htok, Huninit⟩
  icases live_place_pts_uninit_to_whole_alloc_ptr env ptr id .Stack size align ty hprov hlay_opt $$
    [Htok Huninit] with ⟨%bs, %hlen, Hinfo, Halive, Hslice⟩
  · iframe Htok Huninit
  iapply (iwp_evalStatement_storageDead SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty size align ptr locals' id bs hstack hfty hlay hrem hprov hlen)
  isplitr [Halive Hslice]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  rw [alloc_slice_pts_zero_eq]; iexact Hslice

/-- `Statement.StorageDead` WP rule consuming initialized `stackSlotTok ∗ live_place_pts`. -/
theorem iwp_evalStatement_storageDead_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr size align ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  iintro ⟨Htok, Hpts⟩
  iapply (iwp_evalStatement_storageDead_uninit_live SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty size align ptr locals' id hstack hfty hlay_opt hrem hprov)
  isplitl [Htok]; · iexact Htok
  iapply live_place_pts_to_uninit env { ptr := ptr.widen none, aligned := true } (.own 1) v ty $$ Hpts

/-! ### 2.2 Frame Entry / Teardown & Call / Return Bridges -/

/-- Live ownership of a stack local slot for teardown (`stackSlotTok ∗ live_place_pts_uninit`),
    equivalent to `CallWP.local_slot_res`. -/
def live_local_slot_res (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (func : Function)
    (entry : LocalName × ThinPointer (BasicProvenance Unit)) : IProp GF :=
  iprop(∃ id sz al ty,
    ⌜func.locals.get entry.1 = some ty ∧
      ty.layout? T = some (.Sized sz al) ∧
      entry.2.provenance = some (id, ())⌝ ∗
    stackSlotTok T id .Stack entry.2.addr sz al ∗
    live_place_pts_uninit T env { ptr := entry.2.widen none, aligned := true } (.own 1) ty)

/-- Exact equivalence between `live_local_slot_res` and `local_slot_res`. -/
theorem live_local_slot_res_iff {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (func : Function)
    (entry : LocalName × ThinPointer (BasicProvenance Unit)) :
    live_local_slot_res T env func entry ⊣⊢@{IProp GF} local_slot_res T env func entry := by
  unfold live_local_slot_res local_slot_res
  isplit
  · iintro ⟨%id, %sz, %al, %ty, ⟨%hfty, %hlay, %hprov⟩, Htok, Huninit⟩
    icases live_place_pts_uninit_extract_layout env { ptr := entry.2.widen none, aligned := true } (.own 1) ty $$
      Huninit with ⟨%sz', %al', ⟨%hlay', _, %hal', _⟩, Huninit'⟩
    have hszal : sz' = sz ∧ al' = al := by
      rw [hlay] at hlay'; exact LayoutStrategy.Sized.inj (Option.some.inj hlay'.symm)
    rcases hszal with ⟨hsz_eq, hal_eq⟩
    subst sz'; subst al'
    have hal : al.isAligned entry.2.addr = true := by simpa [ThinPointer.widen] using hal'
    have hlay_ret : ty.layout T = .ret (.Sized sz al) :=
      Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay
    icases live_place_pts_uninit_to_whole_alloc_ptr env entry.2 id .Stack sz al ty hprov hlay $$
      [Htok Huninit'] with ⟨%bs, %hlen, #Hinfo, Halive, Hslice⟩
    · iframe Htok Huninit'
    iexists id, sz, al, ty
    isplitr; · ipureintro; exact ⟨hfty, hlay, hprov⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_uninit place_pts_raw
    iexists bs, id, .Stack, entry.2.addr, sz, al, Size.ZERO, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, by simpa [ThinPointer.widen] using hprov,
        by simp [ThinPointer.widen, Size.ZERO, Size.bytes], hlay, hlay_ret,
        by simpa [ThinPointer.widen] using hal, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  · iintro ⟨%id, %sz, %al, %ty, ⟨%hfty, %hlay, %hprov⟩, #Hinfo, Halive, Huninit⟩
    icases (show alloc_info (T := T) id .Stack entry.2.addr sz al ∗
        place_pts_uninit T env { ptr := entry.2.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
        iprop(∃ bs, ⌜bs.length = sz.bytesNat ∧ al.isAligned entry.2.addr = true⌝ ∗
          alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨#Hinfo0, %bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al',
        ⟨_, %hprov', %hoff', %hlay', _, %hal', %hlen'⟩, #Hinfo', Hsl⟩
      have hid : id = id' := by
        simp only [ThinPointer.widen] at hprov'
        rw [hprov] at hprov'; cases hprov'; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id .Stack k' entry.2.addr ba' sz asz' al aal' $$ Hinfo0 Hinfo'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hsz_eq : sz' = sz ∧ al' = al := by
        rw [hlay] at hlay'; exact LayoutStrategy.Sized.inj (Option.some.inj hlay'.symm)
      rcases hsz_eq with ⟨hsz_eq, hal_eq⟩
      subst sz'; subst al'
      have hoff0 : off' = Size.ZERO := by
        cases off' with | mk ob =>
        congr 1
        have hob : (ob : Int) = 0 := by simpa [Size.bytes, ThinPointer.widen] using hoff'
        exact Int.ofNat.inj hob
      subst hoff0
      iexists bs
      isplitr; · ipureintro; exact ⟨hlen', by simpa [ThinPointer.widen] using hal'⟩
      iexact Hsl) $$ [Huninit] with ⟨%bs, ⟨%hlen, %hal⟩, Hslice⟩
    · isplitr; · iexact Hinfo
      iexact Huninit
    iexists id, sz, al, ty
    isplitr; · ipureintro; exact ⟨hfty, hlay, hprov⟩
    iapply (live_place_pts_uninit_of_whole_alloc_ptr env entry.2 id .Stack sz al bs ty hprov hlay hlen hal)
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hslice

/-- Extract full `alloc_info ∗ alloc_alive (.own 1) ∗ place_pts` from
    `stackSlotTok ∗ live_place_pts` over the whole allocation, uniformly for ZSTs and non-ZSTs. -/
theorem stackSlotTok_live_place_pts_to_place_pts_and_alive {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (ty : Ty) (hlay : ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    stackSlotTok T id kind ba sz al ∗ live_place_pts T env p (.own 1) v ty ⊢@{IProp GF}
      alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      place_pts T env p (.own 1) v ty := by
  intro p
  unfold stackSlotTok
  by_cases hz : sz.bytesNat = 0
  · iintro ⟨⟨#Hinfo, Hal⟩, Hpts⟩
    simp only [hz, ↓reduceIte]
    isplitr; · iexact Hinfo
    isplitl [Hal]; · iexact Hal
    iapply (live_place_pts_zst env p (.own 1) v ty sz al hlay hz).mp; iexact Hpts
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro ⟨⟨#Hinfo, _⟩, Hpts⟩
    icases live_place_pts_with_alive_acc env p (.own 1) v ty sz al hlay hpos $$ Hpts with
      ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hinfo', Hpts_raw, Hal, _⟩
    have hid : id = id' := by simp only [p] at hprov'; cases hprov'; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' sz asz' al aal' $$ Hinfo Hinfo'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hdq : scaleDFrac (.own 1) (qpMulNat sz.bytesNat hpos (qp_nat_inv_default sz.bytesNat)) = .own 1 := by
      simp [scaleDFrac, qp_nat_inv_default_pos sz.bytesNat hpos, qpMulNat_qp_nat_inv, qp_one_mul]
    isplitr; · iexact Hinfo
    isplitl [Hal]
    · irevert Hal; rw [hdq]; iintro Hal; iexact Hal
    iexact Hpts_raw

private theorem stackSlotTok_live_place_pts_to_place_pts_and_alive_ptr {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (sz : Size) (al : Align)
    (v : MrValue) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    stackSlotTok T id kind ptr.addr sz al ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      alloc_info (T := T) id kind ptr.addr sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty := by
  rw [place_widen_none_eq ptr id hprov]
  exact stackSlotTok_live_place_pts_to_place_pts_and_alive env id kind ptr.addr sz al v ty hlay

/-- Live ownership of the freshly allocated return local slot in `frame`,
    equivalent to `CallWP.frame_ret_pts`. -/
def live_frame_ret_pts (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty) : IProp GF :=
  iprop(∃ id sz al,
    ⌜frame.locals.get frame.func.ret = some ret_ptr ∧
      ret_ptr.provenance = some (id, ()) ∧
      0 < ret_ptr.addr ∧ al.isAligned ret_ptr.addr = true ∧
      ret_ty.layout? T = some (.Sized sz al) ∧
      SpecInt.inBounds (ret_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
    stackSlotTok T id .Stack ret_ptr.addr sz al ∗
    live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty)

/-- Exact equivalence between `live_frame_ret_pts` and `frame_ret_pts`. -/
theorem live_frame_ret_pts_iff {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty) :
    live_frame_ret_pts T env frame ret_ptr ret_ty ⊣⊢@{IProp GF}
      frame_ret_pts T env frame ret_ptr ret_ty := by
  unfold live_frame_ret_pts frame_ret_pts
  isplit
  · iintro ⟨%id, %sz, %al, %⟨hget, hprov, hpos, hal, hlay, hinb⟩, Htok, Huninit⟩
    have hlay_ret : ret_ty.layout T = .ret (.Sized sz al) :=
      Ty.layout_eq_ret_of_layout? T ret_ty (.Sized sz al) hlay
    icases live_place_pts_uninit_to_whole_alloc_ptr env ret_ptr id .Stack sz al ret_ty hprov hlay $$
      [Htok Huninit] with ⟨%bs, %hlen, #Hinfo, Halive, Hslice⟩
    · iframe Htok Huninit
    iexists id, sz, al
    isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal, hlay, hinb⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_uninit place_pts_raw
    iexists bs, id, .Stack, ret_ptr.addr, sz, al, Size.ZERO, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, by simpa [ThinPointer.widen] using hprov,
        by simp [ThinPointer.widen, Size.ZERO, Size.bytes], hlay, hlay_ret,
        by simpa [ThinPointer.widen] using hal, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  · iintro ⟨%id, %sz, %al, %⟨hget, hprov, hpos, hal, hlay, hinb⟩, #Hinfo, Halive, Huninit⟩
    icases (show alloc_info (T := T) id .Stack ret_ptr.addr sz al ∗
        place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ⊢@{IProp GF}
        iprop(∃ bs, ⌜bs.length = sz.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨#Hinfo0, %bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al',
        ⟨_, %hprov', %hoff', %hlay', _, _, %hlen'⟩, #Hinfo', Hsl⟩
      have hid : id = id' := by
        simp only [ThinPointer.widen] at hprov'
        rw [hprov] at hprov'; cases hprov'; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id .Stack k' ret_ptr.addr ba' sz asz' al aal' $$ Hinfo0 Hinfo'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hsz_eq : sz' = sz := by rw [hlay] at hlay'; cases hlay'; rfl
      subst sz'
      have hoff0 : off' = Size.ZERO := by
        cases off' with | mk ob =>
        congr 1
        have hob : (ob : Int) = 0 := by simpa [Size.bytes, ThinPointer.widen] using hoff'
        exact Int.ofNat.inj hob
      subst hoff0
      iexists bs
      isplitr; · ipureintro; exact hlen'
      iexact Hsl) $$ [Huninit] with ⟨%bs, %hlen, Hslice⟩
    · isplitr; · iexact Hinfo
      iexact Huninit
    iexists id, sz, al
    isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal, hlay, hinb⟩
    iapply (live_place_pts_uninit_of_whole_alloc_ptr env ret_ptr id .Stack sz al bs ret_ty hprov hlay hlen hal)
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hslice

/-- Live ownership of a single freshly allocated and initialized argument slot in `frame`,
    equivalent to `CallWP.frame_arg_pts`. -/
def live_frame_arg_pts (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (entry : LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × Ty)) : IProp GF :=
  iprop(∃ id sz al callee_ty,
    ⌜frame.locals.get entry.1 = some entry.2.1 ∧
      frame.func.locals.get entry.1 = some callee_ty ∧
      checkAbiCompatibility entry.2.2.2 callee_ty = .ret true ∧
      entry.2.1.provenance = some (id, ()) ∧
      0 < entry.2.1.addr ∧ al.isAligned entry.2.1.addr = true ∧
      callee_ty.layout? T = some (.Sized sz al) ∧
      SpecInt.inBounds (entry.2.1.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
    stackSlotTok T id .Stack entry.2.1.addr sz al ∗
    live_place_pts T env { ptr := entry.2.1.widen none, aligned := true } (.own 1) entry.2.2.1 entry.2.2.2)

/-- Separating conjunction of `live_frame_arg_pts` over all arguments passed to `frame`. -/
def live_frame_args_pts (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × Ty)) : IProp GF :=
  listSep (live_frame_arg_pts T env frame) (arg_locs.zip (arg_ptrs.zip args))

/-- Exact equivalence between `live_frame_arg_pts` and `frame_arg_pts`. -/
theorem live_frame_arg_pts_iff {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (entry : LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × Ty)) :
    live_frame_arg_pts T env frame entry ⊣⊢@{IProp GF} frame_arg_pts T env frame entry := by
  unfold live_frame_arg_pts frame_arg_pts
  isplit
  · iintro ⟨%id, %sz, %al, %callee_ty, %⟨hloc, hfty, hcompat, hprov, hpos, hal, hlay_cal, hinb⟩, Htok, Hpts⟩
    have hlay_arg : entry.2.2.2.layout? T = some (.Sized sz al) :=
      (checkAbiCompatibility_layout T entry.2.2.2 callee_ty hcompat).1.trans hlay_cal
    icases stackSlotTok_live_place_pts_to_place_pts_and_alive_ptr env entry.2.1 id .Stack sz al
        entry.2.2.1 entry.2.2.2 hprov hlay_arg $$ [Htok Hpts] with ⟨#Hinfo, Halive, Hpts_raw⟩
    · isplitl [Htok]; · iexact Htok
      iexact Hpts
    iexists id, sz, al, callee_ty
    isplitr; · ipureintro; exact ⟨hloc, hfty, hcompat, hprov, hpos, hal, hlay_cal, hinb⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hpts_raw
  · iintro ⟨%id, %sz, %al, %callee_ty, %⟨hloc, hfty, hcompat, hprov, hpos, hal, hlay_cal, hinb⟩, #Hinfo, Halive, Hpts⟩
    have hlay_arg : entry.2.2.2.layout? T = some (.Sized sz al) :=
      (checkAbiCompatibility_layout T entry.2.2.2 callee_ty hcompat).1.trans hlay_cal
    iexists id, sz, al, callee_ty
    isplitr; · ipureintro; exact ⟨hloc, hfty, hcompat, hprov, hpos, hal, hlay_cal, hinb⟩
    by_cases hz : sz.bytesNat = 0
    · iapply (show alloc_info (T := T) id .Stack entry.2.1.addr sz al ∗
          alloc_alive (T := T) id .Stack sz (.own 1) ∗
          place_pts T env { ptr := entry.2.1.widen none, aligned := true } (.own 1) entry.2.2.1 entry.2.2.2 ⊢@{IProp GF}
          stackSlotTok T id .Stack entry.2.1.addr sz al ∗
          live_place_pts T env { ptr := entry.2.1.widen none, aligned := true } (.own 1) entry.2.2.1 entry.2.2.2 from by
        iintro ⟨#Hi, Ha, Hp⟩
        isplitl [Ha]
        · unfold stackSlotTok; simp only [hz, ↓reduceIte]; iframe Hi Ha
        · iapply (live_place_pts_zst env _ (.own 1) entry.2.2.1 entry.2.2.2 sz al hlay_arg hz).mpr
          iexact Hp)
      isplitr; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      iexact Hpts
    · have hpos_sz : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
      have hdq : scaleDFrac (.own 1) (qpMulNat sz.bytesNat hpos_sz (qp_nat_inv_default sz.bytesNat)) = .own 1 := by
        simp [scaleDFrac, qp_nat_inv_default_pos sz.bytesNat hpos_sz, qpMulNat_qp_nat_inv, qp_one_mul]
      icases (show alloc_info (T := T) id .Stack entry.2.1.addr sz al ∗
          place_pts T env { ptr := entry.2.1.widen none, aligned := true } (.own 1) entry.2.2.1 entry.2.2.2 ⊢@{IProp GF}
          iprop(⌜({ ptr := entry.2.1.widen none, aligned := true } : MrPlace).ptr.thin_pointer.provenance = some (id, ()) ∧ sz.bytesNat > 0⌝ ∗
            place_pts T env { ptr := entry.2.1.widen none, aligned := true } (.own 1) entry.2.2.1 entry.2.2.2) from by
        iintro ⟨_, Hp⟩
        isplitr; · ipureintro; exact ⟨by simpa [ThinPointer.widen] using hprov, hpos_sz⟩
        iexact Hp) $$ [Hpts] with ⟨%hpa, Hpts'⟩
      · isplitr; · iexact Hinfo
        iexact Hpts
      isplitr [Halive Hpts']
      · unfold stackSlotTok; simp only [hz, ↓reduceIte]
        isplitr; · iexact Hinfo
        itrivial
      · iapply (live_place_pts_to_raw_and_alive env _ (.own 1) entry.2.2.1 entry.2.2.2 sz al hlay_arg hpos_sz).mpr
        iexists id, .Stack, entry.2.1.addr, sz, al
        isplitr; · ipureintro; exact hpa
        isplitr; · iexact Hinfo
        isplitl [Hpts']; · iexact Hpts'
        rw [hdq]; iexact Halive

/-- Exact equivalence between `live_frame_args_pts` and `frame_args_pts`. -/
theorem live_frame_args_pts_iff {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × Ty)) :
    live_frame_args_pts T env frame arg_locs arg_ptrs args ⊣⊢@{IProp GF}
      frame_args_pts T env frame arg_locs arg_ptrs args := by
  unfold live_frame_args_pts frame_args_pts
  isplit
  · iintro H
    iapply (@live_listSep_mono GF _ (live_frame_arg_pts T env frame) (frame_arg_pts T env frame)
      (fun x => (live_frame_arg_pts_iff env frame x).mp))
    iexact H
  · iintro H
    iapply (@live_listSep_mono GF _ (frame_arg_pts T env frame) (live_frame_arg_pts T env frame)
      (fun x => (live_frame_arg_pts_iff env frame x).mpr))
    iexact H

theorem live_frame_ret_pts_to_live_local_slot_res {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty)
    (hret : frame.func.locals.get frame.func.ret = some ret_ty) :
    live_frame_ret_pts T env frame ret_ptr ret_ty ⊢@{IProp GF}
      live_local_slot_res T env frame.func (frame.func.ret, ret_ptr) := by
  iintro Hret
  iapply (live_local_slot_res_iff env frame.func (frame.func.ret, ret_ptr)).mpr
  iapply frame_ret_pts_to_local_slot_res env frame ret_ptr ret_ty hret
  iapply (live_frame_ret_pts_iff env frame ret_ptr ret_ty).mp
  iexact Hret

theorem live_frame_arg_pts_to_live_local_slot_res {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (entry : LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × Ty)) :
    live_frame_arg_pts T env frame entry ⊢@{IProp GF}
      live_local_slot_res T env frame.func (entry.1, entry.2.1) := by
  iintro Harg
  iapply (live_local_slot_res_iff env frame.func (entry.1, entry.2.1)).mpr
  iapply frame_arg_pts_to_local_slot_res env frame entry
  iapply (live_frame_arg_pts_iff env frame entry).mp
  iexact Harg

/-- General stack-frame teardown WP over `live_local_slot_res`. -/
theorem iwp_teardownLocalsLang_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T)) :
    listSep (live_local_slot_res T env fr.func) fr.locals.entries ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
  iintro Hslots
  iapply (iwp_teardownLocalsLang SpawnOblig TermPost tid (Ms := Ms) env fr)
  iapply (live_listSep_mono (live_local_slot_res T env fr.func) (local_slot_res T env fr.func)
    (fun e => (live_local_slot_res_iff env fr.func e).mp) fr.locals.entries)
  iexact Hslots

/-- `createFrameLang` WP rule producing `live_frame_ret_pts ∗ live_frame_args_pts`. -/
theorem iwp_createFrameLang_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (func : Function)
    (spa : StackPopAction (BasicProvenance Unit))
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (MrValue × Ty))
    (callee_ret_ty : Ty)
    (hwf_fn : func.Wf T env.prog)
    (hvalid_sz : func.localsValidSize T = true)
    (hconv : caller_conv = func.calling_convention)
    (hret_ty : func.locals.get func.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility caller_ret_ty callee_ret_ty = .ret true)
    (hlen : func.args.length = caller_args.length)
    (hargs_compat : ∀ (loc : LocalName) (cval : MrValue) (cty : Ty),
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
            LLBC.IrisExt.specMapSorted frame.locals⌝ ∗
          live_frame_ret_pts T env frame ret_ptr callee_ret_ty ∗
          live_frame_args_pts T env frame func.args arg_ptrs caller_args) }} := by
  iintro Hvals
  ihave Hcf := iwp_createFrameLang hwide SpawnOblig TermPost tid env func spa caller_conv
    caller_ret_ty caller_args callee_ret_ty hwf_fn hvalid_sz hconv hret_ty hret_compat hlen
    hargs_compat $$ Hvals
  iapply wpi_wand $$ Hcf
  iintro %frame ⟨%ret_ptr, %arg_ptrs, %⟨h1, h2, h3, h4, h5, h6, h7, hpw⟩, Hret, Hargs⟩
  iexists ret_ptr, arg_ptrs
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, hpw.imp (fun h => beq_iff_eq.mpr h)⟩
  isplitl [Hret]
  · iapply (live_frame_ret_pts_iff env frame ret_ptr callee_ret_ty).mpr; iexact Hret
  · iapply (live_frame_args_pts_iff env frame func.args arg_ptrs caller_args).mpr; iexact Hargs

/-- `evalCallLang` WP rule pushing `callee_fr` with `live_frame_ret_pts ∗ live_frame_args_pts`. -/
theorem iwp_evalCallLang_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (MrValue × Ty))
    (caller_ret : MrPlace × Ty)
    (next_block unwind_block : Option BbName)
    (callee_ret_ty : Ty)
    (hwf_fn : callee.Wf T env.prog)
    (hvalid_sz : callee.localsValidSize T = true)
    (hconv : caller_conv = callee.calling_convention)
    (hret_ty : callee.locals.get callee.ret = some callee_ret_ty)
    (hret_compat : checkAbiCompatibility caller_ret.2 callee_ret_ty = .ret true)
    (hlen : callee.args.length = arguments.length)
    (hargs_compat : ∀ (loc : LocalName) (cval : MrValue) (cty : Ty),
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
            LLBC.IrisExt.specMapSorted callee_fr.locals⌝ ∗
          live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗
          live_frame_args_pts T env callee_fr callee.args arg_ptrs arguments) }} := by
  iintro Hvals
  ihave Hec := iwp_evalCallLang hwide SpawnOblig TermPost tid self env callee caller_conv arguments
    caller_ret next_block unwind_block callee_ret_ty hwf_fn hvalid_sz hconv hret_ty hret_compat
    hlen hargs_compat $$ Hvals
  iapply wpi_wand $$ Hec
  iintro %th' ⟨%callee_fr, %ret_ptr, %arg_ptrs, %⟨h1, h2, h3, h4, h5, h6, h7, h8, hpw⟩, Hret, Hargs⟩
  iexists callee_fr, ret_ptr, arg_ptrs
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hpw.imp (fun h => beq_iff_eq.mpr h)⟩
  isplitl [Hret]
  · iapply (live_frame_ret_pts_iff env callee_fr ret_ptr callee_ret_ty).mpr; iexact Hret
  · iapply (live_frame_args_pts_iff env callee_fr callee.args arg_ptrs arguments).mpr; iexact Hargs

/-- `prepareForInplacePassingLang` WP rule lifted to `live_place_pts_uninit`. -/
theorem iwp_prepareForInplacePassingLang_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) :
    live_place_pts_uninit T env p (.own 1) ty ⊢
      WPi (embedLangStep tid (env.prepareForInplacePassingLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => live_place_pts_uninit T env p (.own 1) ty }} := by
  iintro Hlive
  icases live_place_pts_uninit_acc_write env p (.own 1) ty $$ Hlive with ⟨Hun, Hclose⟩
  ihave Hwp := iwp_prepareForInplacePassingLang SpawnOblig TermPost tid env p ty $$ Hun
  iapply wpi_wand $$ Hwp
  iintro %u Hun'; cases u
  ihave Hw := BI.and_elim_r $$ Hclose
  iapply Hw $$ Hun'

/-- `ArgumentExpr.InPlace` WP rule lifted to `live_place_pts` → `live_place_pts_uninit`. -/
theorem iwp_evalArgumentLang_inPlace_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : (MrValue × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env placeExpr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ v D,
        ⌜ty.Wf T env.prog ∧
          (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
            langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        live_place_pts T env p (.own 1) v ty ∗ D ∗
        (live_place_pts_uninit T env p (.own 1) ty ∗ val_valid T env v ty ∗ D -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalArgumentLang env (.InPlace placeExpr)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalArgumentLang_inPlace SpawnOblig TermPost tid self env placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%v, %D, %hp, Hlive, HD, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases live_place_pts_acc_write env p (.own 1) v ty $$ Hlive with ⟨Hpts, Hclose⟩
  iexists v, D
  isplitr; · ipureintro; exact hp
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hun', Hv, HD'⟩
  iapply Hwand
  isplitl [Hun' Hclose]
  · ihave Hw := BI.and_elim_r $$ Hclose
    iapply Hw $$ Hun'
  · iframe Hv HD'

/-- `ArgumentExpr.InPlace` WP rule for `ty.hasNoSafePtrs = true`, lifted to `live_place_pts`. -/
theorem iwp_evalArgumentLang_inPlace_noSafePtrs_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : (MrValue × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env placeExpr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((p, ty), th1) => iprop(∃ v,
        ⌜ty.Wf T env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
        live_place_pts T env p (.own 1) v ty ∗
        (live_place_pts_uninit T env p (.own 1) ty ∗ val_valid T env v ty -∗ Φ ((v, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalArgumentLang env (.InPlace placeExpr)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalArgumentLang_inPlace_live SpawnOblig TermPost tid self env placeExpr Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%v, %⟨hwf, hno⟩, Hlive, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases live_place_pts_decode env p (.own 1) v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  iexists v, iprop(val_valid T env v ty)
  isplitr
  · ipureintro
    refine ⟨hwf, ?_⟩
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv'
    iapply wpi_wand $$ Hdf
    iintro %u _; cases u; iexact Hv'
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  isplitr [Hwand]; · iexact Hv
  iintro ⟨Hun, Hv1, _⟩
  iapply Hwand
  iframe Hun Hv1

/-- Complete composed `Terminator.Return` WP lifted to `stackSlotTok`, `live_place_pts`,
    `live_local_slot_res`, and `live_place_pts_uninit` for the caller return place. -/
theorem iwp_evalTerminator_return_complete_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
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
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al) ∗
      live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T env fr.func) (pref ++ suff) ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [caller_fr, fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun th => iprop(⌜th = { stack := callers ++ [caller_fr.jumpToBlock nb], state := st, unwind_payloads := up }⌝ ∗
          D ∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty) }} := by
  iintro ⟨HD, ⟨%ret_id, %ret_sz, %ret_al, %⟨hprov, hlay⟩, Htok⟩, Hret_live, Hother_live, Hdst_live⟩
  icases stackSlotTok_live_place_pts_to_place_pts_and_alive_ptr env ret_local_ptr ret_id .Stack
      ret_sz ret_al ret_val callee_ty hprov hlay $$ [Htok Hret_live] with ⟨Hinfo, Halive, Hret_pts⟩
  · isplitl [Htok]; · iexact Htok
    iexact Hret_live
  icases live_place_pts_uninit_acc_write env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty $$
    Hdst_live with ⟨Hdst_uninit, Hdst_close⟩
  ihave Hwp := iwp_evalTerminator_return_complete hwide SpawnOblig TermPost tid
    caller_fr fr callers st up env nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hpop hret hloc hentries hwf hDeref $$
    [HD Hinfo Halive Hret_pts Hother_live Hdst_uninit]
  · isplitl [HD]; · iexact HD
    isplitl [Hinfo Halive]
    · iexists ret_id, ret_sz, ret_al
      isplitr; · ipureintro; exact ⟨hprov, hlay⟩
      iframe Hinfo Halive
    isplitl [Hret_pts]; · iexact Hret_pts
    isplitl [Hother_live]
    · iapply (live_listSep_mono (live_local_slot_res T env fr.func) (local_slot_res T env fr.func)
        (fun e => (live_local_slot_res_iff env fr.func e).mp) (pref ++ suff))
      iexact Hother_live
    · iexact Hdst_uninit
  iapply wpi_wand $$ Hwp
  iintro %th ⟨%hth, HD', Hdst'⟩
  isplitr; · ipureintro; exact hth
  isplitl [HD']; · iexact HD'
  ihave Hw := BI.and_elim_l $$ Hdst_close
  iapply Hw $$ %ret_val Hdst'

/-- Complete composed `Terminator.Call` WP lifted to `live_place_pts_uninit`, `live_frame_ret_pts`,
    and `live_frame_args_pts`. -/
theorem iwp_evalTerminator_call_complete_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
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
        iprop(live_place_pts_uninit T env ret_place (.own 1) ret_ty ∗
          (live_place_pts_uninit T env ret_place (.own 1) ret_ty -∗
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
                      (∀ (loc : LocalName) (cval : MrValue) (cty : Ty),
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
                        List.Perm callee_fr.locals.entries
                          ((callee_fn.ret, ret_ptr) :: callee_fn.args.zip arg_ptrs) ∧
                        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
                      live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
                      live_frame_args_pts T env callee_fr callee_fn.args arg_ptrs evalArgs -∗
                      Φ { th3 with stack := th3.stack ++ [callee_fr] })))) }})) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env
        (.Call callee_expr caller_conv arguments ret_expr next_block unwind_block)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_call SpawnOblig TermPost tid self env callee_expr caller_conv arguments
    ret_expr next_block unwind_block Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨Hret_live, Hwand1⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  icases live_place_pts_uninit_acc_write env ret_place (.own 1) ret_ty $$ Hret_live with ⟨Hun, Hclose⟩
  isplitl [Hun]; · iexact Hun
  iintro Hun'
  ihave Hw := BI.and_elim_r $$ Hclose
  ihave Hret_live' := Hw $$ Hun'
  ihave H2 := Hwand1 $$ Hret_live'
  iapply wpi_wand $$ H2
  iintro %res2 ⟨%callee_fn, %hfn, Hargs⟩
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iexists callee_fn
  isplitr; · ipureintro; exact hfn
  iapply (iwp_evalArgumentsLang SpawnOblig NoErrPost tid env arguments th2)
  iapply (evalArgsWP_mono SpawnOblig tid env arguments th2
    (fun (evalArgs, th3) => iprop(∃ callee_ret_ty : Ty,
      ⌜callee_fn.Wf T env.prog ∧
        callee_fn.localsValidSize T = true ∧
        caller_conv = callee_fn.calling_convention ∧
        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
        callee_fn.args.length = evalArgs.length ∧
        (∀ (loc : LocalName) (cval : MrValue) (cty : Ty),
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
          List.Perm callee_fr.locals.entries
            ((callee_fn.ret, ret_ptr) :: callee_fn.args.zip arg_ptrs) ∧
          LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
        live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
        live_frame_args_pts T env callee_fr callee_fn.args arg_ptrs evalArgs -∗
        Φ { th3 with stack := th3.stack ++ [callee_fr] })))
    (fun (evalArgs, th3) =>
      WPi (embedLangStep tid
        (th3.evalCallLang env callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }}))
  isplitr [Hargs]
  · iintro %res3
    rcases res3 with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat⟩, Hvals, Hcont⟩
    ihave Hcall := iwp_evalCallLang_live hwide SpawnOblig TermPost tid
      th3 env callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block
      callee_ret_ty hwf_fn hvsz hconv hret_ty hret_compat hlen hargs_compat $$ Hvals
    iapply wpi_wand $$ Hcall
    iintro %th' ⟨%callee_fr, %ret_ptr, %arg_ptrs, %⟨hth, hlen_ap, hf, hspa, hnb, hns, hex, hperm, hsorted⟩, Hret_fr, Hargs_fr⟩
    subst hth
    iapply Hcont $$ %callee_fr %ret_ptr %arg_ptrs [] Hret_fr Hargs_fr
    ipureintro; exact ⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm, hsorted⟩
  · iexact Hargs

/-- Live weakest precondition for executing a returning function frame over `threadWP`,
    with `live_frame_ret_pts`, `live_frame_args_pts`, `live_place_pts_uninit`, and `live_place_pts`. -/
def live_fn_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (Post : MrValue → IProp GF)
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
      arg_ptrs.length = args.length ∧
      LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
    Pre args -∗
    live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
    live_frame_args_pts T env callee_fr func.args arg_ptrs args -∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
      threadWP env TermPost tid caller_th') -∗
    threadWP env TermPost tid
      { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up })

/-- Persistent function specification over `live_fn_wp`. -/
def live_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (Post : MrValue → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr nb ub caller_ret_ptr st up,
    live_fn_wp env TermPost func Pre Post
      tid callers caller_fr nb ub caller_ret_ptr st up)

instance live_fn_spec_persistent {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (Post : MrValue → IProp GF) :
    Persistent (live_fn_spec env TermPost func Pre Post) := by
  unfold live_fn_spec; infer_instance

/-- Löb induction principle for a single (possibly recursive) `live_fn_spec`. -/
theorem live_fn_spec_loeb {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (Post : MrValue → IProp GF) :
    □ (▷ live_fn_spec env TermPost func Pre Post -∗
      ∀ tid callers caller_fr nb ub caller_ret_ptr st up,
        live_fn_wp env TermPost func Pre Post
          tid callers caller_fr nb ub caller_ret_ptr st up) ⊢
      live_fn_spec env TermPost func Pre Post := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := live_fn_spec env TermPost func Pre Post))
  imodintro
  iintro #Hlater
  unfold live_fn_spec
  imodintro
  iapply Hbody $$ Hlater

/-- Mutual Löb induction for a family of `FnSpecEntry` specifications over `live_fn_spec`. -/
theorem live_prog_fn_specs_sound {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {ι : Type} (specs : ι → FnSpecEntry GF) :
    □ (▷ (∀ i, live_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post) -∗
      ∀ i tid callers caller_fr nb ub caller_ret_ptr st up,
        live_fn_wp env TermPost (specs i).func (specs i).Pre (specs i).Post
          tid callers caller_fr nb ub caller_ret_ptr st up) ⊢
      ∀ i, live_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := iprop(∀ i, live_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post)))
  imodintro
  iintro #Hlater %i
  unfold live_fn_spec
  imodintro
  ihave Hall := Hbody $$ Hlater
  iapply (Iris.BI.forall_elim (PROP := IProp GF) i) $$ Hall

/-- Convert any `fn_spec` directly into a `live_fn_spec` (framing the caller's proportional
    `alloc_alive` across the call automatically). -/
theorem fn_spec_to_live_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (Post : MrValue → IProp GF) :
    fn_spec env TermPost func Pre Post ⊢ live_fn_spec env TermPost func Pre Post := by
  unfold fn_spec fn_wp live_fn_spec live_fn_wp
  iintro #Hspec
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  icases live_place_pts_uninit_acc_write env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty $$
    Hdst with ⟨Hdst_un, Hdst_close⟩
  iapply Hspec $$ [] Hpre [Hret] [Hargs] [Hdst_un] [Hcont Hdst_close]
  · ipureintro
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · iapply (live_frame_ret_pts_iff env callee_fr ret_ptr callee_ret_ty).mp; iexact Hret
  · iapply (live_frame_args_pts_iff env callee_fr func.args arg_ptrs args).mp; iexact Hargs
  · iexact Hdst_un
  · iintro %ret_val %caller_th' %hjmp Hpost Hpts
    iapply Hcont $$ [] Hpost [Hpts Hdst_close]
    · ipureintro; exact hjmp
    · ihave Hw := BI.and_elim_l $$ Hdst_close
      iapply Hw $$ %ret_val Hpts

/-- Step-and-call rule for `threadWP` lifted to `live_place_pts_uninit`, `live_fn_spec`, and `live_place_pts`. -/
theorem threadWP_call_spec_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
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
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (Post : MrValue → IProp GF)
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
                  threadWP env TermPost tid caller_th')))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply threadWP_step
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers caller_fr .Enabled up env blk hbb hlen_stmts)
  rw [hterm]
  iapply (iwp_evalTerminator_call_complete_live hwide (threadWP env TermPost) TermPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    env callee_expr caller_conv arguments ret_expr (some nb) ub _ P ?_) $$ HP
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨Hret_live, Hwand1⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  isplitl [Hret_live]; · iexact Hret_live
  iintro Hret_live'
  ihave H2 := Hwand1 $$ Hret_live'
  iapply wpi_wand $$ H2
  iintro %res2 ⟨%hfn, Hargs⟩
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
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
        live_fn_spec env TermPost callee_fn Pre Post ∗
        Pre evalArgs ∗
        live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ ret_val caller_th',
          ⌜Thread.jumpToBlock (M := BasicMem T)
            { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
            nb = .ret caller_th'⌝ -∗
          Post ret_val -∗
          live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP env TermPost tid caller_th')))
    _) $$ [Hargs]
  isplitr [Hargs]
  · iintro %res3
    rcases res3 with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
      %⟨hwf, hvsz, hconv, hret, hcompat, hlen, hargs_c, hth3, hrp⟩,
      Hvals, Hspec, Hpre, Hdst, Hret_cont⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact ⟨hwf, hvsz, hconv, hret, hcompat, hlen, hargs_c⟩
    isplitl [Hvals]; · iexact Hvals
    iintro %callee_fr %ret_ptr %arg_ptrs %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm, hsorted⟩ Hret_fr Hargs_fr
    subst hth3 hrp
    dsimp only
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    iunfold live_fn_spec at Hspec
    icases Hspec with #Hspec'
    iunfold live_fn_wp at Hspec'
    iapply Hspec' $$ %tid %callers' %caller_fr' %nb %ub %caller_ret_ptr %ThreadState.Enabled %up'
      %callee_fr %ret_ptr %arg_ptrs %evalArgs %callee_ret_ty [] Hpre [Hret_fr] [Hargs_fr] [Hdst] [Hret_cont]
    · ipureintro
      exact ⟨rfl, hret, hf, hspa, hnb, hns, hex, hperm, hlen, hlen_ap, hsorted⟩
    · iexact Hret_fr
    · iexact Hargs_fr
    · iexact Hdst
    · iexact Hret_cont
  · iexact Hargs

/-- Live weakest precondition for a diverging MiniRust function frame over `threadWP`. -/
def live_diverging_fn_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ callee_fr ret_ptr arg_ptrs args callee_ret_ty,
    ⌜st = .Enabled ∧
      func.locals.get func.ret = some callee_ret_ty ∧
      callee_fr.func = func ∧
      callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
      callee_fr.next_block = func.start ∧
      callee_fr.next_stmt = 0 ∧
      callee_fr.extra = () ∧
      List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
      func.args.length = args.length ∧
      arg_ptrs.length = args.length ∧
      LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
    Pre args -∗
    live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
    live_frame_args_pts T env callee_fr func.args arg_ptrs args -∗
    threadWP env TermPost tid
      { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up })

/-- Persistent diverging function specification over `live_diverging_fn_wp`. -/
def live_diverging_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr next_block ub caller_ret_ptr st up,
    live_diverging_fn_wp env TermPost func Pre
      tid callers caller_fr next_block ub caller_ret_ptr st up)

instance live_diverging_fn_spec_persistent {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) :
    Persistent (live_diverging_fn_spec env TermPost func Pre) := by
  unfold live_diverging_fn_spec; infer_instance

/-- Convert any `LLBC.IrisExt.diverging_fn_spec` into `live_diverging_fn_spec`. -/
theorem diverging_fn_spec_to_live_diverging_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) :
    LLBC.IrisExt.diverging_fn_spec env TermPost func Pre ⊢
      live_diverging_fn_spec env TermPost func Pre := by
  unfold live_diverging_fn_spec LLBC.IrisExt.diverging_fn_spec
    live_diverging_fn_wp LLBC.IrisExt.diverging_fn_wp
  iintro #H
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %crp %st %up
  iintro %cfr %rp %ap %args %crty %hp Hpre Hret Hargs
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
  iapply H $$ [] Hpre [Hret] [Hargs]
  · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · iapply (live_frame_ret_pts_iff env cfr rp crty).mp; iexact Hret
  · iapply (live_frame_args_pts_iff env cfr func.args ap args).mp; iexact Hargs

/-- Step-and-call rule for `threadWP` on a diverging call (`next_block = none`), lifted to
    `live_place_pts_uninit` and `live_diverging_fn_spec`. -/
theorem threadWP_call_diverging_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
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
    (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none ub)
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
              iprop(∃ callee_ret_ty callers' caller_fr' up',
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
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                live_diverging_fn_spec env TermPost callee_fn Pre ∗
                Pre evalArgs))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply threadWP_step
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers caller_fr .Enabled up env blk hbb hlen_stmts)
  rw [hterm]
  iapply (iwp_evalTerminator_call_complete_live hwide (threadWP env TermPost) TermPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    env callee_expr caller_conv arguments ret_expr none ub _ P ?_) $$ HP
  iintro HP'
  ihave H1 := hstep $$ HP'
  iapply wpi_wand $$ H1
  iintro %res1 ⟨Hret_live, Hwand1⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  isplitl [Hret_live]; · iexact Hret_live
  iintro Hret_live'
  ihave H2 := Hwand1 $$ Hret_live'
  iapply wpi_wand $$ H2
  iintro %res2 ⟨%hfn, Hargs⟩
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iexists callee_fn
  isplitr; · ipureintro; exact hfn
  iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments th2
    (fun (evalArgs, th3) =>
      iprop(∃ callee_ret_ty callers' caller_fr' up',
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
          th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
        listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
        live_diverging_fn_spec env TermPost callee_fn Pre ∗
        Pre evalArgs))
    _) $$ [Hargs]
  isplitr [Hargs]
  · iintro %res3
    rcases res3 with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %callers', %caller_fr', %up',
      %⟨hwf, hvsz, hconv, hret, hcompat, hlen, hargs_c, hth3⟩, Hvals, #Hspec, Hpre⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact ⟨hwf, hvsz, hconv, hret, hcompat, hlen, hargs_c⟩
    isplitl [Hvals]; · iexact Hvals
    iintro %callee_fr %ret_ptr %arg_ptrs %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm, hsorted⟩ Hret_fr Hargs_fr
    subst hth3
    dsimp only
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    iunfold live_diverging_fn_spec at Hspec
    iunfold live_diverging_fn_wp at Hspec
    iapply Hspec $$ %tid %callers' %caller_fr' %none %ub %ret_place.ptr.thin_pointer
      %ThreadState.Enabled %up' %callee_fr %ret_ptr %arg_ptrs %evalArgs %callee_ret_ty
      [] Hpre [Hret_fr] [Hargs_fr]
    · ipureintro
      exact ⟨rfl, hret, hf, hspa, hnb, hns, hex, hperm, hlen, hlen_ap, hsorted⟩
    · iexact Hret_fr
    · iexact Hargs_fr
  · iexact Hargs

/-- `region_wp_of` rule for `Terminator.Return` back to caller, lifted to `stackSlotTok`,
    `live_place_pts`, `live_local_slot_res`, and `live_place_pts_uninit`. -/
theorem region_wp_of_return_backToCaller_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      ▷ WPi (embedLangStep tid (th.stepLang env).run) @>
          langH T SpawnOblig TermPost; ⊤
        {{ th', ⌜th'.state = .Enabled⌝ ∗ WP_thread th' }} ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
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
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al) ∗
      live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T env fr.func) (pref ++ suff) ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        region_wp_of WP_thread exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      region_wp_of WP_thread exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨HD, ⟨%ret_id, %ret_sz, %ret_al, %⟨hprov, hlay⟩, Htok⟩, Hret_live, Hother_live, Hdst_live, Hcont⟩
  icases stackSlotTok_live_place_pts_to_place_pts_and_alive_ptr env ret_local_ptr ret_id .Stack
      ret_sz ret_al ret_val callee_ty hprov hlay $$ [Htok Hret_live] with ⟨Hinfo, Halive, Hret_pts⟩
  · isplitl [Htok]; · iexact Htok
    iexact Hret_live
  icases live_place_pts_uninit_acc_write env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty $$
    Hdst_live with ⟨Hdst_uninit, Hdst_close⟩
  iapply (region_wp_of_return_backToCaller hwide env SpawnOblig TermPost tid WP_thread hfold
    exits caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitl [HD]; · iexact HD
  isplitl [Hinfo Halive]
  · iexists ret_id, ret_sz, ret_al
    isplitr; · ipureintro; exact ⟨hprov, hlay⟩
    iframe Hinfo Halive
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hother_live]
  · iapply (live_listSep_mono (live_local_slot_res T env fr.func) (local_slot_res T env fr.func)
      (fun e => (live_local_slot_res_iff env fr.func e).mp) (pref ++ suff))
    iexact Hother_live
  isplitl [Hdst_uninit]; · iexact Hdst_uninit
  iintro HD' Hdst'
  iapply Hcont $$ HD'
  ihave Hw := BI.and_elim_l $$ Hdst_close
  iapply Hw $$ %ret_val Hdst'

/-- `cfg_region_wp` rule for `Terminator.Return` back to caller, lifted to `stackSlotTok`,
    `live_place_pts`, `live_local_slot_res`, and `live_place_pts_uninit`. -/
theorem cfg_region_wp_return_backToCaller_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : callee_ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al) ∗
      live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T env fr.func) (pref ++ suff) ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_return_backToCaller_live hwide env (threadWP env TermPost) TermPost tid
    (threadWP env TermPost tid) (threadWP_step_enabled env TermPost tid)
    exits caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref

end StackAllocationAndCallWP

/-! ## Section 3: Pointer Deref, Inbounds Bridges & Atomic / Slice Liftings -/

section PtrDerefInboundsAndAtomicWP

/-! ### 3.1 Pointer Deref & `live_place_inbounds` / `ptr_inbounds_alive` Bridges -/

/-- Combine `live_place_pts_uninit` + `live_place_inbounds` to obtain
    `place_pts_uninit ∗ ptr_inbounds_alive` and a closing wand back to `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_to_ptr_inbounds_acc {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts_uninit T env p dq ty ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      ∃ dq_alive,
        place_pts_uninit T env p dq ty ∗
        ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive ∗
        (place_pts_uninit T env p dq ty -∗
          ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive -∗
          live_place_pts_uninit T env p dq ty) := by
  by_cases hz : sz.bytesNat = 0
  · have hz_b : sz.bytes = 0 := by simp [Size.bytes]; exact hz
    iintro ⟨Hun, _⟩
    iexists .discard
    isplitl [Hun]
    · iapply (live_place_pts_uninit_zst env p dq ty sz al hlay hz).mp; iexact Hun
    isplitr
    · unfold ptr_inbounds_alive; simp only [hz_b, ↓reduceIte]; itrivial
    · iintro Hun' _
      iapply (live_place_pts_uninit_zst env p dq ty sz al hlay hz).mpr; iexact Hun'
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : sz.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hgt0 : sz.bytes > 0 := by change (sz.raw : Int) > 0; simp [Size.bytesNat] at hpos; omega
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) p sz =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer sz.bytes dq' : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - base_addr ∧
            (p.ptr.thin_pointer.addr - base_addr) + (sz.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_alive (T := T) id kind alloc_sz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hne, hgt0, ↓reduceIte]
    have hinb_ent : live_place_inbounds (T := T) (GF := GF) p sz ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      rw [hinb_eq]
    iintro ⟨Hun, #Hinb⟩
    icases hinb_ent $$ Hinb with ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩
    icases live_place_pts_uninit_with_alive_acc env p dq ty sz al hlay hpos $$ Hun with
      ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hinfo, Hun_raw, Hal, _⟩
    have hid : id = id0 := by rw [hprov0] at hprov; cases hprov; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    let dq_al := scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default asz.bytesNat))
    iexists dq_al
    isplitl [Hun_raw]; · iexact Hun_raw
    isplitl [Hal]
    · rw [hpi_eq dq_al]
      have hlen_nat : (sz.bytes.natAbs : Int) = sz.bytes := by simp [Size.bytes]
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; refine ⟨hprov0, hge0, ?_⟩; rw [hlen_nat]; exact hle0
      iframe Hinfo0 Hal
    · rw [hpi_eq dq_al]
      iintro Hun' ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by rw [hprov'] at hprov; cases hprov; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      iapply (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      iframe Hinfo0 Hun' Hal'

/-- Sub-place offset `ptr_inbounds_alive` accessor from `live_place_pts` + `live_place_inbounds`,
    yielding `ptr_inbounds_alive` for `(placeOffset p off).ptr.thin_pointer` at `childSz.bytes`
    without consuming extra `alloc_alive`. -/
theorem live_place_pts_to_ptr_inbounds_offset_acc {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (off : Offset) (childSz : Size)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hfit : off.raw + childSz.raw ≤ sz.raw) :
    live_place_pts T env p dq v ty ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      ∃ dq_alive,
        place_pts T env p dq v ty ∗
        ptr_inbounds_alive T (placeOffset p off).ptr.thin_pointer childSz.bytes dq_alive ∗
        (place_pts T env p dq v ty -∗
          ptr_inbounds_alive T (placeOffset p off).ptr.thin_pointer childSz.bytes dq_alive -∗
          live_place_pts T env p dq v ty) := by
  by_cases hcz : childSz.bytesNat = 0
  · have hcb : childSz.bytes = 0 := by simp [Size.bytes]; exact hcz
    iintro ⟨Hpts, _⟩
    icases live_place_pts_acc_read env p dq v ty $$ Hpts with ⟨Hpts_raw, Hclose⟩
    iexists .discard
    isplitl [Hpts_raw]; · iexact Hpts_raw
    isplitr
    · unfold ptr_inbounds_alive; simp only [hcb, ↓reduceIte]; itrivial
    · iintro Hpts' _; iapply Hclose $$ Hpts'
  · have hpos_c : childSz.bytesNat > 0 := Nat.pos_of_ne_zero hcz
    have hpos : sz.bytesNat > 0 := by
      simp only [Size.bytesNat] at hpos_c ⊢; omega
    have hne : childSz.bytes ≠ 0 := by simp [Size.bytes]; exact hcz
    have hgt0 : childSz.bytes > 0 := by change (childSz.raw : Int) > 0; simp [Size.bytesNat] at hpos_c; omega
    iintro ⟨Hpts, #Hinb⟩
    ihave #Hinb_off := live_place_inbounds_offset p sz off childSz hfit $$ Hinb
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) (placeOffset p off) childSz =
        iprop(∃ id kind ba asz aal,
          ⌜(placeOffset p off).ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ (placeOffset p off).ptr.thin_pointer.addr - ba ∧
            ((placeOffset p off).ptr.thin_pointer.addr - ba) + childSz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hcz, ↓reduceIte]
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
          (placeOffset p off).ptr.thin_pointer childSz.bytes dq' : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al,
          ⌜(placeOffset p off).ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ (placeOffset p off).ptr.thin_pointer.addr - base_addr ∧
            ((placeOffset p off).ptr.thin_pointer.addr - base_addr) + (childSz.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_alive (T := T) id kind alloc_sz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hne, hgt0, ↓reduceIte]
    have hinb_ent : live_place_inbounds (T := T) (GF := GF) (placeOffset p off) childSz ⊢
        iprop(∃ id kind ba asz aal,
          ⌜(placeOffset p off).ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ (placeOffset p off).ptr.thin_pointer.addr - ba ∧
            ((placeOffset p off).ptr.thin_pointer.addr - ba) + childSz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      rw [hinb_eq]
    icases hinb_ent $$ Hinb_off with ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩
    icases live_place_pts_with_alive_acc env p dq v ty sz al hlay hpos $$ Hpts with
      ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hinfo, Hpts_raw, Hal, _⟩
    have hid : id = id0 := by
      have hprov_off : (placeOffset p off).ptr.thin_pointer.provenance = p.ptr.thin_pointer.provenance := by
        simp [placeOffset, ThinPointer.widen]
      rw [hprov_off, hprov] at hprov0; cases hprov0; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    let dq_al := scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default asz.bytesNat))
    iexists dq_al
    isplitl [Hpts_raw]; · iexact Hpts_raw
    isplitl [Hal]
    · rw [hpi_eq dq_al]
      have hlen_nat : (childSz.bytes.natAbs : Int) = childSz.bytes := by simp [Size.bytes]
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; refine ⟨hprov0, hge0, ?_⟩; rw [hlen_nat]; exact hle0
      iframe Hinfo0 Hal
    · rw [hpi_eq dq_al]
      iintro Hpts' ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by
        have hprov_off : (placeOffset p off).ptr.thin_pointer.provenance = p.ptr.thin_pointer.provenance := by
          simp [placeOffset, ThinPointer.widen]
        rw [hprov_off, hprov] at hprov'; cases hprov'; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      iapply (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      iframe Hinfo0 Hpts' Hal'

/-- Combine `live_typed_slice_pts_raw` + `live_place_inbounds` to obtain
    `slice_pts_raw ∗ ptr_inbounds_alive` and a closing wand back to `live_typed_slice_pts_raw`. -/
theorem live_typed_slice_pts_raw_to_ptr_inbounds_acc {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal) (elem : Ty) :
    live_typed_slice_pts_raw T env p dq bs elem ∗ live_place_inbounds T p ⟨bs.length⟩ ⊢@{IProp GF}
      ∃ dq_alive,
        slice_pts_raw T env p dq bs elem ∗
        ptr_inbounds_alive T p.ptr.thin_pointer (⟨bs.length⟩ : Size).bytes dq_alive ∗
        (∀ bs2, slice_pts_raw T env p dq bs2 elem -∗
          ptr_inbounds_alive T p.ptr.thin_pointer (⟨bs.length⟩ : Size).bytes dq_alive -∗
          live_typed_slice_pts_raw T env p dq bs2 elem) := by
  by_cases hlen0 : bs.length = 0
  · have hbs_nil : bs = [] := List.length_eq_zero_iff.mp hlen0
    subst hbs_nil
    have hzb : (⟨([] : SpecList ByteVal).length⟩ : Size).bytes = 0 := rfl
    unfold live_typed_slice_pts_raw slice_pts_raw
    iintro ⟨⟨%aid, %off, %cnt, %sz, %al, ⟨%hlay, %hlen⟩, #Hm, Hsl⟩, _⟩
    iexists .discard
    isplitl [Hsl]
    · iexists aid, off, cnt, sz, al
      isplitr; · ipureintro; exact ⟨hlay, hlen⟩
      isplitr; · iexact Hm
      iapply live_slice_pts_to_raw; iexact Hsl
    isplitr
    · unfold ptr_inbounds_alive; simp only [hzb, ↓reduceIte]; itrivial
    · iintro %bs2 ⟨%aid', %off', %cnt', %sz', %al', ⟨%hlay', %hlen'⟩, #Hm', _⟩ _
      ihave %heq_m := slice_meta_agree T p elem cnt cnt' aid aid' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl, rfl⟩ := heq_m
      have hsz_eq : sz' = sz := by rw [hlay] at hlay'; cases hlay'; rfl
      subst sz'
      have hbs2_nil : bs2 = [] := List.length_eq_zero_iff.mp (hlen'.trans hlen.symm)
      subst hbs2_nil
      iexists aid, off, cnt, sz, al
      isplitr; · ipureintro; exact ⟨hlay, hlen⟩
      isplitr; · iexact Hm
      iapply (live_slice_pts_nil aid off dq).mpr; itrivial
  · have hpos : bs.length > 0 := Nat.pos_of_ne_zero hlen0
    have hne : (⟨bs.length⟩ : Size).bytes ≠ 0 := by
      intro h; apply hlen0; exact Int.ofNat.inj (by simpa [Size.bytes] using h)
    have hgt0 : (⟨bs.length⟩ : Size).bytes > 0 := by simp [Size.bytes]; exact hpos
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) p ⟨bs.length⟩ =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + (⟨bs.length⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [Size.bytesNat, hlen0, ↓reduceIte]
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
          p.ptr.thin_pointer (⟨bs.length⟩ : Size).bytes dq' : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - base_addr ∧
            (p.ptr.thin_pointer.addr - base_addr) + ((⟨bs.length⟩ : Size).bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_alive (T := T) id kind alloc_sz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hne, hgt0, ↓reduceIte]
    have hinb_ent : live_place_inbounds (T := T) (GF := GF) p ⟨bs.length⟩ ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + (⟨bs.length⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      rw [hinb_eq]
    unfold live_typed_slice_pts_raw slice_pts_raw
    iintro ⟨⟨%aid, %off, %cnt, %sz, %al, ⟨%hlay, %hlen⟩, #Hm, Hlive⟩, #Hinb⟩
    icases hinb_ent $$ Hinb with ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩
    icases (live_slice_pts_to_raw_and_alive aid off dq bs hpos).mp $$ Hlive with
      ⟨%kind, %ba, %asz, %aal, %hasz, #Hinfo, Hsl, Hal⟩
    icases (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.thin_pointer.provenance = some (aid, ())⌝ from by
        unfold slice_meta; iintro ⟨%k', %ba', %asz', %aal', %es', %ea', %hsm, _⟩; ipureintro; exact hsm.2.2.2.1) $$
      Hm with %hprov
    have hid : aid = id0 := by rw [hprov0] at hprov; cases hprov; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) aid kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    let dq_al := scaleDFrac dq (qpMulNat bs.length hpos (qp_nat_inv_default asz.bytesNat))
    iexists dq_al
    isplitl [Hsl]
    · iexists aid, off, cnt, sz, al
      isplitr; · ipureintro; exact ⟨hlay, hlen⟩
      isplitr; · iexact Hm
      iexact Hsl
    isplitl [Hal]
    · rw [hpi_eq dq_al]
      have hlen_nat : ((⟨bs.length⟩ : Size).bytes.natAbs : Int) = (⟨bs.length⟩ : Size).bytes := by
        simp [Size.bytes]
      iexists aid, kind, ba, asz, aal
      isplitr; · ipureintro; refine ⟨hprov0, hge0, ?_⟩; rw [hlen_nat]; exact hle0
      iframe Hinfo0 Hal
    · rw [hpi_eq dq_al]
      iintro %bs2 ⟨%aid', %off', %cnt', %sz', %al', ⟨%hlay', %hlen'⟩, #Hm', Hsl'⟩
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      ihave %heq_m := slice_meta_agree T p elem cnt cnt' aid aid' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl, rfl⟩ := heq_m
      have hsz_eq : sz' = sz := by rw [hlay] at hlay'; cases hlay'; rfl
      subst sz'
      have hal_eq : al' = al := by rw [hlay] at hlay'; cases hlay'; rfl
      subst al'
      have hlen_bs2 : bs2.length = bs.length := hlen'.trans hlen.symm
      have hpos2 : bs2.length > 0 := hlen_bs2 ▸ hpos
      have hid' : aid = id' := by rw [hprov'] at hprov; cases hprov; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := T) aid kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      iexists aid, off, cnt, sz, al
      isplitr; · ipureintro; exact ⟨hlay, hlen'⟩
      isplitr; · iexact Hm
      have hq2 : qpMulNat bs2.length hpos2 (qp_nat_inv_default asz.bytesNat) =
          qpMulNat bs.length hpos (qp_nat_inv_default asz.bytesNat) := by
        ext; simp [qpMulNat_val, hlen_bs2]
      iapply (live_slice_pts_to_raw_and_alive aid off dq bs2 hpos2).mpr
      iexists kind, ba, asz, aal
      isplitr; · ipureintro; exact hasz
      isplitr; · iexact Hinfo0
      isplitl [Hsl']; · iexact Hsl'
      irevert Hal'; dsimp only [dq_al]; rw [← hq2]; iintro Hal'; iexact Hal'

/-- Combine `live_typed_slice_pts` + `live_place_inbounds` to obtain
    `slice_pts ∗ ptr_inbounds_alive` and a closing wand back to `live_typed_slice_pts`. -/
theorem live_typed_slice_pts_to_ptr_inbounds_acc {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (vals : List MrValue) (elem : Ty)
    (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_typed_slice_pts T env p dq vals elem ∗
      live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ ⊢@{IProp GF}
      ∃ dq_alive,
        slice_pts T env p dq vals elem ∗
        ptr_inbounds_alive T p.ptr.thin_pointer (⟨vals.length * elemSz.raw⟩ : Size).bytes dq_alive ∗
        (slice_pts T env p dq vals elem -∗
          ptr_inbounds_alive T p.ptr.thin_pointer (⟨vals.length * elemSz.raw⟩ : Size).bytes dq_alive -∗
          live_typed_slice_pts T env p dq vals elem) := by
  unfold live_typed_slice_pts
  iintro ⟨⟨%bs, %sz', %al', ⟨%hmeta, %hel', %hdec⟩, Hraw, Hv⟩, #Hinb⟩
  have hszal : sz' = elemSz ∧ al' = elemAl := by
    rw [helay] at hel'; exact LayoutStrategy.Sized.inj (Option.some.inj hel'.symm)
  rcases hszal with ⟨hsz_eq, hal_eq⟩
  subst sz'; subst al'
  icases (show live_typed_slice_pts_raw T env p dq bs elem ⊢@{IProp GF}
      ⌜bs.length = vals.length * elemSz.raw⌝ ∗
        live_typed_slice_pts_raw T env p dq bs elem from by
      unfold live_typed_slice_pts_raw
      iintro ⟨%aid, %off, %cnt, %sz'', %al'', ⟨%hl'', %hlen''⟩, #Hm, Hlive⟩
      have hsz'' : sz'' = elemSz := by rw [helay] at hl''; cases hl''; rfl
      subst sz''
      have hal'' : al'' = elemAl := by rw [helay] at hl''; cases hl''; rfl
      subst al''
      icases (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
          unfold slice_meta; iintro ⟨%_, %_, %_, %_, %_, %_, %hsm, _⟩; ipureintro; exact hsm.2.1) $$
        Hm with %hm_cnt
      have hcnt : cnt.toNat = vals.length := by
        rw [hmeta] at hm_cnt; cases hm_cnt; rfl
      isplitr; · ipureintro; rw [hlen'', hcnt]
      iexists aid, off, cnt, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen''⟩
      iframe Hm Hlive) $$ Hraw with ⟨%hlen_eq, Hraw'⟩
  have Hinb' : live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ ⊢@{IProp GF}
      live_place_inbounds T p ⟨bs.length⟩ := by rw [hlen_eq]
  ihave Hinb_bs := Hinb' $$ Hinb
  icases live_typed_slice_pts_raw_to_ptr_inbounds_acc env p dq bs elem $$ [Hraw' Hinb_bs] with
    ⟨%dq_al, Hsl_raw, Hpi, Hclose⟩
  · iframe Hraw' Hinb_bs
  iexists dq_al
  isplitl [Hsl_raw Hv]
  · unfold slice_pts
    iexists bs, elemSz, elemAl
    isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
    iframe Hsl_raw Hv
  isplitl [Hpi]
  · rw [← hlen_eq]; iexact Hpi
  · iintro Hsl' Hpi'
    unfold slice_pts
    icases Hsl' with ⟨%bs2, %sz2, %al2, ⟨%hmeta2, %hel2, %hdec2⟩, Hsl_raw2, Hv2⟩
    iexists bs2, sz2, al2
    isplitr; · ipureintro; exact ⟨hmeta2, hel2, hdec2⟩
    isplitr [Hv2]
    · iapply Hclose $$ Hsl_raw2
      rw [← hlen_eq]; iexact Hpi'
    · iexact Hv2

/-- `checkPtrDerefLang` WP rule lifted to `live_place_pts` + `live_place_inbounds`
    (works uniformly for ZSTs and non-ZSTs with zero manual `alloc_alive` splitting!). -/
theorem iwp_checkPtrDerefLang_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : ty.layout? T = some (.Sized size al)) :
    live_place_pts T env p dq v ty ∗ live_place_inbounds T p size ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang p.ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => live_place_pts T env p dq v ty }} := by
  iintro ⟨Hlive, Hinb⟩
  icases live_place_pts_to_ptr_inbounds_acc env p dq v ty size al hlay $$ [Hlive Hinb] with
    ⟨%dq_al, Hpts, Hpi, Hclose⟩
  · iframe Hlive Hinb
  ihave Hwp := iwp_checkPtrDerefLang_inbounds_alive SpawnOblig TermPost tid (Ms := Ms)
    env p.ptr ptr_ty pointee size dq_al hsp hsz $$ Hpi
  iapply wpi_wand $$ Hwp
  iintro %u Hpi'; cases u
  iapply Hclose $$ Hpts Hpi'

/-- `checkPtrDerefLang` WP rule lifted to `live_place_pts_uninit` + `live_place_inbounds`. -/
theorem iwp_checkPtrDerefLang_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty : Ty)
    (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : ty.layout? T = some (.Sized size al)) :
    live_place_pts_uninit T env p dq ty ∗ live_place_inbounds T p size ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang p.ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => live_place_pts_uninit T env p dq ty }} := by
  iintro ⟨Hlive, Hinb⟩
  icases live_place_pts_uninit_to_ptr_inbounds_acc env p dq ty size al hlay $$ [Hlive Hinb] with
    ⟨%dq_al, Hun, Hpi, Hclose⟩
  · iframe Hlive Hinb
  ihave Hwp := iwp_checkPtrDerefLang_inbounds_alive SpawnOblig TermPost tid (Ms := Ms)
    env p.ptr ptr_ty pointee size dq_al hsp hsz $$ Hpi
  iapply wpi_wand $$ Hwp
  iintro %u Hpi'; cases u
  iapply Hclose $$ Hun Hpi'

/-- `checkPtrDerefLang` WP rule lifted to `live_typed_slice_pts` + `live_place_inbounds`
    (works uniformly for ZST elements, empty slices, and non-empty slices!). -/
theorem iwp_checkPtrDerefLang_slice_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (vals : List MrValue) (elem : Ty)
    (elemSz : Size) (elemAl : Align)
    (ptr_ty : PtrType) (pointee : PointeeInfo)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout p.ptr.metadata = .ret ⟨vals.length * elemSz.raw⟩)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_typed_slice_pts T env p dq vals elem ∗
      live_place_inbounds T p ⟨vals.length * elemSz.raw⟩ ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang p.ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => live_typed_slice_pts T env p dq vals elem }} := by
  iintro ⟨Hsl, Hinb⟩
  icases live_typed_slice_pts_to_ptr_inbounds_acc env p dq vals elem elemSz elemAl helay $$ [Hsl Hinb] with
    ⟨%dq_al, Hsl_raw, Hpi, Hclose⟩
  · iframe Hsl Hinb
  ihave Hwp := iwp_checkPtrDerefLang_inbounds_alive SpawnOblig TermPost tid (Ms := Ms)
    env p.ptr ptr_ty pointee ⟨vals.length * elemSz.raw⟩ dq_al hsp hsz $$ Hpi
  iapply wpi_wand $$ Hwp
  iintro %u Hpi'; cases u
  iapply Hclose $$ Hsl_raw Hpi'

/-- `checkValueDerefLang` WP rule for a safe pointer value `.Ptr p.ptr` backed by
    `live_place_pts T env p dq v pointee_ty ∗ live_place_inbounds T p size`. -/
theorem iwp_checkValueDerefLang_ptr_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (pointee_ty : Ty)
    (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : pointee_ty.layout? T = some (.Sized size al)) :
    live_place_pts T env p dq v pointee_ty ∗ live_place_inbounds T p size ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr ptr_ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => live_place_pts T env p dq v pointee_ty }} := by
  refine iwp_checkValueDerefLang_ptr SpawnOblig TermPost tid (Ms := Ms) env p.ptr ptr_ty _ _ ?_
  exact iwp_checkPtrDerefLang_live SpawnOblig TermPost tid env p dq v pointee_ty ptr_ty pointee size al hsp hsz hlay

/-- `PlaceExpr.Deref` (safe pointer) WP rule lifted to `live_place_pts ∗ live_place_inbounds`. -/
theorem iwp_evalPlace_deref_safe_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr) (ty : Ty)
    (Φ : (MrPlace × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, opTy), th1) => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign dq v_p pt_ty p_al,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
          env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧
          pAlign.isAligned ptr.thin_pointer.addr = true ∧
          env.computeSize pointee.layout ptr.metadata = .ret pSize ∧
          ty.layout T = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign ∧
          pt_ty.layout? T = some (.Sized pSize p_al)⌝ ∗
        live_place_pts T env { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } dq v_p pt_ty ∗
        live_place_inbounds T { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } pSize ∗
        (live_place_pts T env { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } dq v_p pt_ty -∗
          Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Deref operand ty)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  refine iwp_evalPlace_deref_safe SpawnOblig TermPost tid self env operand ty Φ P ?_
  iintro HP
  ihave H1 := hval $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%ptr, %ptr_type, %pointee, %pAlign, %pSize, %tyLay, %tyAlign, %dq, %v_p, %pt_ty, %p_al,
    ⟨%hv, %ho, %hsafe, %hpal, %hpal_ok, %hpsz, %hlay, %hal, %hpt_lay⟩, Hlive, Hinb, Hwand⟩
  rcases res with ⟨⟨val, opTy⟩, th1⟩
  let p : MrPlace := { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }
  icases live_place_pts_to_ptr_inbounds_acc env p dq v_p pt_ty pSize p_al hpt_lay $$ [Hlive Hinb] with
    ⟨%dq_al, Hpts, Hpi, Hclose⟩
  · iframe Hlive Hinb
  iexists ptr, ptr_type, pointee, pAlign, pSize, tyLay, tyAlign, dq_al
  isplitr; · ipureintro; exact ⟨hv, ho, hsafe, hpal, hpal_ok, hpsz, hlay, hal⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hwand
  iapply Hclose $$ Hpts Hpi'

/-! ### 3.2 Atomic Intrinsic WP Liftings (`live_place_pts` / `live_place_pts_uninit`) -/

private theorem live_place_pts_acc_write_same_size {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v1 : MrValue) (ty1 : Ty) (sz : Size) (al1 : Align)
    (hlay1 : ty1.layout? T = some (.Sized sz al1))
    (hpos : sz.bytesNat > 0) :
    live_place_pts T env p dq v1 ty1 ⊢@{IProp GF}
      place_pts T env p dq v1 ty1 ∗
      (∀ v2 ty2, ⌜∃ al2, ty2.layout? T = some (.Sized sz al2)⌝ -∗
        place_pts T env p dq v2 ty2 -∗ live_place_pts T env p dq v2 ty2) := by
  iintro Hlive
  icases live_place_pts_with_alive_acc env p dq v1 ty1 sz al1 hlay1 hpos $$ Hlive with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hpts, Hal, _⟩
  isplitl [Hpts]; · iexact Hpts
  iintro %v2 %ty2 ⟨%al2, %hlay2⟩ Hpts2
  iapply (live_place_pts_to_raw_and_alive env p dq v2 ty2 sz al2 hlay2 hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  iframe Hi Hpts2 Hal

/-- Mask-polymorphic general `AtomicLoad` WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicLoad_live_gen {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (ty : Ty) (size : Size) (tyAlign atomicAlign : Align)
    (D : MrValue → IProp GF)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hDeref : ∀ v, D v ∗ val_valid T env v ty ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => D v }})
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq v,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ={E, Ms}=∗
          D v ∗ (D v -∗ Φ (v, self)))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicLoad_place_gen SpawnOblig TermPost tid self env
    ptr ptrTy ty size tyAlign atomicAlign D hlay hab hmax hal hDeref Φ)
  iexists E
  imod Hopen with ⟨%dq, %v, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq v ty $$
    Hlive with ⟨Hpts, Hback⟩
  iexists dq, v
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  iapply Hback $$ Hpts'

/-- Mask-polymorphic `AtomicLoad` WP rule for `ty.hasNoSafePtrs = true`, lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicLoad_live_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (ty : Ty) (size : Size) (tyAlign atomicAlign : Align)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hno : ty.hasNoSafePtrs = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq v,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ={E, Ms}=∗ Φ (v, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicLoad_place_noSafePtrs SpawnOblig TermPost tid self env
    ptr ptrTy ty size tyAlign atomicAlign hlay hab hmax hal hno Φ)
  iexists E
  imod Hopen with ⟨%dq, %v, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq v ty $$
    Hlive with ⟨Hpts, Hback⟩
  iexists dq, v
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  iapply Hback $$ Hpts'

/-- Atomic store WP rule lifted to `live_place_pts_uninit` → `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_uninit_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (val : MrValue) (ty : Ty)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf : ty.Wf T env.prog)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(val_valid T env val ty ∗
      ∃ (E : CoPset), |={Ms, E}=>
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) val ty
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (val, ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨Hv, %E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_place_uninit hwide SpawnOblig TermPost tid self env
    ptr ptrTy val ty size tyAlign atomicAlign hwf hlay hab hmax hal Φ)
  isplitl [Hv]; · iexact Hv
  iexists E
  imod Hopen with ⟨Hlive, Hclose⟩
  imodintro
  icases live_place_pts_uninit_acc_write env { ptr := ptr.widen none, aligned := true } (.own 1) ty $$
    Hlive with ⟨Hun, Hback⟩
  isplitl [Hun]; · iexact Hun
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %val Hpts'

/-- Atomic store WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (val : MrValue) (ty : Ty)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf : ty.Wf T env.prog)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(val_valid T env val ty ∗
      ∃ (E : CoPset), |={Ms, E}=>
        ∃ oldVal,
          live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal ty ∗
          (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) val ty
            ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (val, ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨Hv, %E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_uninit_live hwide SpawnOblig TermPost tid self env
    ptr ptrTy val ty size tyAlign atomicAlign hwf hlay hab hmax hal Φ)
  isplitl [Hv]; · iexact Hv
  iexists E
  imod Hopen with ⟨%oldVal, Hlive, Hclose⟩
  imodintro
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit env _ (.own 1) oldVal ty $$ Hlive
  · iexact Hclose

/-- Atomic integer store WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_int_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (val : Int) (int_ty : IntType)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hrep : int_ty.canRepresent val = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty)
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Int val, .Int int_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_int_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy val int_ty size tyAlign atomicAlign hlay hab hmax hal hrep Φ)
  iexists E
  imod Hopen with ⟨%oldVal, Hlive, Hclose⟩
  imodintro
  ihave Hun_live := live_place_pts_to_uninit env { ptr := ptr.widen none, aligned := true } (.own 1)
    oldVal (.Int int_ty) $$ Hlive
  icases live_place_pts_uninit_acc_write env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int int_ty) $$
    Hun_live with ⟨Hun, Hback⟩
  isplitl [Hun]; · iexact Hun
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Int val) Hpts'

/-- Atomic integer load WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicLoad_int_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (int_ty : IntType) (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldVal,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place SpawnOblig TermPost tid self env
    ptr ptrTy int_ty size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldVal, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) $$
    Hlive with ⟨Hpts, Hback⟩
  iexists dq, oldVal
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  iapply Hback $$ Hpts'

/-- Atomic integer CAS WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_place_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (int_ty : IntType) (currVal nextVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hnext_rep : int_ty.canRepresent nextVal = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldVal,
        ⌜currVal = oldVal → dq = .own 1⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Int (if currVal = oldVal then nextVal else oldVal)) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy), (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange_place SpawnOblig TermPost tid self env
    ptr ptrTy int_ty currVal nextVal size tyAlign atomicAlign hlay hab hmax hal hnext_rep Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldVal, %hdq, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_write env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) $$
    Hlive with ⟨Hpts, Hback⟩
  iexists dq, oldVal
  isplitr; · ipureintro; exact hdq
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Int (if currVal = oldVal then nextVal else oldVal)) Hpts'

/-- Atomic fetch-and-op WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicFetchAndOp_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (op : IntBinOp)
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (int_ty : IntType) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal newVal,
        ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
          int_ty.canRepresent newVal = true⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp op)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp_place SpawnOblig TermPost tid self env op
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%oldVal, %newVal, %hp, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_write env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) $$
    Hlive with ⟨Hpts, Hback⟩
  iexists oldVal, newVal
  isplitr; · ipureintro; exact hp
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Int newVal) Hpts'

/-- Atomic fetch-add WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicFetchAdd_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (int_ty : IntType) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        ⌜int_ty.canRepresent (oldVal + deltaVal) = true⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int (oldVal + deltaVal)) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Add)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp_live SpawnOblig TermPost tid self env .Add
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%oldVal, %hnew_rep, Hlive, Hclose⟩
  imodintro
  iexists oldVal, (oldVal + deltaVal)
  isplitr; · ipureintro; exact ⟨rfl, hnew_rep⟩
  isplitl [Hlive]; · iexact Hlive
  iexact Hclose

/-- Atomic fetch-sub WP rule lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicFetchSub_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (int_ty : IntType) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        ⌜int_ty.canRepresent (oldVal - deltaVal) = true⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int (oldVal - deltaVal)) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Sub)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp_live SpawnOblig TermPost tid self env .Sub
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%oldVal, %hnew_rep, Hlive, Hclose⟩
  imodintro
  iexists oldVal, (oldVal - deltaVal)
  isplitr; · ipureintro; exact ⟨rfl, hnew_rep⟩
  isplitl [Hlive]; · iexact Hlive
  iexact Hclose

/-- Mask-polymorphic `AtomicLoad` WP rule for `.Bool`, lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicLoad_bool_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq b,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool
          ={E, Ms}=∗ Φ (.Bool b, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] .Bool).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicLoad_bool_place SpawnOblig TermPost tid self env ptr ptrTy hmax Φ)
  iexists E
  imod Hopen with ⟨%dq, %b, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool $$
    Hlive with ⟨Hpts, Hback⟩
  iexists dq, b
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  iapply Hback $$ Hpts'

/-- Mask-polymorphic `AtomicStore` WP rule for `.Bool`, lifted to `live_place_pts_uninit`. -/
theorem iwp_evalIntrinsic_atomicStore_bool_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (b : Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) .Bool ∗
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
        ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Bool b, .Bool)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicStore_bool_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy b hmax Φ)
  iexists E
  imod Hopen with ⟨Hlive, Hclose⟩
  imodintro
  icases live_place_pts_uninit_acc_write env { ptr := ptr.widen none, aligned := true } (.own 1) .Bool $$
    Hlive with ⟨Hun, Hback⟩
  isplitl [Hun]; · iexact Hun
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Bool b) Hpts'

/-- Mask-polymorphic `AtomicStore` WP rule for `.Bool`, lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_bool_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (b : Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Bool b, .Bool)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_bool_uninit_live SpawnOblig TermPost tid self env
    ptr ptrTy b hmax Φ)
  iexists E
  imod Hopen with ⟨%oldVal, Hlive, Hclose⟩
  imodintro
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit env _ (.own 1) oldVal .Bool $$ Hlive
  · iexact Hclose

/-- Mask-polymorphic `u8` (`boolU8Ty`) `AtomicCompareExchange` WP rule against `.Bool` `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_u8_bool_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (currB nextB : Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldB,
        ⌜currB = oldB → dq = .own 1⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool oldB) .Bool ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Bool (if currB = oldB then nextB else oldB)) .Bool
          ={E, Ms}=∗ Φ (.Int (if oldB then 1 else 0), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy),
           (.Int (if currB then 1 else 0), .Int LLBC.IrisExt.boolU8Ty),
           (.Int (if nextB then 1 else 0), .Int LLBC.IrisExt.boolU8Ty)]
          (.Int LLBC.IrisExt.boolU8Ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicCompareExchange_u8_bool_place SpawnOblig TermPost tid self env
    ptr ptrTy currB nextB hmax Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldB, %hdq, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_write env { ptr := ptr.widen none, aligned := true } dq (.Bool oldB) .Bool $$
    Hlive with ⟨Hpts, Hback⟩
  iexists dq, oldB
  isplitr; · ipureintro; exact hdq
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Bool (if currB = oldB then nextB else oldB)) Hpts'

/-- Mask-polymorphic general `AtomicLoad` WP rule for thin pointers `Ty.Ptr pt` (`pt.metaKind = .None`),
    lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicLoad_ptr_live_gen {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (pt : PtrType) (atomicAlign : Align)
    (D : ThinPointer (BasicProvenance Unit) → IProp GF)
    (hmeta : pt.metaKind = .None)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hDeref : ∀ vp, D vp ∗ ptr_valid T env (vp.widen none) pt ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang (vp.widen none) pt).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => D vp }})
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq valPtr,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt)
          ={E, Ms}=∗ D valPtr ∗ (D valPtr -∗ Φ (.Ptr (ThinPointer.widen valPtr none), self)))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Ptr pt)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicLoad_ptr_place_gen SpawnOblig TermPost tid self env
    ptr ptrTy pt atomicAlign D hmeta hab hmax hal ?_ Φ)
  · intro vp
    exact iwp_checkValueDerefLang_ptr SpawnOblig NoErrPost tid env (vp.widen none) pt _ _ (hDeref vp)
  iexists E
  imod Hopen with ⟨%dq, %valPtr, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq
      (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) $$ Hlive with ⟨Hpts, Hback⟩
  iexists dq, valPtr
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  iapply Hback $$ Hpts'

/-- Mask-polymorphic `AtomicLoad` WP rule for thin non-safe pointers (`pt.metaKind = .None`,
    `pt.safePointee = none`), lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicLoad_ptr_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (pt : PtrType) (atomicAlign : Align)
    (hmeta : pt.metaKind = .None)
    (hsafe : pt.safePointee = none)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq valPtr,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt)
          ={E, Ms}=∗ Φ (.Ptr (ThinPointer.widen valPtr none), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Ptr pt)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicLoad_ptr_place SpawnOblig TermPost tid self env
    ptr ptrTy pt atomicAlign hmeta hsafe hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%dq, %valPtr, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_read env { ptr := ptr.widen none, aligned := true } dq
      (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) $$ Hlive with ⟨Hpts, Hback⟩
  iexists dq, valPtr
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  iapply Hback $$ Hpts'

/-- Mask-polymorphic `AtomicStore` WP rule for thin pointers `Ty.Ptr pt` (`pt.metaKind = .None`),
    lifted to `live_place_pts_uninit`. -/
theorem iwp_evalIntrinsic_atomicStore_ptr_uninit_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (valPtr : ThinPointer (BasicProvenance Unit)) (pt : PtrType) (atomicAlign : Align)
    (hmeta : pt.metaKind = .None)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(ptr_valid T env (valPtr.widen none) pt ∗
      ∃ (E : CoPset), |={Ms, E}=>
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr pt) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr pt)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨Hpv, %E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicStore_ptr_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy valPtr pt atomicAlign hmeta hab hmax hal Φ)
  isplitl [Hpv]; · iexact Hpv
  iexists E
  imod Hopen with ⟨Hlive, Hclose⟩
  imodintro
  icases live_place_pts_uninit_acc_write env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr pt) $$
    Hlive with ⟨Hun, Hback⟩
  isplitl [Hun]; · iexact Hun
  iintro Hpts'
  iapply Hclose
  ihave Hw := BI.and_elim_l $$ Hback
  iapply Hw $$ %(.Ptr (valPtr.widen none)) Hpts'

/-- Mask-polymorphic `AtomicStore` WP rule for thin pointers `Ty.Ptr pt` (`pt.metaKind = .None`),
    lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_ptr_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (valPtr : ThinPointer (BasicProvenance Unit)) (pt : PtrType) (atomicAlign : Align)
    (hmeta : pt.metaKind = .None)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(ptr_valid T env (valPtr.widen none) pt ∗
      ∃ (E : CoPset), |={Ms, E}=>
        ∃ oldVal,
          live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
          (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
            ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr pt)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨Hpv, %E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_ptr_uninit_live SpawnOblig TermPost tid self env
    ptr ptrTy valPtr pt atomicAlign hmeta hab hmax hal Φ)
  isplitl [Hpv]; · iexact Hpv
  iexists E
  imod Hopen with ⟨%oldVal, Hlive, Hclose⟩
  imodintro
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit env _ (.own 1) oldVal (.Ptr pt) $$ Hlive
  · iexact Hclose

/-- Convenience `AtomicStore` WP rule specialized to raw thin pointers `Ty.Ptr (.Raw .None)`,
    lifted to `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_rawPtr_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (valPtr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hinb : SpecInt.inBounds valPtr.addr .Unsigned (Target.ptrSize T) = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr (.Raw .None)) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr (.Raw .None))
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr (.Raw .None))] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro Hopen
  iapply (iwp_evalIntrinsic_atomicStore_ptr_live SpawnOblig TermPost tid self env
    ptr ptrTy valPtr (.Raw .None) atomicAlign rfl hab hmax hal Φ)
  isplitr
  · unfold ptr_valid; simp only [PtrType.safePointee]
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; trivial
    itrivial
  · iexact Hopen

/-- Mask-polymorphic `usize` (`IntType.usizeTy T`) `AtomicCompareExchange` WP rule against
    thin-pointer `live_place_pts`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (pt : PtrType) (currAddr nextAddr : Int) (atomicAlign : Align)
    (hmeta : pt.metaKind = .None)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hnext_inb : SpecInt.inBounds nextAddr .Unsigned (Target.ptrSize T) = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldPtr,
        ⌜currAddr = ThinPointer.addr oldPtr → dq = .own 1⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt) ∗
        ((if currAddr = ThinPointer.addr oldPtr
          then live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
            (.Ptr (({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit)).widen none))
            (.Ptr (.Raw .None))
          else live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
            (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt))
          ={E, Ms}=∗ Φ (.Int (ThinPointer.addr oldPtr), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy),
           (.Int currAddr, .Int (IntType.usizeTy T)),
           (.Int nextAddr, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnz : (Target.ptrSize T).isZero = false := by
    unfold Align.fromBytes SpecInt.isPowerOfTwo Size.bytes at hab
    unfold Size.isZero
    cases h : (Target.ptrSize T).raw with
    | zero => simp [h] at hab
    | succ _ => simp
  have hpos : (Target.ptrSize T).bytesNat > 0 := by
    simp only [Size.isZero] at hnz
    cases h : (Target.ptrSize T).raw with
    | zero => simp [h] at hnz
    | succ _ => simp [Size.bytesNat, h]
  have hlay_pt : (Ty.Ptr pt).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; simp [hmeta, show (PointerMetaKind.None == PointerMetaKind.None) = true from rfl]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout? PtrType.metaKind; rfl
  iintro ⟨%E, Hopen⟩
  iapply (LLBC.IrisExt.iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_place SpawnOblig TermPost tid self env
    ptr ptrTy pt currAddr nextAddr atomicAlign hmeta hab hmax hal hnext_inb Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldPtr, %hdq, Hlive, Hclose⟩
  imodintro
  icases live_place_pts_acc_write_same_size env { ptr := ptr.widen none, aligned := true } dq
      (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt) (Target.ptrSize T) (Target.ptrAlign T)
      hlay_pt hpos $$ Hlive with ⟨Hpts, Hback⟩
  iexists dq, oldPtr
  isplitr; · ipureintro; exact hdq
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  by_cases h : currAddr = ThinPointer.addr oldPtr
  · irevert Hpts'
    simp only [h, ↓reduceIte]
    iintro Hpts'
    iapply Hback $$ %(.Ptr (({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit)).widen none))
      %(.Ptr (.Raw .None)) [] Hpts'
    ipureintro; exact ⟨Target.ptrAlign T, hlay_raw⟩
  · irevert Hpts'
    simp only [h, ↓reduceIte]
    iintro Hpts'
    iapply Hback $$ %(.Ptr (ThinPointer.widen oldPtr none)) %(.Ptr pt) [] Hpts'
    ipureintro; exact ⟨Target.ptrAlign T, hlay_pt⟩

/-- Specialization of `iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_live` to `.Ptr (.Raw .None)`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_usize_rawPtr_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (currAddr nextAddr : Int) (atomicAlign : Align)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hnext_inb : SpecInt.inBounds nextAddr .Unsigned (Target.ptrSize T) = true)
    (Φ : MrValue × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldPtr,
        ⌜currAddr = ThinPointer.addr oldPtr → dq = .own 1⌝ ∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr (.Raw .None)) ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr (ThinPointer.widen (if currAddr = ThinPointer.addr oldPtr
            then ({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit))
            else oldPtr) none))
          (.Ptr (.Raw .None))
          ={E, Ms}=∗ Φ (.Int (ThinPointer.addr oldPtr), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy),
           (.Int currAddr, .Int (IntType.usizeTy T)),
           (.Int nextAddr, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_live SpawnOblig TermPost tid self env
    ptr ptrTy (.Raw .None) currAddr nextAddr atomicAlign rfl hab hmax hal hnext_inb Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldPtr, %hdq, Hlive, Hclose⟩
  imodintro
  iexists dq, oldPtr
  isplitr; · ipureintro; exact hdq
  isplitl [Hlive]; · iexact Hlive
  iintro Hlive'
  iapply Hclose
  by_cases h : currAddr = oldPtr.addr
  · irevert Hlive'; simp only [h, ↓reduceIte]; iintro Hlive'; iexact Hlive'
  · irevert Hlive'; simp only [h, ↓reduceIte]; iintro Hlive'; iexact Hlive'

end PtrDerefInboundsAndAtomicWP

end LLBC
