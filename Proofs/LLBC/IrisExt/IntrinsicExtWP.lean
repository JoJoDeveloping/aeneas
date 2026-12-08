import Proofs.MiniRust.Iris.LangWP
import Proofs.MiniRust.Iris.IntrinsicWP
import Proofs.MiniRust.Iris.CfgWP
import Proofs.MiniRust.Iris.PlaceAlgebra

/-!
# Terminator & CFG-Region WP Rules for Wave 3 Intrinsics (`LLBC.IrisExt.IntrinsicExtWP`)

This module provides terminator-level (`iwp_stepTermLang_*`, targeting `Thread.evalTerminatorLang`)
and CFG-region-level (`cfg_region_wp_*`, targeting `cfg_region_wp` via `Thread.stepLang`)
weakest-precondition rules and typed `place_pts` / `place_pts_uninit` helpers for the 5 Wave 3
intrinsics:

1. **`IntrinsicOp.Allocate`**:
   - Raw resource helpers & terminator/CFG rules (`iwp_stepTermLang_allocate_gen`,
     `iwp_stepTermLang_allocate`, `cfg_region_wp_allocate_gen`, `cfg_region_wp_allocate`)
   - Typed `place_pts_uninit` conversion (`alloc_slice_to_place_pts_uninit`,
     `alloc_heap_uninit_to_place_pts_uninit`) and convenience rules
     (`iwp_stepTermLang_allocate_place_uninit`, `cfg_region_wp_allocate_place_uninit`).
2. **`IntrinsicOp.Deallocate`**:
   - Typed extraction helpers (`place_pts_uninit_to_alloc_slice`, `place_pts_to_alloc_slice`)
     and `evalIntrinsicLang` helpers (`iwp_evalIntrinsic_deallocate_place_uninit`,
     `iwp_evalIntrinsic_deallocate_place`)
   - Raw & typed terminator/CFG rules (`iwp_stepTermLang_deallocate`, `cfg_region_wp_deallocate`,
     `iwp_stepTermLang_deallocate_place_uninit`, `cfg_region_wp_deallocate_place_uninit`,
     `iwp_stepTermLang_deallocate_place`, `cfg_region_wp_deallocate_place`).
3. **`IntrinsicOp.RawEq`**:
   - Non-ZST / fractional byte-slice rules (`iwp_stepTermLang_rawEq`, `cfg_region_wp_rawEq`)
   - Typed `place_pts` rules (`iwp_stepTermLang_rawEq_place_pts`, `cfg_region_wp_rawEq_place_pts`)
   - ZST zero-size rules (`iwp_stepTermLang_rawEq_zst`, `cfg_region_wp_rawEq_zst`)
   - Raw `place_pts_raw` slice extraction/reconstruction helpers (`place_pts_raw_extract_slice`,
     `alloc_slice_to_place_pts_raw`).
4. **`IntrinsicOp.PointerExposeProvenance`**:
   - Terminator/CFG rules producing `is_exposed` and storing the `usize` address into `ret_place`
     (`iwp_stepTermLang_pointerExposeProvenance`, `cfg_region_wp_pointerExposeProvenance`).
5. **`IntrinsicOp.PointerWithExposedProvenance`**:
   - Disjunctive rules (`iwp_stepTermLang_pointerWithExposedProvenance`,
     `cfg_region_wp_pointerWithExposedProvenance`, plus `*_gen` for arbitrary `metaKind = .None`
     pointer types)
   - `provenance := none` branch (`*_none`)
   - `provenance := some p` branch consuming/returning `is_exposed p` (`*_exposed`).
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

/-! ## Section 0: Pure, Validity, and Generic CFG-Intrinsic Helpers -/

section Helpers

private theorem specInt_inBounds_pos_raw {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at h
  exact Nat.pos_of_ne_zero h.1

private theorem specInt_inBounds_unsigned_iff {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Unsigned sz = true ↔
      0 ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8)) := by
  have hnz : sz.isZero = false := by
    simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]
    omega
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro h
    rw [h]
    exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hmpos⟩
  · intro ⟨hge, hlt⟩
    exact (Int.emod_eq_of_lt hge hlt).symm

/-- If `addr ≥ 0`, `k ≥ 0`, and `addr + k` is unsigned in-bounds at `sz`, then `addr` is also
unsigned in-bounds at `sz`. -/
theorem inBounds_unsigned_of_add_nonneg {addr k : Int} {sz : Size}
    (haddr : 0 ≤ addr) (hk : 0 ≤ k)
    (hinb : SpecInt.inBounds (addr + k) .Unsigned sz = true) :
    SpecInt.inBounds addr .Unsigned sz = true := by
  have hpos := specInt_inBounds_pos_raw hinb
  have hadd := (specInt_inBounds_unsigned_iff hpos).mp hinb
  exact (specInt_inBounds_unsigned_iff hpos).mpr ⟨haddr, by omega⟩

theorem ptr_valid_rawPtr_of_inBounds {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢ ptr_valid T env (ptr.widen none) (.Raw .None) := by
  iintro _
  unfold ptr_valid
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; trivial
  dsimp only [PtrType.safePointee]
  itrivial

theorem val_valid_rawPtr_of_inBounds {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢ val_valid T env (.Ptr (ptr.widen none)) (.Ptr (.Raw .None)) := by
  unfold val_valid
  exact ptr_valid_rawPtr_of_inBounds env ptr hinb

theorem val_valid_usize_of_inBounds {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (i : Int)
    (hinb : SpecInt.inBounds i .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢ val_valid T env (.Int i) (.Int (IntType.usizeTy T)) := by
  iintro _
  unfold val_valid IntType.usizeTy IntType.canRepresent
  ipureintro
  exact hinb

theorem val_valid_unit {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) :
    (emp : IProp GF) ⊢ val_valid T env unitValue unitTy := by
  iintro _
  unfold val_valid unitValue unitTy tuple_fields_valid
  ipureintro
  exact ⟨rfl, trivial⟩

theorem val_valid_bool {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (b : Bool) :
    (emp : IProp GF) ⊢ val_valid T env (.Bool b) .Bool := by
  iintro _
  unfold val_valid
  ipureintro
  trivial

theorem ptr_valid_inBounds {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    ptr_valid T env ptr ptr_ty ⊢@{IProp GF}
      ⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ := by
  unfold ptr_valid
  iintro ⟨%hinb, _⟩
  ipureintro
  exact hinb

/-- Generic `cfg_region_wp` wrapper for any returning `.Intrinsic` terminator: reduces
`cfg_region_wp` (which steps `Thread.stepLang`) to a `WPi` over `Thread.evalTerminatorLang`. -/
theorem cfg_region_wp_intrinsic {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments ret_expr (some nb))
    (P : IProp GF)
    (hwpi : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalTerminatorLang env
          (.Intrinsic intrinsic arguments ret_expr (some nb))).run) @>
      langH T (threadWP env TermPost) TermPost; ⊤
      {{ th', ⌜th'.state = .Enabled⌝ ∗ cfg_region_wp env TermPost tid exits th' }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply hwpi $$ HP

end Helpers

/-! ## Section 1: `IntrinsicOp.Allocate` (Raw & Typed `place_pts_uninit`) -/

section AllocateWP

/-- Package an allocation's `alloc_info` and zero-offset `alloc_slice_pts` into a typed
`place_pts_uninit` for any sized `ty` whose layout matches `(size, align)`. -/
theorem alloc_slice_to_place_pts_uninit {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ptr : ThinPointer (BasicProvenance Unit))
    (size : Size) (align : Align) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized size align))
    (hal : align.isAligned ptr.addr = true)
    (hlen : bs.length = size.bytesNat) :
    alloc_info (T := T) id kind ptr.addr size align ∗
      alloc_slice_pts (T := T) id ⟨0⟩ dq bs ⊢@{IProp GF}
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } dq ty := by
  iintro ⟨#Hinfo, Hsl⟩
  unfold place_pts_uninit place_pts_raw
  iexists bs, id, kind, ptr.addr, size, align, ⟨0⟩, size, align
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, ?_, hlay, Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay, ?_, hlen⟩
    · simpa [ThinPointer.widen] using hprov
    · simp [Size.bytes, ThinPointer.widen]
    · simpa [ThinPointer.widen] using hal
  isplitr; · iexact Hinfo
  iexact Hsl

/-- Package the fresh heap resources produced by `IntrinsicOp.Allocate` directly into
`place_pts_uninit` for a sized MiniRust type `ty`. -/
theorem alloc_heap_uninit_to_place_pts_uninit {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (id : AllocId) (addr : Address) (size : Size) (align : Align) (ty : Ty)
    (hlay : ty.layout? T = some (.Sized size align))
    (hal : align.isAligned addr = true) :
    alloc_info (T := T) id .Heap addr size align ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) ⊢@{IProp GF}
      place_pts_uninit T env
        { ptr := ({ addr := addr, provenance := some (id, ()) } :
            ThinPointer (BasicProvenance Unit)).widen none, aligned := true }
        (.own 1) ty :=
  alloc_slice_to_place_pts_uninit env id .Heap
    { addr := addr, provenance := some (id, ()) } size align (.own 1)
    (List.replicate size.bytesNat .Uninit) ty rfl hlay hal (List.length_replicate)

/-- General terminator-level WP rule for `IntrinsicOp.Allocate` supporting any thin pointer
return type `ret_ptr_ty` with `ret_ptr_ty.metaKind = .None`, returning raw heap allocation
resources (`alloc_info`, `alloc_alive`, `alloc_slice_pts` of `.Uninit` bytes) and storing the
resulting pointer into `ret_place`. -/
theorem iwp_stepTermLang_allocate_gen {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ sizeBytes alignBytes szTy alTy size align ret_ptr_ty th4,
              ⌜ret_ty = .Ptr ret_ptr_ty ∧
                ret_ptr_ty.metaKind = .None ∧
                (.Ptr ret_ptr_ty : Ty).Wf T env.prog ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr ret_ptr_ty) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                ptr_valid T env
                  (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none) ret_ptr_ty ∗
                (alloc_info (T := T) id .Heap addr size align -∗
                  alloc_alive (T := T) id .Heap size (.own 1) -∗
                  alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) -∗
                  place_pts T env ret_place (.own 1)
                    (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                      ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr ret_ptr_ty) -∗
                  Φ th4))) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Allocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .Allocate arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ret_ptr_ty, %th4,
    ⟨%hret_ty, %hmk, %hwf_ptr, %heval, %hsb, %hab, %hsz, %hjmp⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  subst hret_ty heval
  ihave Halloc := iwp_evalIntrinsic_allocate SpawnOblig NoErrPost tid (Ms := ⊤)
    th2 env sizeBytes alignBytes szTy alTy ret_ptr_ty size align hsb hab hmk hsz $$ []
  · itrivial
  iapply wpi_wand $$ Halloc
  iintro %res3 ⟨%id, %addr, ⟨%hpos, %hal, %hinb_add, %hres⟩, #Hinfo, Halive, Hslice⟩
  rcases res3 with ⟨value, th3⟩
  injection hres with hval hth3
  subst hval hth3
  have hinb : SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true :=
    inBounds_unsigned_of_add_nonneg (by omega) (Int.natCast_nonneg _) hinb_add
  ihave Hcont' := Hcont $$ %id %addr []
  · ipureintro; exact ⟨hpos, hal, hinb_add, hinb⟩
  icases Hcont' with ⟨Hval, Hrest⟩
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf_ptr, hjmp⟩
  isplitl [Hval]; · unfold val_valid; iexact Hval
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  iapply Hrest $$ Hinfo Halive Hslice Hpts

/-- Terminator-level WP rule for `IntrinsicOp.Allocate` returning raw heap allocation resources
(`alloc_info`, `alloc_alive`, `alloc_slice_pts` of `.Uninit` bytes) and storing the resulting
raw pointer into `ret_place`. -/
theorem iwp_stepTermLang_allocate {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ sizeBytes alignBytes szTy alTy size align th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                alloc_info (T := T) id .Heap addr size align -∗
                alloc_alive (T := T) id .Heap size (.own 1) -∗
                alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) -∗
                place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Allocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_allocate_gen hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %th4,
    ⟨%hret_ty, %heval, %hsb, %hab, %hsz, %hjmp⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, .Raw .None, th4
  isplitr; · ipureintro; exact ⟨hret_ty, rfl, hwf_ptr, heval, hsb, hab, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb
  isplitr
  · iapply (ptr_valid_rawPtr_of_inBounds env { addr := addr, provenance := some (id, ()) } hb.2.2.2)
    itrivial
  · iintro #Hinfo Halive Hslice Hpts
    iapply Hcont $$ [] Hinfo Halive Hslice Hpts
    ipureintro; exact hb

/-- Typed terminator-level WP rule for `IntrinsicOp.Allocate`, automatically packaging the fresh
heap slice into `place_pts_uninit` for a sized MiniRust type `ty`. -/
theorem iwp_stepTermLang_allocate_place_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ sizeBytes alignBytes szTy alTy size align ty th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some (.Sized size align) ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                alloc_info (T := T) id .Heap addr size align -∗
                alloc_alive (T := T) id .Heap size (.own 1) -∗
                place_pts_uninit T env
                  { ptr := ({ addr := addr, provenance := some (id, ()) } :
                      ThinPointer (BasicProvenance Unit)).widen none, aligned := true }
                  (.own 1) ty -∗
                place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Allocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_allocate hwide SpawnOblig TermPost tid self env arguments ret_expr nb hwf_ptr Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hlay, %hsz, %hjmp⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb #Hinfo Halive Hslice Hpts
  ihave Hheap_uninit := alloc_heap_uninit_to_place_pts_uninit env id addr size align ty hlay hb.2.1 $$ [Hslice]
  · isplitr; · iexact Hinfo
    iexact Hslice
  iapply Hcont $$ [] Hinfo Halive Hheap_uninit Hpts
  ipureintro; exact hb

/-- General CFG-region WP rule for `IntrinsicOp.Allocate` supporting any thin pointer return
type `ret_ptr_ty` with `ret_ptr_ty.metaKind = .None` (raw slice/alloc resources). -/
theorem cfg_region_wp_allocate_gen {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Allocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ sizeBytes alignBytes szTy alTy size align ret_ptr_ty th4,
              ⌜ret_ty = .Ptr ret_ptr_ty ∧
                ret_ptr_ty.metaKind = .None ∧
                (.Ptr ret_ptr_ty : Ty).Wf T env.prog ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr ret_ptr_ty) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                ptr_valid T env
                  (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none) ret_ptr_ty ∗
                (alloc_info (T := T) id .Heap addr size align -∗
                  alloc_alive (T := T) id .Heap size (.own 1) -∗
                  alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) -∗
                  place_pts T env ret_place (.own 1)
                    (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                      ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr ret_ptr_ty) -∗
                  cfg_region_wp env TermPost tid exits th4))) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Allocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_allocate_gen hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ret_ptr_ty, %th4,
    ⟨%hret, %hmk, %hwf, %heval, %hsb, %hab, %hsz, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, ret_ptr_ty, th4
  isplitr; · ipureintro; exact ⟨hret, hmk, hwf, heval, hsb, hab, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb
  ihave Hcont' := Hcont $$ %id %addr []
  · ipureintro; exact hb
  icases Hcont' with ⟨Hval, Hrest⟩
  isplitl [Hval]; · iexact Hval
  iintro #Hinfo Halive Hslice Hpts
  isplitr; · ipureintro; exact hst
  iapply Hrest $$ Hinfo Halive Hslice Hpts

/-- CFG-region WP rule for `IntrinsicOp.Allocate` (raw slice/alloc resources). -/
theorem cfg_region_wp_allocate {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Allocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ sizeBytes alignBytes szTy alTy size align th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                alloc_info (T := T) id .Heap addr size align -∗
                alloc_alive (T := T) id .Heap size (.own 1) -∗
                alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) -∗
                place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Allocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_allocate hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_ptr _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hsz, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb #Hinfo Halive Hslice Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ [] Hinfo Halive Hslice Hpts
  ipureintro; exact hb

/-- Typed CFG-region WP rule for `IntrinsicOp.Allocate`, automatically packaging the fresh
heap slice into `place_pts_uninit` for a sized MiniRust type `ty`. -/
theorem cfg_region_wp_allocate_place_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Allocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ sizeBytes alignBytes szTy alTy size align ty th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some (.Sized size align) ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                alloc_info (T := T) id .Heap addr size align -∗
                alloc_alive (T := T) id .Heap size (.own 1) -∗
                place_pts_uninit T env
                  { ptr := ({ addr := addr, provenance := some (id, ()) } :
                      ThinPointer (BasicProvenance Unit)).widen none, aligned := true }
                  (.own 1) ty -∗
                place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Allocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_allocate_place_uninit hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_ptr _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hlay, %hsz, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, ty, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hlay, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb #Hinfo Halive Hun_heap Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ [] Hinfo Halive Hun_heap Hpts
  ipureintro; exact hb

end AllocateWP

/-! ## Section 2: `IntrinsicOp.Deallocate` (Raw & Typed `place_pts_uninit` / `place_pts`) -/

section DeallocateWP

/-- Extract the underlying zero-offset `alloc_slice_pts` (with length `size.bytesNat`) from a
typed `place_pts_uninit` on a heap allocation matching `(id, ptr.addr, size, align)`. -/
theorem place_pts_uninit_to_alloc_slice {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (size : Size) (align : Align) (dq : DFrac) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized size align)) :
    alloc_info (T := T) id .Heap ptr.addr size align ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } dq ty ⊢@{IProp GF}
      ∃ bs, ⌜bs.length = size.bytesNat⌝ ∗ alloc_slice_pts (T := T) id ⟨0⟩ dq bs := by
  iintro ⟨#Hinfo, Huninit⟩
  ieval (unfold place_pts_uninit place_pts_raw) at Huninit
  icases Huninit with
    ⟨%bs, %id', %kind', %ba', %asz', %aal', %off', %sz', %al',
      ⟨_, %hprov', %hoff', %hlay', _, _, %hlen'⟩, #Hinfo', Hslice⟩
  have hid : id' = id := by
    dsimp only [ThinPointer.widen] at hprov'
    rw [hprov] at hprov'; cases hprov'; rfl
  subst id'
  ihave %hagree := alloc_info_agree (T := T) id kind' .Heap ba' ptr.addr asz' size aal' align $$ Hinfo' Hinfo
  rcases hagree with ⟨rfl, rfl, _, rfl⟩
  have hoff0 : off' = ⟨0⟩ := by
    have h0 : off'.bytes = 0 := by simpa [ThinPointer.widen] using hoff'
    cases off' with | mk r => simp [Size.bytes] at h0; subst h0; rfl
  subst hoff0
  have hsz_eq : sz' = size := by
    rw [hlay] at hlay'; cases hlay'; rfl
  subst hsz_eq
  iexists bs
  isplitr; · ipureintro; exact hlen'
  iexact Hslice

/-- Extract the underlying zero-offset `alloc_slice_pts` (with length `size.bytesNat`) from a
typed `place_pts` on a heap allocation matching `(id, ptr.addr, size, align)`. -/
theorem place_pts_to_alloc_slice {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (size : Size) (align : Align) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized size align)) :
    alloc_info (T := T) id .Heap ptr.addr size align ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢@{IProp GF}
      ∃ bs, ⌜bs.length = size.bytesNat⌝ ∗ alloc_slice_pts (T := T) id ⟨0⟩ dq bs := by
  iintro ⟨#Hinfo, Hpts⟩
  ihave Huninit := place_pts_to_uninit T env { ptr := ptr.widen none, aligned := true } dq v ty $$ Hpts
  iapply (place_pts_uninit_to_alloc_slice env id ptr size align dq ty hprov hlay)
  isplitr; · iexact Hinfo
  iexact Huninit

/-- Typed `evalIntrinsicLang` helper for `IntrinsicOp.Deallocate` consuming `place_pts_uninit`. -/
theorem iwp_evalIntrinsic_deallocate_place_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (sizeBytes alignBytes : Int) (ptrTy szTy alTy : Ty)
    (size : Size) (align : Align) (id : AllocId) (ty : Ty)
    (hsb : Size.fromBytes sizeBytes = some size)
    (hab : Align.fromBytes alignBytes = some align)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized size align)) :
    alloc_info (T := T) id .Heap ptr.addr size align ∗
      alloc_alive (T := T) id .Heap size (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Deallocate
          [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (unitValue, self)⌝ }} := by
  iintro ⟨#Hinfo, Halive, Huninit⟩
  ihave ⟨%bs, %hlen, Hslice⟩ := place_pts_uninit_to_alloc_slice env id ptr size align (.own 1) ty hprov hlay $$
    [Huninit]
  · isplitr; · iexact Hinfo
    iexact Huninit
  iapply (iwp_evalIntrinsic_deallocate SpawnOblig TermPost tid (Ms := Ms) self env ptr sizeBytes alignBytes
    ptrTy szTy alTy size align id bs hsb hab hprov hlen)
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

/-- Typed `evalIntrinsicLang` helper for `IntrinsicOp.Deallocate` consuming `place_pts`. -/
theorem iwp_evalIntrinsic_deallocate_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (sizeBytes alignBytes : Int) (ptrTy szTy alTy : Ty)
    (size : Size) (align : Align) (id : AllocId)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hsb : Size.fromBytes sizeBytes = some size)
    (hab : Align.fromBytes alignBytes = some align)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized size align)) :
    alloc_info (T := T) id .Heap ptr.addr size align ∗
      alloc_alive (T := T) id .Heap size (.own 1) ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Deallocate
          [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (unitValue, self)⌝ }} := by
  iintro ⟨#Hinfo, Halive, Hpts⟩
  ihave Huninit := place_pts_to_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty $$ Hpts
  iapply (iwp_evalIntrinsic_deallocate_place_uninit SpawnOblig TermPost tid (Ms := Ms) self env
    ptr sizeBytes alignBytes ptrTy szTy alTy size align id ty hsb hab hprov hlay)
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Huninit

/-- Terminator-level WP rule for `IntrinsicOp.Deallocate` consuming raw allocation resources
(`alloc_info`, `alloc_alive`, `alloc_slice_pts`) and storing `unitValue` into `ret_place`. -/
theorem iwp_stepTermLang_deallocate {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : unitTy.Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id bs th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                bs.length = size.bytesNat ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              alloc_info (T := T) id .Heap ptr.addr size align ∗
              alloc_alive (T := T) id .Heap size (.own 1) ∗
              alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ∗
              place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (place_pts T env ret_place (.own 1) unitValue unitTy -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Deallocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .Deallocate arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %bs, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlen, %hjmp⟩, #Hinfo, Halive, Hslice, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  subst hret heval
  ihave Hde := iwp_evalIntrinsic_deallocate SpawnOblig NoErrPost tid (Ms := ⊤) th2 env
    ptr sizeBytes alignBytes ptrTy szTy alTy size align id bs hsb hab hprov hlen $$ [Halive Hslice]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hslice
  iapply wpi_wand $$ Hde
  iintro %res3 %hres
  rcases res3 with ⟨value, th3⟩
  injection hres with hval hth3
  subst hval hth3
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf_unit, hjmp⟩
  isplitr; · iapply (val_valid_unit env); itrivial
  isplitl [Huninit]; · iexact Huninit
  iexact Hcont

/-- Typed terminator-level WP rule for `IntrinsicOp.Deallocate` consuming `place_pts_uninit`. -/
theorem iwp_stepTermLang_deallocate_place_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : unitTy.Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              alloc_info (T := T) id .Heap ptr.addr size align ∗
              alloc_alive (T := T) id .Heap size (.own 1) ∗
              place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
              place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (place_pts T env ret_place (.own 1) unitValue unitTy -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Deallocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_deallocate hwide SpawnOblig TermPost tid self env arguments ret_expr nb hwf_unit Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hjmp⟩, #Hinfo, Halive, Hun_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  ihave ⟨%bs, %hlen, Hslice⟩ := place_pts_uninit_to_alloc_slice env id ptr size align (.own 1) ty hprov hlay $$
    [Hun_heap]
  · isplitr; · iexact Hinfo
    iexact Hun_heap
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, bs, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlen, hjmp⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hslice]; · iexact Hslice
  isplitl [Huninit]; · iexact Huninit
  iexact Hcont

/-- Typed terminator-level WP rule for `IntrinsicOp.Deallocate` consuming `place_pts`. -/
theorem iwp_stepTermLang_deallocate_place {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : unitTy.Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              alloc_info (T := T) id .Heap ptr.addr size align ∗
              alloc_alive (T := T) id .Heap size (.own 1) ∗
              place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
              place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (place_pts T env ret_place (.own 1) unitValue unitTy -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Deallocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_deallocate_place_uninit hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_unit Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %v, %ty, %th4,
    %hpure, #Hinfo, Halive, Hpts_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  ihave Hun_heap := place_pts_to_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty $$ Hpts_heap
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, ty, th4
  isplitr; · ipureintro; exact hpure
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hun_heap]; · iexact Hun_heap
  isplitl [Huninit]; · iexact Huninit
  iexact Hcont

/-- CFG-region WP rule for `IntrinsicOp.Deallocate` (raw allocation resources). -/
theorem cfg_region_wp_deallocate {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : unitTy.Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id bs th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                bs.length = size.bytesNat ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              alloc_info (T := T) id .Heap ptr.addr size align ∗
              alloc_alive (T := T) id .Heap size (.own 1) ∗
              alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ∗
              place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (place_pts T env ret_place (.own 1) unitValue unitTy -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Deallocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_deallocate hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_unit _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %bs, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlen, %hjmp, %hst⟩, #Hinfo, Halive, Hslice, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, bs, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlen, hjmp⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hslice]; · iexact Hslice
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- Typed CFG-region WP rule for `IntrinsicOp.Deallocate` consuming `place_pts_uninit`. -/
theorem cfg_region_wp_deallocate_place_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : unitTy.Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              alloc_info (T := T) id .Heap ptr.addr size align ∗
              alloc_alive (T := T) id .Heap size (.own 1) ∗
              place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
              place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (place_pts T env ret_place (.own 1) unitValue unitTy -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Deallocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_deallocate_place_uninit hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_unit _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hjmp, %hst⟩, #Hinfo, Halive, Hun_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, ty, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlay, hjmp⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hun_heap]; · iexact Hun_heap
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- Typed CFG-region WP rule for `IntrinsicOp.Deallocate` consuming `place_pts`. -/
theorem cfg_region_wp_deallocate_place {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : unitTy.Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              alloc_info (T := T) id .Heap ptr.addr size align ∗
              alloc_alive (T := T) id .Heap size (.own 1) ∗
              place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
              place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (place_pts T env ret_place (.own 1) unitValue unitTy -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Deallocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_deallocate_place hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_unit _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %v, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hjmp, %hst⟩, #Hinfo, Halive, Hpts_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, v, ty, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlay, hjmp⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hpts_heap]; · iexact Hpts_heap
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

end DeallocateWP

/-! ## Section 3: `IntrinsicOp.RawEq` (Fractional Slices & ZST) -/

section RawEqWP

/-- Extract underlying `alloc_info` and `alloc_slice_pts` from `place_pts_raw`. -/
theorem place_pts_raw_extract_slice {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      ∃ id kind ba asz aal off size align,
        ⌜p.aligned = true ∧
          p.ptr.thin_pointer.provenance = some (id, ()) ∧
          off.bytes = p.ptr.thin_pointer.addr - ba ∧
          ty.layout? T = some (.Sized size align) ∧
          align.isAligned p.ptr.thin_pointer.addr = true ∧
          bs.length = size.bytesNat⌝ ∗
        alloc_info (T := T) id kind ba asz aal ∗
        alloc_slice_pts (T := T) id off dq bs := by
  unfold place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %size, %align,
    ⟨%hpa, %hprov, %hoff, %hlay, _, %hal, %hlen⟩, #Hinfo, Hslice⟩
  iexists id, kind, ba, asz, aal, off, size, align
  isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay, hal, hlen⟩
  isplitr; · iexact Hinfo
  iexact Hslice

/-- Reconstruct `place_pts_raw` from `alloc_info` and `alloc_slice_pts`. -/
theorem alloc_slice_to_place_pts_raw {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (off : Offset) (dq : DFrac) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (ty : Ty) (size : Size) (align : Align)
    (hpa : p.aligned = true)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hoff : off.bytes = p.ptr.thin_pointer.addr - ba)
    (hlay : ty.layout? T = some (.Sized size align))
    (hal : align.isAligned p.ptr.thin_pointer.addr = true)
    (hlen : bs.length = size.bytesNat) :
    alloc_info (T := T) id kind ba asz aal ∗
      alloc_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      place_pts_raw T env p dq bs ty := by
  unfold place_pts_raw
  iintro ⟨#Hinfo, Hslice⟩
  iexists id, kind, ba, asz, aal, off, size, align
  isplitr
  · ipureintro
    exact ⟨hpa, hprov, hoff, hlay, Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay, hal, hlen⟩
  isplitr; · iexact Hinfo
  iexact Hslice

/-- Terminator-level WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2` slices of
initialized bytes, handing both slices back and storing `.Bool (bs1_raw == bs2_raw)` into
`ret_place`. -/
theorem iwp_stepTermLang_rawEq {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ leftPtr rightPtr mutbl pointee size align
              id1 kind1 base1 asz1 aal1 off1 dq1 bs1 bs1_raw
              id2 kind2 base2 asz2 aal2 off2 dq2 bs2 bs2_raw th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                align.isAligned leftPtr.thin_pointer.addr = true ∧
                leftPtr.thin_pointer.provenance = some (id1, ()) ∧
                off1.bytes = leftPtr.thin_pointer.addr - base1 ∧
                bs1.length = size.bytesNat ∧
                bs1.mapM AbstractByte.data = some bs1_raw ∧
                align.isAligned rightPtr.thin_pointer.addr = true ∧
                rightPtr.thin_pointer.provenance = some (id2, ()) ∧
                off2.bytes = rightPtr.thin_pointer.addr - base2 ∧
                bs2.length = size.bytesNat ∧
                bs2.mapM AbstractByte.data = some bs2_raw ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              alloc_info (T := T) id1 kind1 base1 asz1 aal1 ∗
              alloc_slice_pts (T := T) id1 off1 dq1 bs1 ∗
              alloc_info (T := T) id2 kind2 base2 asz2 aal2 ∗
              alloc_slice_pts (T := T) id2 off2 dq2 bs2 ∗
              place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (alloc_slice_pts (T := T) id1 off1 dq1 bs1 -∗
                alloc_slice_pts (T := T) id2 off2 dq2 bs2 -∗
                place_pts T env ret_place (.own 1) (.Bool (bs1_raw == bs2_raw)) .Bool -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .RawEq arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .RawEq arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align,
    %id1, %kind1, %base1, %asz1, %aal1, %off1, %dq1, %bs1, %bs1_raw,
    %id2, %kind2, %base2, %asz2, %aal2, %off2, %dq2, %bs2, %bs2_raw, %th4,
    ⟨%hret, %heval, %hlay, %hal1, %hprov1, %hoff1, %hlen1, %hinit1,
      %hal2, %hprov2, %hoff2, %hlen2, %hinit2, %hjmp⟩,
    #Hinfo1, Hs1, #Hinfo2, Hs2, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  subst hret heval
  ihave Hreq := iwp_evalIntrinsic_rawEq SpawnOblig NoErrPost tid th2 env
    leftPtr rightPtr mutbl pointee size align
    id1 kind1 base1 asz1 aal1 off1 dq1 bs1 bs1_raw
    id2 kind2 base2 asz2 aal2 off2 dq2 bs2 bs2_raw
    hlay hal1 hprov1 hoff1 hlen1 hinit1 hal2 hprov2 hoff2 hlen2 hinit2 $$ [Hs1 Hs2]
  · isplitr; · iexact Hinfo1
    isplitl [Hs1]; · iexact Hs1
    isplitr; · iexact Hinfo2
    iexact Hs2
  iapply wpi_wand $$ Hreq
  iintro %res3 ⟨%hres, Hs1', Hs2'⟩
  rcases res3 with ⟨value, th3⟩
  injection hres with hval hth3
  subst hval hth3
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf_bool, hjmp⟩
  isplitr; · iapply (val_valid_bool env (bs1_raw == bs2_raw)); itrivial
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  iapply Hcont $$ Hs1' Hs2' Hpts

/-- ZST (`size.isZero = true`) terminator-level WP rule for `IntrinsicOp.RawEq`, requiring only
pointer alignment and storing `.Bool true` into `ret_place`. -/
theorem iwp_stepTermLang_rawEq_zst {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ leftPtr rightPtr mutbl pointee size align th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                size.isZero = true ∧
                align.isAligned leftPtr.thin_pointer.addr = true ∧
                align.isAligned rightPtr.thin_pointer.addr = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (place_pts T env ret_place (.own 1) (.Bool true) .Bool -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .RawEq arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .RawEq arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align, %th4,
    ⟨%hret, %heval, %hlay, %hz, %hal1, %hal2, %hjmp⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  subst hret heval
  ihave Hreq := iwp_evalIntrinsic_rawEq_zst SpawnOblig NoErrPost tid th2 env
    leftPtr rightPtr mutbl pointee size align hlay hz hal1 hal2 $$ []
  · itrivial
  iapply wpi_wand $$ Hreq
  iintro %res3 %hres
  rcases res3 with ⟨value, th3⟩
  injection hres with hval hth3
  subst hval hth3
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf_bool, hjmp⟩
  isplitr; · iapply (val_valid_bool env true); itrivial
  isplitl [Huninit]; · iexact Huninit
  iexact Hcont

/-- CFG-region WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2` byte slices. -/
theorem cfg_region_wp_rawEq {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .RawEq arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ leftPtr rightPtr mutbl pointee size align
              id1 kind1 base1 asz1 aal1 off1 dq1 bs1 bs1_raw
              id2 kind2 base2 asz2 aal2 off2 dq2 bs2 bs2_raw th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                align.isAligned leftPtr.thin_pointer.addr = true ∧
                leftPtr.thin_pointer.provenance = some (id1, ()) ∧
                off1.bytes = leftPtr.thin_pointer.addr - base1 ∧
                bs1.length = size.bytesNat ∧
                bs1.mapM AbstractByte.data = some bs1_raw ∧
                align.isAligned rightPtr.thin_pointer.addr = true ∧
                rightPtr.thin_pointer.provenance = some (id2, ()) ∧
                off2.bytes = rightPtr.thin_pointer.addr - base2 ∧
                bs2.length = size.bytesNat ∧
                bs2.mapM AbstractByte.data = some bs2_raw ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              alloc_info (T := T) id1 kind1 base1 asz1 aal1 ∗
              alloc_slice_pts (T := T) id1 off1 dq1 bs1 ∗
              alloc_info (T := T) id2 kind2 base2 asz2 aal2 ∗
              alloc_slice_pts (T := T) id2 off2 dq2 bs2 ∗
              place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (alloc_slice_pts (T := T) id1 off1 dq1 bs1 -∗
                alloc_slice_pts (T := T) id2 off2 dq2 bs2 -∗
                place_pts T env ret_place (.own 1) (.Bool (bs1_raw == bs2_raw)) .Bool -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .RawEq arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_rawEq hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_bool _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align,
    %id1, %kind1, %base1, %asz1, %aal1, %off1, %dq1, %bs1, %bs1_raw,
    %id2, %kind2, %base2, %asz2, %aal2, %off2, %dq2, %bs2, %bs2_raw, %th4,
    ⟨%hret, %heval, %hlay, %hal1, %hprov1, %hoff1, %hlen1, %hinit1,
      %hal2, %hprov2, %hoff2, %hlen2, %hinit2, %hjmp, %hst⟩,
    #Hinfo1, Hs1, #Hinfo2, Hs2, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists leftPtr, rightPtr, mutbl, pointee, size, align,
    id1, kind1, base1, asz1, aal1, off1, dq1, bs1, bs1_raw,
    id2, kind2, base2, asz2, aal2, off2, dq2, bs2, bs2_raw, th4
  isplitr
  · ipureintro
    exact ⟨hret, heval, hlay, hal1, hprov1, hoff1, hlen1, hinit1,
      hal2, hprov2, hoff2, hlen2, hinit2, hjmp⟩
  isplitr; · iexact Hinfo1
  isplitl [Hs1]; · iexact Hs1
  isplitr; · iexact Hinfo2
  isplitl [Hs2]; · iexact Hs2
  isplitl [Huninit]; · iexact Huninit
  iintro Hs1' Hs2' Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hs1' Hs2' Hpts

/-- ZST (`size.isZero = true`) CFG-region WP rule for `IntrinsicOp.RawEq`. -/
theorem cfg_region_wp_rawEq_zst {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .RawEq arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ leftPtr rightPtr mutbl pointee size align th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                size.isZero = true ∧
                align.isAligned leftPtr.thin_pointer.addr = true ∧
                align.isAligned rightPtr.thin_pointer.addr = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (place_pts T env ret_place (.own 1) (.Bool true) .Bool -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .RawEq arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_rawEq_zst hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_bool _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align, %th4,
    ⟨%hret, %heval, %hlay, %hz, %hal1, %hal2, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists leftPtr, rightPtr, mutbl, pointee, size, align, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hlay, hz, hal1, hal2, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- Typed terminator-level WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2` `place_pts`
assertions, returning both `place_pts` back and storing `.Bool b` into `ret_place` (together with
the decode/byte-equality witness for `b`). Works for both non-ZST and ZST types. -/
theorem iwp_stepTermLang_rawEq_place_pts {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ leftPtr rightPtr mutbl pointee size align ty
              dq1 v1 dq2 v2 th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                ty.layout? T = some (.Sized size align) ∧
                (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v1) →
                  ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v2) →
                  ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty ∗
              place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty ∗
              place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (∀ b : Bool,
                ⌜∃ bs1 bs2 raw1 raw2,
                  OptionT.run (ty.decode T bs1) = ITree.ret (some v1) ∧
                  OptionT.run (ty.decode T bs2) = ITree.ret (some v2) ∧
                  bs1.mapM AbstractByte.data = some raw1 ∧
                  bs2.mapM AbstractByte.data = some raw2 ∧
                  b = (raw1 == raw2)⌝ -∗
                place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty -∗
                place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty -∗
                place_pts T env ret_place (.own 1) (.Bool b) .Bool -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .RawEq arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_rawEq hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_bool Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align, %ty,
    %dq1, %v1, %dq2, %v2, %th4,
    ⟨%hret, %heval, %hlay, %htlay, %hno1, %hno2, %hjmp⟩, Hpts1, Hpts2, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases place_pts_decode T env { ptr := leftPtr, aligned := true } dq1 v1 ty $$ Hpts1 with
    ⟨%bs1, %hdec1, Hraw1, Hv1⟩
  icases place_pts_decode T env { ptr := rightPtr, aligned := true } dq2 v2 ty $$ Hpts2 with
    ⟨%bs2, %hdec2, Hraw2, Hv2⟩
  obtain ⟨bs1_raw, hinit1⟩ := hno1 bs1 hdec1
  obtain ⟨bs2_raw, hinit2⟩ := hno2 bs2 hdec2
  icases place_pts_raw_extract_slice env { ptr := leftPtr, aligned := true } dq1 bs1 ty $$ Hraw1 with
    ⟨%id1, %kind1, %ba1, %asz1, %aal1, %off1, %sz1, %al1,
      ⟨_, %hprov1, %hoff1, %htlay1, %hal1, %hlen1⟩, #Hinfo1, Hs1⟩
  icases place_pts_raw_extract_slice env { ptr := rightPtr, aligned := true } dq2 bs2 ty $$ Hraw2 with
    ⟨%id2, %kind2, %ba2, %asz2, %aal2, %off2, %sz2, %al2,
      ⟨_, %hprov2, %hoff2, %htlay2, %hal2, %hlen2⟩, #Hinfo2, Hs2⟩
  have h1_eq : LayoutStrategy.Sized sz1 al1 = LayoutStrategy.Sized size align :=
    Option.some.inj (htlay1.symm.trans htlay)
  have hsz1 : size = sz1 := (LayoutStrategy.Sized.inj h1_eq).1.symm
  have hal1_eq : align = al1 := (LayoutStrategy.Sized.inj h1_eq).2.symm
  rcases hsz1 with rfl
  rcases hal1_eq with rfl
  have h2_eq : LayoutStrategy.Sized sz2 al2 = LayoutStrategy.Sized size align :=
    Option.some.inj (htlay2.symm.trans htlay)
  have hsz2 : size = sz2 := (LayoutStrategy.Sized.inj h2_eq).1.symm
  have hal2_eq : align = al2 := (LayoutStrategy.Sized.inj h2_eq).2.symm
  rcases hsz2 with rfl
  rcases hal2_eq with rfl
  iexists leftPtr, rightPtr, mutbl, pointee, size, align,
    id1, kind1, ba1, asz1, aal1, off1, dq1, bs1, bs1_raw,
    id2, kind2, ba2, asz2, aal2, off2, dq2, bs2, bs2_raw, th4
  isplitr
  · ipureintro
    exact ⟨hret, heval, hlay, hal1, hprov1, hoff1, hlen1, hinit1,
      hal2, hprov2, hoff2, hlen2, hinit2, hjmp⟩
  isplitr; · iexact Hinfo1
  isplitl [Hs1]; · iexact Hs1
  isplitr; · iexact Hinfo2
  isplitl [Hs2]; · iexact Hs2
  isplitl [Huninit]; · iexact Huninit
  iintro Hs1' Hs2' Hret_pts
  ihave Hraw1' := alloc_slice_to_place_pts_raw env { ptr := leftPtr, aligned := true }
    id1 kind1 ba1 asz1 aal1 off1 dq1 bs1 ty size align rfl hprov1 hoff1 htlay hal1 hlen1 $$
    [Hs1']
  · isplitr; · iexact Hinfo1
    iexact Hs1'
  ihave Hpts1' := place_pts_of_decode T env { ptr := leftPtr, aligned := true }
    dq1 v1 bs1 ty hdec1 $$ Hraw1' Hv1
  ihave Hraw2' := alloc_slice_to_place_pts_raw env { ptr := rightPtr, aligned := true }
    id2 kind2 ba2 asz2 aal2 off2 dq2 bs2 ty size align rfl hprov2 hoff2 htlay hal2 hlen2 $$
    [Hs2']
  · isplitr; · iexact Hinfo2
    iexact Hs2'
  ihave Hpts2' := place_pts_of_decode T env { ptr := rightPtr, aligned := true }
    dq2 v2 bs2 ty hdec2 $$ Hraw2' Hv2
  iapply Hcont $$ %(bs1_raw == bs2_raw) [] Hpts1' Hpts2' Hret_pts
  ipureintro
  exact ⟨bs1, bs2, bs1_raw, bs2_raw, hdec1, hdec2, hinit1, hinit2, rfl⟩

/-- Typed CFG-region WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2` `place_pts`
assertions. -/
theorem cfg_region_wp_rawEq_place_pts {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .RawEq arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ leftPtr rightPtr mutbl pointee size align ty
              dq1 v1 dq2 v2 th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                ty.layout? T = some (.Sized size align) ∧
                (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v1) →
                  ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v2) →
                  ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty ∗
              place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty ∗
              place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (∀ b : Bool,
                ⌜∃ bs1 bs2 raw1 raw2,
                  OptionT.run (ty.decode T bs1) = ITree.ret (some v1) ∧
                  OptionT.run (ty.decode T bs2) = ITree.ret (some v2) ∧
                  bs1.mapM AbstractByte.data = some raw1 ∧
                  bs2.mapM AbstractByte.data = some raw2 ∧
                  b = (raw1 == raw2)⌝ -∗
                place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty -∗
                place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty -∗
                place_pts T env ret_place (.own 1) (.Bool b) .Bool -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .RawEq arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_rawEq_place_pts hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_bool _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align, %ty,
    %dq1, %v1, %dq2, %v2, %th4,
    ⟨%hret, %heval, %hlay, %htlay, %hno1, %hno2, %hjmp, %hst⟩, Hpts1, Hpts2, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists leftPtr, rightPtr, mutbl, pointee, size, align, ty, dq1, v1, dq2, v2, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hlay, htlay, hno1, hno2, hjmp⟩
  isplitl [Hpts1]; · iexact Hpts1
  isplitl [Hpts2]; · iexact Hpts2
  isplitl [Huninit]; · iexact Huninit
  iintro %b %hb Hpts1' Hpts2' Hret_pts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ %b [] Hpts1' Hpts2' Hret_pts
  ipureintro; exact hb

end RawEqWP

/-! ## Section 4: `IntrinsicOp.PointerExposeProvenance` -/

section PointerExposeProvenanceWP

/-- Terminator-level WP rule for `IntrinsicOp.PointerExposeProvenance`, exposing `ptr`'s
provenance (`is_exposed p` when `ptr.provenance = some p`) and storing the `usize` address
`ptr.addr` into `ret_place`. -/
theorem iwp_stepTermLang_pointerExposeProvenance {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ ptrTy th4,
              ⌜ret_ty = .Int (IntType.usizeTy T) ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy)] ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
              ((match ptr.provenance with
                | none => (emp : IProp GF)
                | some p => is_exposed (T := T) p) -∗
                place_pts T env ret_place (.own 1) (.Int ptr.addr) (.Int (IntType.usizeTy T)) -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerExposeProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .PointerExposeProvenance arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %ptrTy, %th4, ⟨%hret, %heval, %hinb, %hjmp⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  subst hret heval
  have Hexp_rule : (emp : IProp GF) ⊢ WPi (embedLangStep tid
      (th2.evalIntrinsicLang env .PointerExposeProvenance [(.Ptr (ptr.widen none), ptrTy)]
        (.Int (IntType.usizeTy T))).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ res, ⌜res = (.Int ptr.addr, th2)⌝ ∗
        match ptr.provenance with | none => emp | some p => is_exposed p }} :=
    iwp_evalIntrinsic_expose SpawnOblig NoErrPost tid (Ms := ⊤) th2 env ptr ptrTy
  ihave Hexp := Hexp_rule $$ []
  · itrivial
  iapply wpi_wand $$ Hexp
  iintro %res3 ⟨%hres, Hexposed⟩
  rcases res3 with ⟨value, th3⟩
  injection hres with hval hth3
  subst hval hth3
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf_usize, hjmp⟩
  isplitr; · iapply (val_valid_usize_of_inBounds env ptr.addr hinb); itrivial
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  iapply Hcont $$ Hexposed Hpts

/-- CFG-region WP rule for `IntrinsicOp.PointerExposeProvenance`. -/
theorem cfg_region_wp_pointerExposeProvenance {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerExposeProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ ptrTy th4,
              ⌜ret_ty = .Int (IntType.usizeTy T) ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy)] ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
              ((match ptr.provenance with
                | none => (emp : IProp GF)
                | some p => is_exposed (T := T) p) -∗
                place_pts T env ret_place (.own 1) (.Int ptr.addr) (.Int (IntType.usizeTy T)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerExposeProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerExposeProvenance hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_usize _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %ptrTy, %th4, ⟨%hret, %heval, %hinb, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, ptrTy, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hinb, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Hexp Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hexp Hpts

end PointerExposeProvenanceWP

/-! ## Section 5: `IntrinsicOp.PointerWithExposedProvenance` -/

section PointerWithExposedProvenanceWP

/-- General disjunctive terminator-level WP rule for `IntrinsicOp.PointerWithExposedProvenance`
supporting any `ret_ptr_ty` with `ret_ptr_ty.metaKind = .None`.
Left branch yields `provenance := none`; right branch consumes `is_exposed p` and yields
`provenance := some p` while returning `is_exposed p`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance_gen {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy ret_ptr_ty th4,
              ⌜ret_ty = .Ptr ret_ptr_ty ∧
                ret_ptr_ty.metaKind = .None ∧
                (.Ptr ret_ptr_ty : Ty).Wf T env.prog ∧
                evalArgs = [(.Int addr, argTy)] ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr ret_ptr_ty) ∗
              ((ptr_valid T env
                  (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none) ret_ptr_ty ∗
                (place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr ret_ptr_ty) -∗ Φ th4)) ∨
               (∃ p, is_exposed (T := T) p ∗
                 ptr_valid T env
                   (({ addr := addr, provenance := some p } :
                     ThinPointer (BasicProvenance Unit)).widen none) ret_ptr_ty ∗
                 (is_exposed (T := T) p -∗
                   place_pts T env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr ret_ptr_ty) -∗ Φ th4)))) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .PointerWithExposedProvenance arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %ret_ptr_ty, %th4, ⟨%hret, %hmk, %hwf, %heval, %hjmp⟩, Huninit, Hdisj⟩
  rcases res2 with ⟨evalArgs, th2⟩
  subst hret heval
  iapply (iwp_evalIntrinsic_ptrWithExposedProvenance SpawnOblig NoErrPost tid (Ms := ⊤)
    th2 env addr argTy ret_ptr_ty hmk)
  icases Hdisj with (⟨Hval, Hcont⟩ | ⟨%p, Hexp, Hval, Hcont⟩)
  · ileft
    iexists th4
    isplitr; · ipureintro; exact ⟨hwf, hjmp⟩
    isplitl [Hval]; · unfold val_valid; iexact Hval
    isplitl [Huninit]; · iexact Huninit
    iexact Hcont
  · iright
    iexists p
    isplitl [Hexp]; · iexact Hexp
    iintro Hexp'
    iexists th4
    isplitr; · ipureintro; exact ⟨hwf, hjmp⟩
    isplitl [Hval]; · unfold val_valid; iexact Hval
    isplitl [Huninit]; · iexact Huninit
    iintro Hpts
    iapply Hcont $$ Hexp' Hpts

/-- Disjunctive terminator-level WP rule for `IntrinsicOp.PointerWithExposedProvenance` at raw
pointer return type `.Ptr (.Raw .None)`, requiring only `SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              ((place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4) ∨
               (∃ p, is_exposed (T := T) p ∗
                 (is_exposed (T := T) p -∗
                   place_pts T env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4)))) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_pointerWithExposedProvenance_gen hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %th4, ⟨%hret, %heval, %hinb, %hjmp⟩, Huninit, Hdisj⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, .Raw .None, th4
  isplitr; · ipureintro; exact ⟨hret, rfl, hwf_ptr, heval, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  icases Hdisj with (Hnone | ⟨%p, Hexp, Hcont⟩)
  · ileft
    isplitr
    · iapply (ptr_valid_rawPtr_of_inBounds env { addr := addr, provenance := none } hinb); itrivial
    iexact Hnone
  · iright
    iexists p
    isplitl [Hexp]; · iexact Hexp
    isplitr
    · iapply (ptr_valid_rawPtr_of_inBounds env { addr := addr, provenance := some p } hinb); itrivial
    iexact Hcont

/-- Branch 1 (`provenance := none`) terminator-level WP rule for
`IntrinsicOp.PointerWithExposedProvenance`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance_none {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (place_pts T env ret_place (.own 1)
                (.Ptr (({ addr := addr, provenance := none } :
                  ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_pointerWithExposedProvenance hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_ptr Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %th4, %hpure, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Huninit]; · iexact Huninit
  ileft; iexact Hcont

/-- Branch 2 (`provenance := some p`, given `is_exposed p`) terminator-level WP rule for
`IntrinsicOp.PointerWithExposedProvenance`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance_exposed {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy p th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              is_exposed (T := T) p ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (is_exposed (T := T) p -∗
                place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some p } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_pointerWithExposedProvenance hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_ptr Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %p, %th4, %hpure, Hexp, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Huninit]; · iexact Huninit
  iright; iexists p
  isplitl [Hexp]; · iexact Hexp
  iexact Hcont

/-- General disjunctive CFG-region WP rule for `IntrinsicOp.PointerWithExposedProvenance`
supporting any `ret_ptr_ty` with `ret_ptr_ty.metaKind = .None`. -/
theorem cfg_region_wp_pointerWithExposedProvenance_gen {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy ret_ptr_ty th4,
              ⌜ret_ty = .Ptr ret_ptr_ty ∧
                ret_ptr_ty.metaKind = .None ∧
                (.Ptr ret_ptr_ty : Ty).Wf T env.prog ∧
                evalArgs = [(.Int addr, argTy)] ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr ret_ptr_ty) ∗
              ((ptr_valid T env
                  (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none) ret_ptr_ty ∗
                (place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr ret_ptr_ty) -∗
                  cfg_region_wp env TermPost tid exits th4)) ∨
               (∃ p, is_exposed (T := T) p ∗
                 ptr_valid T env
                   (({ addr := addr, provenance := some p } :
                     ThinPointer (BasicProvenance Unit)).widen none) ret_ptr_ty ∗
                 (is_exposed (T := T) p -∗
                   place_pts T env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr ret_ptr_ty) -∗
                   cfg_region_wp env TermPost tid exits th4)))) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance_gen hwide (threadWP env TermPost) TermPost
    tid _ env arguments ret_expr nb _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %ret_ptr_ty, %th4, ⟨%hret, %hmk, %hwf, %heval, %hjmp, %hst⟩,
    Huninit, Hdisj⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, ret_ptr_ty, th4
  isplitr; · ipureintro; exact ⟨hret, hmk, hwf, heval, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  icases Hdisj with (⟨Hval, Hcont⟩ | ⟨%p, Hexp, Hval, Hcont⟩)
  · ileft
    isplitl [Hval]; · iexact Hval
    iintro Hpts
    isplitr; · ipureintro; exact hst
    iapply Hcont $$ Hpts
  · iright
    iexists p
    isplitl [Hexp]; · iexact Hexp
    isplitl [Hval]; · iexact Hval
    iintro Hexp' Hpts
    isplitr; · ipureintro; exact hst
    iapply Hcont $$ Hexp' Hpts

/-- Disjunctive CFG-region WP rule for `IntrinsicOp.PointerWithExposedProvenance` at raw pointer
return type `.Ptr (.Raw .None)`. -/
theorem cfg_region_wp_pointerWithExposedProvenance {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              ((place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                  cfg_region_wp env TermPost tid exits th4) ∨
               (∃ p, is_exposed (T := T) p ∗
                 (is_exposed (T := T) p -∗
                   place_pts T env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                   cfg_region_wp env TermPost tid exits th4)))) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance hwide (threadWP env TermPost) TermPost
    tid _ env arguments ret_expr nb hwf_ptr _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %th4, ⟨%hret, %heval, %hinb, %hjmp, %hst⟩, Huninit, Hdisj⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hinb, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  icases Hdisj with (Hnone | ⟨%p, Hexp, Hcont⟩)
  · ileft
    iintro Hpts
    isplitr; · ipureintro; exact hst
    iapply Hnone $$ Hpts
  · iright
    iexists p
    isplitl [Hexp]; · iexact Hexp
    iintro Hexp' Hpts
    isplitr; · ipureintro; exact hst
    iapply Hcont $$ Hexp' Hpts

/-- Branch 1 (`provenance := none`) CFG-region WP rule for
`IntrinsicOp.PointerWithExposedProvenance`. -/
theorem cfg_region_wp_pointerWithExposedProvenance_none {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (place_pts T env ret_place (.own 1)
                (.Ptr (({ addr := addr, provenance := none } :
                  ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance_none hwide (threadWP env TermPost) TermPost
    tid _ env arguments ret_expr nb hwf_ptr _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %th4, ⟨%hret, %heval, %hinb, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hinb, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- Branch 2 (`provenance := some p`, given `is_exposed p`) CFG-region WP rule for
`IntrinsicOp.PointerWithExposedProvenance`. -/
theorem cfg_region_wp_pointerWithExposedProvenance_exposed {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            iprop(∃ addr argTy p th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              is_exposed (T := T) p ∗
              place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (is_exposed (T := T) p -∗
                place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some p } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance_exposed hwide (threadWP env TermPost) TermPost
    tid _ env arguments ret_expr nb hwf_ptr _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%addr, %argTy, %p, %th4, ⟨%hret, %heval, %hinb, %hjmp, %hst⟩, Hexp, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists addr, argTy, p, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hinb, hjmp⟩
  isplitl [Hexp]; · iexact Hexp
  isplitl [Huninit]; · iexact Huninit
  iintro Hexp' Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hexp' Hpts

end PointerWithExposedProvenanceWP

end LLBC.IrisExt
