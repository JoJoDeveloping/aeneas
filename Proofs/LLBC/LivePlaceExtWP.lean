/-
  Live Place Extended WP Liftings (`LLBC/LivePlaceExtWP.lean`).

  Lifts `LLBC.IrisExt.IntrinsicExtWP` and `LLBC.IrisExt.UnwindExtWP` onto `LLBC`'s
  proportional-`alloc_alive` predicates (`live_place_pts`, `live_place_pts_uninit`,
  `live_place_pts_raw`, `stackSlotTok` from `LLBC.LivePlaceAlgebra`/`LLBC.LivePlaceWP`,
  and `live_dst_place_pts_raw`/`live_dst_place_pts_uninit` from `LLBC.LivePlaceDst`),
  and provides whole-allocation DST heap conversions for `Box<DST>` and Wave 3 `LCfgWP`:

  - Section 1: Whole-allocation DST heap conversions (`live_dst_place_pts_raw_of_whole_alloc`,
    `live_dst_place_pts_uninit_of_whole_alloc`, `live_dst_place_pts_raw_to_whole_alloc`,
    `live_dst_place_pts_uninit_to_whole_alloc`; reusing `live_place_pts_to_whole_alloc` from
    `LLBC.LivePlaceAlgebra`).
  - Section 2: `IntrinsicOp.Allocate` & `IntrinsicOp.Deallocate` lifted to `live_*` +
    `stackSlotTok T id .Heap` (for both sized types and DSTs).
  - Section 3: `IntrinsicOp.RawEq` (non-ZST & ZST), `IntrinsicOp.PointerExposeProvenance`,
    and `IntrinsicOp.PointerWithExposedProvenance` lifted to `live_place_pts` /
    `live_place_pts_uninit`.
  - Section 4: Unwinding (`StartUnwind`, `StopUnwind`, `ResumeUnwind`, `GetUnwindPayload`)
    lifted to `live_place_pts_uninit` / `live_place_pts` / `live_local_slot_res`.
-/
import Proofs.LLBC.LivePlaceDst
import Proofs.LLBC.LivePlaceWP
import Proofs.LLBC.IrisExt.IntrinsicExtWP
import Proofs.LLBC.IrisExt.UnwindExtWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open LLBC.IrisExt

/-! ## Section 1: Whole-Allocation DST Heap Conversions (`Box<DST>` Foundation) -/

section WholeAllocDst

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-- Whole-allocation raw DST conversion from `alloc_info ∗ alloc_alive ∗ alloc_slice_pts`
    into `stackSlotTok ∗ live_dst_place_pts_raw`, uniform for ZST (`sz.bytesNat = 0`) and
    non-ZST (`sz.bytesNat > 0`) and arbitrary `kind : AllocationKind` (including `.Heap`). -/
theorem live_dst_place_pts_raw_of_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (bs : SpecList ByteVal) (ty : Ty) (lay : LayoutStrategy)
    (hlay : ty.layout? T = some lay)
    (hcsz : env.computeSize lay meta? = .ret sz)
    (hcal : env.computeAlign lay meta? = .ret al)
    (hlen : bs.length = sz.bytesNat)
    (hal : al.isAligned ba = true) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, meta?⟩, true⟩
    alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗
        live_dst_place_pts_raw T env p (.own 1) bs ty := by
  intro p
  have hlay_ret : ty.layout T = .ret lay := Ty.layout_eq_ret_of_layout? T ty lay hlay
  have hmk_meta : alloc_info (T := T) id kind ba sz al ⊢@{IProp GF}
      dst_place_meta T env p ty id Size.ZERO := by
    unfold dst_place_meta
    iintro #Hinfo
    iexists kind, ba, sz, al, lay, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, by simp [p, Size.ZERO, Size.bytes], hlay, hlay_ret, hcsz, hcal, hal⟩
    · iexact Hinfo
  by_cases hz : sz.bytesNat = 0
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs
    iintro ⟨#Hinfo, Hal, _⟩
    isplitl [Hal]
    · unfold stackSlotTok
      simp only [hz, ↓reduceIte]
      iframe Hinfo Hal
    · unfold live_dst_place_pts_raw
      iexists id, Size.ZERO, lay, sz, al
      isplitr; · ipureintro; exact ⟨hlay, hcsz, hcal, hlen⟩
      isplitr
      · iapply hmk_meta; iexact Hinfo
      · iapply (live_slice_pts_nil id Size.ZERO (.own 1)).mpr; itrivial
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro ⟨#Hinfo, Hal, Hsl⟩
    ihave ⟨_, Hlive⟩ := (live_slice_pts_of_whole_alloc id kind ba sz al (.own 1) bs hlen hpos).mp $$ [Hal Hsl]
    · isplitr; · iexact Hinfo
      iframe Hal Hsl
    isplitr [Hlive]
    · unfold stackSlotTok
      simp only [hz, ↓reduceIte]
      isplitr; · iexact Hinfo
      itrivial
    · unfold live_dst_place_pts_raw
      iexists id, Size.ZERO, lay, sz, al
      isplitr; · ipureintro; exact ⟨hlay, hcsz, hcal, hlen⟩
      isplitr
      · iapply hmk_meta; iexact Hinfo
      · iexact Hlive

/-- Exact whole-allocation DST conversion from `alloc_info ∗ alloc_alive ∗ alloc_slice_pts` to
    `stackSlotTok ∗ live_dst_place_pts_uninit`, uniform for ZST and non-ZST and arbitrary `kind`. -/
theorem live_dst_place_pts_uninit_of_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (bs : SpecList ByteVal) (ty : Ty) (lay : LayoutStrategy)
    (hlay : ty.layout? T = some lay)
    (hcsz : env.computeSize lay meta? = .ret sz)
    (hcal : env.computeAlign lay meta? = .ret al)
    (hlen : bs.length = sz.bytesNat)
    (hal : al.isAligned ba = true) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, meta?⟩, true⟩
    alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗
        live_dst_place_pts_uninit T env p (.own 1) ty := by
  intro p
  iintro H
  icases live_dst_place_pts_raw_of_whole_alloc env id kind ba sz al meta? bs ty lay
      hlay hcsz hcal hlen hal $$ H with ⟨Htok, Hraw⟩
  isplitl [Htok]; · iexact Htok
  iapply live_dst_place_pts_raw_to_uninit; iexact Hraw

/-- Converse whole-allocation DST conversion from `stackSlotTok ∗ live_dst_place_pts_raw` back
    to `⌜bs.length = sz.bytesNat⌝ ∗ alloc_info ∗ alloc_alive ∗ alloc_slice_pts`, uniform for
    ZST (`sz.bytesNat = 0`) and non-ZST (`sz.bytesNat > 0`). -/
theorem live_dst_place_pts_raw_to_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (bs : SpecList ByteVal) (ty : Ty) (lay : LayoutStrategy)
    (hlay : ty.layout? T = some lay)
    (hcsz : env.computeSize lay meta? = .ret sz) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, meta?⟩, true⟩
    stackSlotTok T id kind ba sz al ∗
      live_dst_place_pts_raw T env p (.own 1) bs ty ⊢@{IProp GF}
      ⌜bs.length = sz.bytesNat⌝ ∗
      alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  intro p
  unfold stackSlotTok live_dst_place_pts_raw
  iintro ⟨⟨#Hinfo, Htok_al⟩, ⟨%id', %off', %lay', %sz', %al', %hp, #Hm, Hsl⟩⟩
  iunfold dst_place_meta at Hm
  icases Hm with ⟨%k', %ba', %asz', %aal', %lay_m, %sz_m, %al_m, %hp_m, #Hinfo'⟩
  have hid : id = id' := by
    have h1 : p.ptr.thin_pointer.provenance = some (id', ()) := hp_m.2.1
    simp only [p] at h1
    cases h1; rfl
  rcases hid with rfl
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' sz asz' al aal' $$ Hinfo Hinfo'
  obtain ⟨hk, hba, hsz, hal⟩ := heq
  subst k'; subst ba'; subst asz'; subst aal'
  have hlay_eq : lay' = lay := by
    have h1 := hp.1; rw [hlay] at h1; exact (Option.some.inj h1).symm
  subst lay'
  have hsz_eq : sz' = sz := by
    have h1 := hp.2.1; simp only [p] at h1; rw [hcsz] at h1; exact (Specr.ITree.ret.inj h1).symm
  subst sz'
  have hoff0 : off' = Size.ZERO := by
    cases off' with | mk r =>
    have h1 : (r : Int) = ba - ba := by simpa [p, Size.bytes] using hp_m.2.2.1
    congr 1; omega
  subst hoff0
  have hlen : bs.length = sz.bytesNat := hp.2.2.2
  by_cases hz : sz.bytesNat = 0
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs
    ihave Htok_al' := (show (if sz.bytesNat = 0 then alloc_alive (T := T) (GF := GF) id kind sz (.own 1) else emp) ⊢@{IProp GF}
        alloc_alive (T := T) id kind sz (.own 1) from by
      simp only [hz, ↓reduceIte]; exact .rfl) $$ Htok_al
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hinfo
    isplitl [Htok_al']; · iexact Htok_al'
    unfold alloc_slice_pts; itrivial
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    ihave ⟨_, Hal, Hraw_sl⟩ := (live_slice_pts_of_whole_alloc id kind ba sz al (.own 1) bs hlen hpos).mpr $$ [Hsl]
    · isplitr; · iexact Hinfo
      iexact Hsl
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hinfo
    iframe Hal Hraw_sl

/-- Exact converse whole-allocation DST conversion from `stackSlotTok ∗ live_dst_place_pts_uninit`
    back to `∃ bs, ⌜bs.length = sz.bytesNat⌝ ∗ alloc_info ∗ alloc_alive ∗ alloc_slice_pts`,
    uniform for ZST (`sz.bytesNat = 0`) and non-ZST (`sz.bytesNat > 0`). -/
theorem live_dst_place_pts_uninit_to_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (ty : Ty) (lay : LayoutStrategy)
    (hlay : ty.layout? T = some lay)
    (hcsz : env.computeSize lay meta? = .ret sz) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, meta?⟩, true⟩
    stackSlotTok T id kind ba sz al ∗
      live_dst_place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      ∃ bs : SpecList ByteVal,
        ⌜bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id kind ba sz al ∗
        alloc_alive (T := T) id kind sz (.own 1) ∗
        alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  intro p
  unfold live_dst_place_pts_uninit
  iintro ⟨Htok, ⟨%bs, Hraw⟩⟩
  iexists bs
  iapply live_dst_place_pts_raw_to_whole_alloc env id kind ba sz al meta? bs ty lay hlay hcsz
  iframe Htok Hraw

private theorem place_widen_eq (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId)
    (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (hprov : ptr.provenance = some (id, ())) :
    ({ ptr := ptr.widen meta?, aligned := true } : MrPlace) =
      ⟨⟨⟨ptr.addr, some (id, ())⟩, meta?⟩, true⟩ := by
  rcases ptr with ⟨addr, prov⟩
  simp only [ThinPointer.widen] at hprov ⊢
  subst hprov; rfl

private theorem live_place_pts_uninit_to_whole_alloc_ptr (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (sz : Size) (al : Align) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    stackSlotTok T id kind ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      ∃ bs : SpecList ByteVal,
        ⌜bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id kind ptr.addr sz al ∗
        alloc_alive (T := T) id kind sz (.own 1) ∗
        alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  rw [place_widen_eq ptr id none hprov]
  exact live_place_pts_uninit_to_whole_alloc env id kind ptr.addr sz al ty hlay

private theorem live_dst_place_pts_uninit_to_whole_alloc_ptr (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (sz : Size) (al : Align)
    (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (ty : Ty) (lay : LayoutStrategy)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some lay)
    (hcsz : env.computeSize lay meta? = .ret sz) :
    stackSlotTok T id kind ptr.addr sz al ∗
      live_dst_place_pts_uninit T env { ptr := ptr.widen meta?, aligned := true } (.own 1) ty ⊢@{IProp GF}
      ∃ bs : SpecList ByteVal,
        ⌜bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id kind ptr.addr sz al ∗
        alloc_alive (T := T) id kind sz (.own 1) ∗
        alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  rw [place_widen_eq ptr id meta? hprov]
  exact live_dst_place_pts_uninit_to_whole_alloc env id kind ptr.addr sz al meta? ty lay hlay hcsz

end WholeAllocDst

/-! ## Section 2: `IntrinsicOp.Allocate` & `IntrinsicOp.Deallocate` Lifted to `live_*` -/

section LiveAllocateDeallocateWP

private theorem ret_place_uninit_to_live {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ret_place : MrPlace) (ty : Ty) (v' : MrValue) :
    live_place_pts_uninit T env ret_place (.own 1) ty ⊢@{IProp GF}
      place_pts_uninit T env ret_place (.own 1) ty ∗
      (place_pts T env ret_place (.own 1) v' ty -∗ live_place_pts T env ret_place (.own 1) v' ty) := by
  iintro Hlive
  icases live_place_pts_uninit_acc_write env ret_place (.own 1) ty $$ Hlive with ⟨Hun, Hclose⟩
  isplitl [Hun]; · iexact Hun
  iintro Hpts
  ihave Hw := BI.and_elim_l $$ Hclose
  iapply Hw $$ %v' Hpts

/-- Terminator-level WP rule for `IntrinsicOp.Allocate`, producing
    `stackSlotTok T id .Heap addr size align ∗ live_place_pts_uninit` for a sized type `ty`
    and updating `ret_place` from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_stepTermLang_allocate_live_place_uninit {T : Type} [Target T]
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
            iprop(∃ sizeBytes alignBytes szTy alTy size align ty th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some (.Sized size align) ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                stackSlotTok T id .Heap addr size align -∗
                live_place_pts_uninit T env ⟨⟨⟨addr, some (id, ())⟩, none⟩, true⟩ (.own 1) ty -∗
                live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Allocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_allocate hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_ptr Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hlay, %hsz, %hjmp⟩, Hlive_uninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases live_place_pts_uninit_acc_write env ret_place (.own 1) (.Ptr (.Raw .None)) $$ Hlive_uninit with
    ⟨Huninit, Hclose⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb Hinfo Halive Hslice Hpts
  have hlen : (List.replicate size.bytesNat (AbstractByte.Uninit : ByteVal)).length = size.bytesNat :=
    List.length_replicate
  ihave ⟨Htok, Hheap_uninit⟩ := live_place_pts_uninit_of_whole_alloc env id .Heap addr size align
    (List.replicate size.bytesNat .Uninit) ty hlay hlen hb.2.1 $$ [Hinfo Halive Hslice]
  · rw [show Size.ZERO = ⟨0⟩ from rfl]
    isplitl [Hinfo]; · iexact Hinfo
    iframe Halive Hslice
  ihave Hw := BI.and_elim_l $$ Hclose
  ihave Hpts_live := Hw $$
    %(.Ptr (({ addr := addr, provenance := some (id, ()) } :
      ThinPointer (BasicProvenance Unit)).widen none)) Hpts
  iapply Hcont $$ %id %addr [] Htok Hheap_uninit Hpts_live
  ipureintro; exact hb

/-- CFG-region WP rule for `IntrinsicOp.Allocate`, producing
    `stackSlotTok T id .Heap addr size align ∗ live_place_pts_uninit` for a sized type `ty`
    and updating `ret_place` from `live_place_pts_uninit` to `live_place_pts`. -/
theorem cfg_region_wp_allocate_live_place_uninit {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                stackSlotTok T id .Heap addr size align -∗
                live_place_pts_uninit T env ⟨⟨⟨addr, some (id, ())⟩, none⟩, true⟩ (.own 1) ty -∗
                live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Allocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_allocate_live_place_uninit hwide (threadWP env TermPost) TermPost tid _ env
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
  iintro %id %addr %hb Htok Hheap Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ %id %addr [] Htok Hheap Hpts
  ipureintro; exact hb

/-- DST terminator-level WP rule for `IntrinsicOp.Allocate`, producing
    `stackSlotTok T id .Heap addr size align ∗ live_dst_place_pts_uninit` for any
    (possibly unsized) `ty` with `ty.layout? T = some lay`, `env.computeSize lay meta? = .ret size`,
    and `env.computeAlign lay meta? = .ret align`. -/
theorem iwp_stepTermLang_allocate_live_dst_uninit {T : Type} [Target T]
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
            iprop(∃ sizeBytes alignBytes szTy alTy size align ty lay meta? th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some lay ∧
                env.computeSize lay meta? = .ret size ∧
                env.computeAlign lay meta? = .ret align ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                stackSlotTok T id .Heap addr size align -∗
                live_dst_place_pts_uninit T env ⟨⟨⟨addr, some (id, ())⟩, meta?⟩, true⟩ (.own 1) ty -∗
                live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Allocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_allocate hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_ptr Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %lay, %meta?, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hlay, %hcsz, %hcal, %hsz, %hjmp⟩, Hlive_uninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases live_place_pts_uninit_acc_write env ret_place (.own 1) (.Ptr (.Raw .None)) $$ Hlive_uninit with
    ⟨Huninit, Hclose⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb Hinfo Halive Hslice Hpts
  have hlen : (List.replicate size.bytesNat (AbstractByte.Uninit : ByteVal)).length = size.bytesNat :=
    List.length_replicate
  ihave ⟨Htok, Hheap_uninit⟩ := live_dst_place_pts_uninit_of_whole_alloc env id .Heap addr size align
    meta? (List.replicate size.bytesNat .Uninit) ty lay hlay hcsz hcal hlen hb.2.1 $$
    [Hinfo Halive Hslice]
  · rw [show Size.ZERO = ⟨0⟩ from rfl]
    isplitl [Hinfo]; · iexact Hinfo
    iframe Halive Hslice
  ihave Hw := BI.and_elim_l $$ Hclose
  ihave Hpts_live := Hw $$
    %(.Ptr (({ addr := addr, provenance := some (id, ()) } :
      ThinPointer (BasicProvenance Unit)).widen none)) Hpts
  iapply Hcont $$ %id %addr [] Htok Hheap_uninit Hpts_live
  ipureintro; exact hb

/-- DST CFG-region WP rule for `IntrinsicOp.Allocate`, producing
    `stackSlotTok T id .Heap addr size align ∗ live_dst_place_pts_uninit` for any
    (possibly unsized) `ty`. -/
theorem cfg_region_wp_allocate_live_dst_uninit {T : Type} [Target T]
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
            iprop(∃ sizeBytes alignBytes szTy alTy size align ty lay meta? th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some lay ∧
                env.computeSize lay meta? = .ret size ∧
                env.computeAlign lay meta? = .ret align ∧
                Target.validSize T size = true ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                stackSlotTok T id .Heap addr size align -∗
                live_dst_place_pts_uninit T env ⟨⟨⟨addr, some (id, ())⟩, meta?⟩, true⟩ (.own 1) ty -∗
                live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Allocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_allocate_live_dst_uninit hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_ptr _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %lay, %meta?, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hlay, %hcsz, %hcal, %hsz, %hjmp, %hst⟩, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists sizeBytes, alignBytes, szTy, alTy, size, align, ty, lay, meta?, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hlay, hcsz, hcal, hsz, hjmp⟩
  isplitl [Huninit]; · iexact Huninit
  iintro %id %addr %hb Htok Hheap Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ %id %addr [] Htok Hheap Hpts
  ipureintro; exact hb

/-- Typed terminator-level WP rule for `IntrinsicOp.Deallocate` consuming
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_place_pts_uninit` and storing
    `unitValue` into `ret_place` (`live_place_pts_uninit` → `live_place_pts`). -/
theorem iwp_stepTermLang_deallocate_live_place_uninit {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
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
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
              live_place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (live_place_pts T env ret_place (.own 1) unitValue unitTy -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Deallocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_deallocate hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_unit Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hjmp⟩, Htok, Hun_heap, Hret_live, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases live_place_pts_uninit_to_whole_alloc_ptr env ptr id .Heap size align ty hprov hlay $$
      [Htok Hun_heap] with ⟨%bs, %hlen, Hinfo, Halive, Hslice⟩
  · iframe Htok Hun_heap
  icases ret_place_uninit_to_live env ret_place unitTy unitValue $$ Hret_live with ⟨Huninit, Hret_close⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, bs, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlen, hjmp⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hslice]; · rw [show (⟨0⟩ : Size) = Size.ZERO from rfl]; iexact Hslice
  isplitl [Huninit]; · iexact Huninit
  iintro Hret_pts
  iapply Hcont
  iapply Hret_close $$ Hret_pts

/-- Typed CFG-region WP rule for `IntrinsicOp.Deallocate` consuming
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_place_pts_uninit`. -/
theorem cfg_region_wp_deallocate_live_place_uninit {T : Type} [Target T]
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
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
              live_place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (live_place_pts T env ret_place (.own 1) unitValue unitTy -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Deallocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_deallocate_live_place_uninit hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_unit _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hjmp, %hst⟩, Htok, Hun_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, ty, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlay, hjmp⟩
  isplitl [Htok]; · iexact Htok
  isplitl [Hun_heap]; · iexact Hun_heap
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- Typed terminator-level WP rule for `IntrinsicOp.Deallocate` consuming initialized
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_place_pts`. -/
theorem iwp_stepTermLang_deallocate_live_place {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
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
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
              live_place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (live_place_pts T env ret_place (.own 1) unitValue unitTy -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Deallocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_deallocate_live_place_uninit hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_unit Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %v, %ty, %th4,
    %hpure, Htok, Hpts_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  ihave Hun_heap := live_place_pts_to_uninit env { ptr := ptr.widen none, aligned := true } (.own 1) v ty $$ Hpts_heap
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, ty, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Htok]; · iexact Htok
  isplitl [Hun_heap]; · iexact Hun_heap
  isplitl [Huninit]; · iexact Huninit
  iexact Hcont

/-- Typed CFG-region WP rule for `IntrinsicOp.Deallocate` consuming initialized
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_place_pts`. -/
theorem cfg_region_wp_deallocate_live_place {T : Type} [Target T]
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
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
              live_place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (live_place_pts T env ret_place (.own 1) unitValue unitTy -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Deallocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_deallocate_live_place hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_unit _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %v, %ty, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hjmp, %hst⟩, Htok, Hpts_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, v, ty, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlay, hjmp⟩
  isplitl [Htok]; · iexact Htok
  isplitl [Hpts_heap]; · iexact Hpts_heap
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- DST terminator-level WP rule for `IntrinsicOp.Deallocate` consuming
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_dst_place_pts_uninit` (for `Box<DST>`!). -/
theorem iwp_stepTermLang_deallocate_live_dst_uninit {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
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
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty lay meta? th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some lay ∧
                env.computeSize lay meta? = .ret size ∧
                th2.jumpToBlock nb = .ret th4⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_dst_place_pts_uninit T env { ptr := ptr.widen meta?, aligned := true } (.own 1) ty ∗
              live_place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (live_place_pts T env ret_place (.own 1) unitValue unitTy -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Deallocate arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_deallocate hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_unit Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %lay, %meta?, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hcsz, %hjmp⟩, Htok, Hun_heap, Hret_live, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases live_dst_place_pts_uninit_to_whole_alloc_ptr env ptr id .Heap size align meta? ty lay
      hprov hlay hcsz $$ [Htok Hun_heap] with ⟨%bs, %hlen, Hinfo, Halive, Hslice⟩
  · iframe Htok Hun_heap
  icases ret_place_uninit_to_live env ret_place unitTy unitValue $$ Hret_live with ⟨Huninit, Hret_close⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, bs, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlen, hjmp⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  isplitl [Hslice]; · rw [show (⟨0⟩ : Size) = Size.ZERO from rfl]; iexact Hslice
  isplitl [Huninit]; · iexact Huninit
  iintro Hret_pts
  iapply Hcont
  iapply Hret_close $$ Hret_pts

/-- DST CFG-region WP rule for `IntrinsicOp.Deallocate` consuming
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_dst_place_pts_uninit`. -/
theorem cfg_region_wp_deallocate_live_dst_uninit {T : Type} [Target T]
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
            iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty lay meta? th4,
              ⌜ret_ty = unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some lay ∧
                env.computeSize lay meta? = .ret size ∧
                th2.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_dst_place_pts_uninit T env { ptr := ptr.widen meta?, aligned := true } (.own 1) ty ∗
              live_place_pts_uninit T env ret_place (.own 1) unitTy ∗
              (live_place_pts T env ret_place (.own 1) unitValue unitTy -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Deallocate arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_deallocate_live_dst_uninit hwide (threadWP env TermPost) TermPost tid _ env
    arguments ret_expr nb hwf_unit _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %lay, %meta?, %th4,
    ⟨%hret, %heval, %hsb, %hab, %hprov, %hlay, %hcsz, %hjmp, %hst⟩, Htok, Hun_heap, Huninit, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, ty, lay, meta?, th4
  isplitr; · ipureintro; exact ⟨hret, heval, hsb, hab, hprov, hlay, hcsz, hjmp⟩
  isplitl [Htok]; · iexact Htok
  isplitl [Hun_heap]; · iexact Hun_heap
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

end LiveAllocateDeallocateWP

/-! ## Section 3: `RawEq`, `PointerExposeProvenance`, `PointerWithExposedProvenance` Lifted -/

section LiveRawEqAndProvenanceWP

/-- Typed terminator-level WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2`
    `live_place_pts` assertions, returning both `live_place_pts` back and updating `ret_place`
    from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_stepTermLang_rawEq_live_place_pts {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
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
              live_place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty ∗
              live_place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty ∗
              live_place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (∀ b : Bool,
                ⌜∃ bs1 bs2 raw1 raw2,
                  OptionT.run (ty.decode T bs1) = ITree.ret (some v1) ∧
                  OptionT.run (ty.decode T bs2) = ITree.ret (some v2) ∧
                  bs1.mapM AbstractByte.data = some raw1 ∧
                  bs2.mapM AbstractByte.data = some raw2 ∧
                  b = (raw1 == raw2)⌝ -∗
                live_place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty -∗
                live_place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty -∗
                live_place_pts T env ret_place (.own 1) (.Bool b) .Bool -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .RawEq arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_rawEq_place_pts hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_bool Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align, %ty,
    %dq1, %v1, %dq2, %v2, %th4, %hpure, Hlive1, Hlive2, Hret_live, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases live_place_pts_acc_read env { ptr := leftPtr, aligned := true } dq1 v1 ty $$ Hlive1 with
    ⟨Hpts1, Hclose1⟩
  icases live_place_pts_acc_read env { ptr := rightPtr, aligned := true } dq2 v2 ty $$ Hlive2 with
    ⟨Hpts2, Hclose2⟩
  icases live_place_pts_uninit_acc_write env ret_place (.own 1) .Bool $$ Hret_live with
    ⟨Huninit, Hret_close⟩
  iexists leftPtr, rightPtr, mutbl, pointee, size, align, ty, dq1, v1, dq2, v2, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Hpts1]; · iexact Hpts1
  isplitl [Hpts2]; · iexact Hpts2
  isplitl [Huninit]; · iexact Huninit
  iintro %b %hb Hpts1' Hpts2' Hret_pts
  ihave Hlive1' := Hclose1 $$ Hpts1'
  ihave Hlive2' := Hclose2 $$ Hpts2'
  ihave Hw := BI.and_elim_l $$ Hret_close
  ihave Hret_live' := Hw $$ %(.Bool b) Hret_pts
  iapply Hcont $$ %b [] Hlive1' Hlive2' Hret_live'
  ipureintro; exact hb

/-- Typed CFG-region WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2`
    `live_place_pts` assertions. -/
theorem cfg_region_wp_rawEq_live_place_pts {T : Type} [Target T]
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
              live_place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty ∗
              live_place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty ∗
              live_place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (∀ b : Bool,
                ⌜∃ bs1 bs2 raw1 raw2,
                  OptionT.run (ty.decode T bs1) = ITree.ret (some v1) ∧
                  OptionT.run (ty.decode T bs2) = ITree.ret (some v2) ∧
                  bs1.mapM AbstractByte.data = some raw1 ∧
                  bs2.mapM AbstractByte.data = some raw2 ∧
                  b = (raw1 == raw2)⌝ -∗
                live_place_pts T env { ptr := leftPtr, aligned := true } dq1 v1 ty -∗
                live_place_pts T env { ptr := rightPtr, aligned := true } dq2 v2 ty -∗
                live_place_pts T env ret_place (.own 1) (.Bool b) .Bool -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .RawEq arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_rawEq_live_place_pts hwide (threadWP env TermPost) TermPost tid _ env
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

/-- ZST (`size.isZero = true`) terminator-level WP rule for `IntrinsicOp.RawEq`, updating
    `ret_place` from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_stepTermLang_rawEq_zst_live {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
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
              live_place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (live_place_pts T env ret_place (.own 1) (.Bool true) .Bool -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .RawEq arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_rawEq_zst hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_bool Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%leftPtr, %rightPtr, %mutbl, %pointee, %size, %align, %th4,
    %hpure, Hret_live, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases ret_place_uninit_to_live env ret_place .Bool (.Bool true) $$ Hret_live with
    ⟨Huninit, Hret_close⟩
  iexists leftPtr, rightPtr, mutbl, pointee, size, align, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  iapply Hcont
  iapply Hret_close $$ Hpts

/-- ZST (`size.isZero = true`) CFG-region WP rule for `IntrinsicOp.RawEq` over `live_place_pts`. -/
theorem cfg_region_wp_rawEq_zst_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) .Bool ∗
              (live_place_pts T env ret_place (.own 1) (.Bool true) .Bool -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .RawEq arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_rawEq_zst_live hwide (threadWP env TermPost) TermPost tid _ env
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

/-- Terminator-level WP rule for `IntrinsicOp.PointerExposeProvenance`, exposing `ptr`'s
    provenance (`is_exposed`) and updating `ret_place` from `live_place_pts_uninit` to
    `live_place_pts`. -/
theorem iwp_stepTermLang_pointerExposeProvenance_live {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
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
              live_place_pts_uninit T env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
              ((match ptr.provenance with
                | none => (emp : IProp GF)
                | some p => is_exposed (T := T) p) -∗
                live_place_pts T env ret_place (.own 1) (.Int ptr.addr) (.Int (IntType.usizeTy T)) -∗
                Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerExposeProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_pointerExposeProvenance hwide SpawnOblig TermPost tid self env
    arguments ret_expr nb hwf_usize Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 ⟨%ptr, %ptrTy, %th4, %hpure, Hret_live, Hcont⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases ret_place_uninit_to_live env ret_place (.Int (IntType.usizeTy T)) (.Int ptr.addr) $$
    Hret_live with ⟨Huninit, Hret_close⟩
  iexists ptr, ptrTy, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Huninit]; · iexact Huninit
  iintro Hexp Hpts
  iapply Hcont $$ Hexp
  iapply Hret_close $$ Hpts

/-- CFG-region WP rule for `IntrinsicOp.PointerExposeProvenance` over `live_place_pts`. -/
theorem cfg_region_wp_pointerExposeProvenance_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
              ((match ptr.provenance with
                | none => (emp : IProp GF)
                | some p => is_exposed (T := T) p) -∗
                live_place_pts T env ret_place (.own 1) (.Int ptr.addr) (.Int (IntType.usizeTy T)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerExposeProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerExposeProvenance_live hwide (threadWP env TermPost) TermPost tid _ env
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

/-- Disjunctive terminator-level WP rule for `IntrinsicOp.PointerWithExposedProvenance` at
    `.Ptr (.Raw .None)`, updating `ret_place` from `live_place_pts_uninit` to `live_place_pts`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              ((live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4) ∨
               (∃ p, is_exposed (T := T) p ∗
                 (is_exposed (T := T) p -∗
                   live_place_pts T env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4)))) }} }}) :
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
  iintro %res2 ⟨%addr, %argTy, %th4, %hpure, Hret_live, Hdisj⟩
  rcases res2 with ⟨evalArgs, th2⟩
  icases live_place_pts_uninit_acc_write env ret_place (.own 1) (.Ptr (.Raw .None)) $$ Hret_live with
    ⟨Huninit, Hclose⟩
  iexists addr, argTy, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Huninit]; · iexact Huninit
  icases Hdisj with (Hnone | ⟨%p, Hexp, Hcont⟩)
  · ileft
    iintro Hpts
    iapply Hnone
    ihave Hw := BI.and_elim_l $$ Hclose
    iapply Hw $$
      %(.Ptr (({ addr := addr, provenance := none } :
        ThinPointer (BasicProvenance Unit)).widen none)) Hpts
  · iright
    iexists p
    isplitl [Hexp]; · iexact Hexp
    iintro Hexp' Hpts
    iapply Hcont $$ Hexp'
    ihave Hw := BI.and_elim_l $$ Hclose
    iapply Hw $$
      %(.Ptr (({ addr := addr, provenance := some p } :
        ThinPointer (BasicProvenance Unit)).widen none)) Hpts

/-- Branch 1 (`provenance := none`) terminator-level WP rule for
    `IntrinsicOp.PointerWithExposedProvenance` over `live_place_pts`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance_none_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (live_place_pts T env ret_place (.own 1)
                (.Ptr (({ addr := addr, provenance := none } :
                  ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_pointerWithExposedProvenance_live hwide SpawnOblig TermPost tid self env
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
    `IntrinsicOp.PointerWithExposedProvenance` over `live_place_pts`. -/
theorem iwp_stepTermLang_pointerWithExposedProvenance_exposed_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (is_exposed (T := T) p -∗
                live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some p } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗ Φ th4)) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_pointerWithExposedProvenance_live hwide SpawnOblig TermPost tid self env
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

/-- Disjunctive CFG-region WP rule for `IntrinsicOp.PointerWithExposedProvenance` over
    `live_place_pts`. -/
theorem cfg_region_wp_pointerWithExposedProvenance_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              ((live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                  cfg_region_wp env TermPost tid exits th4) ∨
               (∃ p, is_exposed (T := T) p ∗
                 (is_exposed (T := T) p -∗
                   live_place_pts T env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                   cfg_region_wp env TermPost tid exits th4)))) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance_live hwide (threadWP env TermPost) TermPost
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
    `IntrinsicOp.PointerWithExposedProvenance` over `live_place_pts`. -/
theorem cfg_region_wp_pointerWithExposedProvenance_none_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (live_place_pts T env ret_place (.own 1)
                (.Ptr (({ addr := addr, provenance := none } :
                  ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance_none_live hwide (threadWP env TermPost) TermPost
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
    `IntrinsicOp.PointerWithExposedProvenance` over `live_place_pts`. -/
theorem cfg_region_wp_pointerWithExposedProvenance_exposed_live {T : Type} [Target T]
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
              live_place_pts_uninit T env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (is_exposed (T := T) p -∗
                live_place_pts T env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some p } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                cfg_region_wp env TermPost tid exits th4)) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .PointerWithExposedProvenance arguments ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_pointerWithExposedProvenance_exposed_live hwide (threadWP env TermPost) TermPost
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

end LiveRawEqAndProvenanceWP

/-! ## Section 4: Unwinding (`StartUnwind`, `StopUnwind`, `ResumeUnwind`, `GetUnwindPayload`) -/

section LiveUnwindWP

private theorem live_slot_listSep_to_raw {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (func : Function) :
    ∀ (l : List (LocalName × ThinPointer (BasicProvenance Unit))),
      listSep (live_local_slot_res T env func) l ⊢@{IProp GF}
        listSep (local_slot_res T env func) l
  | [] => .rfl
  | x :: xs => sep_mono (live_local_slot_res_iff env func x).mp (live_slot_listSep_to_raw env func xs)

/-- Terminator-level WP rule for `.Intrinsic .GetUnwindPayload [] ret_expr (some nb)` lifted
    to `live_place_pts_uninit` → `live_place_pts`. -/
theorem iwp_stepTermLang_getUnwindPayload_live {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ret_expr : PlaceExpr) (nb : BbName)
    (ptr_ty : PtrType) (hwf_ptr : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmeta : ptr_ty.metaKind = .None)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        iprop(∃ (payloadPtr : ThinPointer (BasicProvenance Unit)), ∃ th4,
          ⌜ret_ty = .Ptr ptr_ty ∧
            SpecList.last th1.unwind_payloads = some payloadPtr ∧
            th1.jumpToBlock nb = .ret th4⌝ ∗
          val_valid T env (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) ∗
          live_place_pts_uninit T env ret_place (.own 1) (.Ptr ptr_ty) ∗
          (live_place_pts T env ret_place (.own 1) (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) -∗
            Φ th4)) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .GetUnwindPayload [] ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_stepTermLang_getUnwindPayload hwide SpawnOblig TermPost tid self env
    ret_expr nb ptr_ty hwf_ptr hmeta Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%payloadPtr, %th4, %hpure, Hval, Hret_live, Hcont⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  icases ret_place_uninit_to_live env ret_place (.Ptr ptr_ty) (.Ptr (payloadPtr.widen none)) $$
    Hret_live with ⟨Huninit, Hret_close⟩
  iexists payloadPtr, th4
  isplitr; · ipureintro; exact hpure
  isplitl [Hval]; · iexact Hval
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  iapply Hcont
  iapply Hret_close $$ Hpts

/-- CFG-region WP rule for `.Intrinsic .GetUnwindPayload [] ret_expr (some nb)` lifted
    to `live_place_pts_uninit` → `live_place_pts`. -/
theorem cfg_region_wp_getUnwindPayload_live {T : Type} [Target T]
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
    (blk : BasicBlock) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr_ty : PtrType) (hwf_ptr : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmeta : ptr_ty.metaKind = .None)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .GetUnwindPayload [] ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        iprop(∃ (payloadPtr : ThinPointer (BasicProvenance Unit)), ∃ th4,
          ⌜ret_ty = .Ptr ptr_ty ∧
            SpecList.last th1.unwind_payloads = some payloadPtr ∧
            th1.jumpToBlock nb = .ret th4 ∧
            th4.state = .Enabled⌝ ∗
          val_valid T env (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) ∗
          live_place_pts_uninit T env ret_place (.own 1) (.Ptr ptr_ty) ∗
          (live_place_pts T env ret_place (.own 1) (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) -∗
            cfg_region_wp env TermPost tid exits th4)) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .GetUnwindPayload [] ret_expr nb hblk heq hterm P ?_
  iapply (iwp_stepTermLang_getUnwindPayload_live hwide (threadWP env TermPost) TermPost tid _ env
    ret_expr nb ptr_ty hwf_ptr hmeta _ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%payloadPtr, %th4, ⟨%hret, %hlast, %hjmp, %hst⟩, Hval, Huninit, Hcont⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iexists payloadPtr, th4
  isplitr; · ipureintro; exact ⟨hret, hlast, hjmp⟩
  isplitl [Hval]; · iexact Hval
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

/-- Terminator-level WP rule for `Terminator.StartUnwind` (re-exported in `LLBC`). -/
theorem iwp_stepTermLang_startUnwind_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (unwind_payload : ValueExpr) (unwind_block : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env unwind_payload).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, ty), th1) => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
        ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
          ({ th1 with unwind_payloads := SpecList.push th1.unwind_payloads payloadPtr.thin_pointer } :
            Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2⌝ ∗
        Φ th2) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.StartUnwind unwind_payload unwind_block)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} :=
  LLBC.IrisExt.iwp_stepTermLang_startUnwind SpawnOblig TermPost tid self env
    unwind_payload unwind_block Φ P hval

/-- CFG-region WP rule for `Terminator.StartUnwind` (re-exported in `LLBC`). -/
theorem cfg_region_wp_startUnwind_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (unwind_payload : ValueExpr) (unwind_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StartUnwind unwind_payload unwind_block)
    (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env unwind_payload).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((val, ty), th1) => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
        ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
          ({ th1 with unwind_payloads := SpecList.push th1.unwind_payloads payloadPtr.thin_pointer } :
            Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        cfg_region_wp env TermPost tid exits th2) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  LLBC.IrisExt.cfg_region_wp_startUnwind env TermPost tid exits callers fr up blk
    unwind_payload unwind_block hblk heq hterm P hval

/-- Direct `WPi`-premise variant of `cfg_region_wp_startUnwind_live`. -/
theorem cfg_region_wp_startUnwind_wp_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (unwind_payload : ValueExpr) (unwind_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StartUnwind unwind_payload unwind_block) :
    ▷ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env unwind_payload).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((val, ty), th1) => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
        ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
          ({ th1 with unwind_payloads := SpecList.push th1.unwind_payloads payloadPtr.thin_pointer } :
            Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        cfg_region_wp env TermPost tid exits th2) }} ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  LLBC.IrisExt.cfg_region_wp_startUnwind_wp env TermPost tid exits callers fr up blk
    unwind_payload unwind_block hblk heq hterm

/-- Terminator-level WP rule for `Terminator.StopUnwind` (re-exported in `LLBC`). -/
theorem iwp_stepTermLang_stopUnwind_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self th' : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (next_block : BbName)
    (payloadPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (hpop : SpecList.pop self.unwind_payloads = (some payloadPtr, up))
    (hjmp : ({ self with unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock next_block = .ret th') :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env (.StopUnwind next_block)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = th'⌝ }} :=
  LLBC.IrisExt.iwp_stepTermLang_stopUnwind SpawnOblig TermPost tid self th' env
    next_block payloadPtr up hpop hjmp

/-- Terminator-level WP rule for `Terminator.StopUnwind` when `unwind_payloads` is empty. -/
theorem iwp_stepTermLang_stopUnwind_empty_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (next_block : BbName)
    (hempty : (SpecList.pop self.unwind_payloads).1 = none)
    (Φ : Thread (BasicMem T) → IProp GF) :
    TermPost (.Ub "StopUnwind: the payload stack is empty") ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env (.StopUnwind next_block)).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} :=
  LLBC.IrisExt.iwp_stepTermLang_stopUnwind_empty SpawnOblig TermPost tid self env
    next_block hempty Φ

/-- CFG-region WP rule for `Terminator.StopUnwind` (re-exported in `LLBC`). -/
theorem cfg_region_wp_stopUnwind_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (payloadPtr : ThinPointer (BasicProvenance Unit))
    (blk : BasicBlock) (next_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StopUnwind next_block) :
    ▷ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr.jumpToBlock next_block], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up ++ [payloadPtr] } :=
  LLBC.IrisExt.cfg_region_wp_stopUnwind env TermPost tid exits callers fr up payloadPtr
    blk next_block hblk heq hterm

/-- CFG-region WP rule for `Terminator.StopUnwind` when `unwind_payloads` is empty. -/
theorem cfg_region_wp_stopUnwind_empty_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (blk : BasicBlock) (next_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StopUnwind next_block) :
    ▷ TermPost (.Ub "StopUnwind: the payload stack is empty") ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := [] } :=
  LLBC.IrisExt.cfg_region_wp_stopUnwind_empty env TermPost tid exits callers fr blk next_block
    hblk heq hterm

/-- Terminator-level WP rule for `Terminator.ResumeUnwind` (`on_unwind = some uwBb`) lifted
    to `live_local_slot_res` using `iwp_teardownLocalsLang_live`. -/
theorem iwp_stepTermLang_resumeUnwind_goto_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T))
    (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (th' : Thread (BasicMem T))
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr)
    (hjmp : ({ stack := callers, state := st, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock uwBb = .ret th') :
    listSep (live_local_slot_res T env fr.func) fr.locals.entries ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .ResumeUnwind).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = th'⌝ }} := by
  iintro Hlocs
  iapply LLBC.IrisExt.iwp_stepTermLang_resumeUnwind_goto SpawnOblig TermPost tid callers fr st up
    env nb uwBb caller_ret_ptr th' hpop hjmp
  iapply (live_slot_listSep_to_raw env fr.func); iexact Hlocs

/-- CFG-region WP rule for `Terminator.ResumeUnwind` (`on_unwind = some uwBb`) lifted
    to `live_local_slot_res`. -/
theorem cfg_region_wp_resumeUnwind_goto_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr) :
    ▷ (listSep (live_local_slot_res T env fr.func) fr.locals.entries ∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [caller_fr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply LLBC.IrisExt.cfg_region_wp_resumeUnwind_goto env TermPost tid exits
    caller_fr fr callers up blk nb uwBb caller_ret_ptr hblk heq hterm hpop
  inext
  icases Hpre with ⟨Hlocs, Hcont⟩
  isplitl [Hlocs]
  · iapply (live_slot_listSep_to_raw env fr.func); iexact Hlocs
  · iexact Hcont

/-- Terminator-level WP rule for `Terminator.ResumeUnwind` (`on_unwind = none`) lifted
    to `live_local_slot_res`. -/
theorem iwp_stepTermLang_resumeUnwind_abort_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T))
    (nb : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (Φ : Thread (BasicMem T) → IProp GF)
    (hpop : fr.stack_pop_action = .BackToCaller nb none caller_ret_ptr) :
    listSep (live_local_slot_res T env fr.func) fr.locals.entries ∗
      TermPost (.Ub "unwinding from a function where the caller did not specify an unwind_block") ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .ResumeUnwind).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hlocs, Hterm⟩
  iapply LLBC.IrisExt.iwp_stepTermLang_resumeUnwind_abort SpawnOblig TermPost tid
    callers fr st up env nb caller_ret_ptr Φ hpop
  isplitl [Hlocs]
  · iapply (live_slot_listSep_to_raw env fr.func); iexact Hlocs
  · iexact Hterm

/-- CFG-region WP rule for `Terminator.ResumeUnwind` (`on_unwind = none`) lifted
    to `live_local_slot_res`. -/
theorem cfg_region_wp_resumeUnwind_abort_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller nb none caller_ret_ptr) :
    ▷ (listSep (live_local_slot_res T env fr.func) fr.locals.entries ∗
        TermPost (.Ub "unwinding from a function where the caller did not specify an unwind_block")) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply LLBC.IrisExt.cfg_region_wp_resumeUnwind_abort env TermPost tid exits
    callers fr up blk nb caller_ret_ptr hblk heq hterm hpop
  inext
  icases Hpre with ⟨Hlocs, Hterm⟩
  isplitl [Hlocs]
  · iapply (live_slot_listSep_to_raw env fr.func); iexact Hlocs
  · iexact Hterm

/-- Terminator-level WP rule for `Terminator.ResumeUnwind` (`stack_pop_action = .BottomOfStack`)
    lifted to `live_local_slot_res`. -/
theorem iwp_stepTermLang_resumeUnwind_bottom_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T))
    (Φ : Thread (BasicMem T) → IProp GF)
    (hpop : fr.stack_pop_action = .BottomOfStack) :
    listSep (live_local_slot_res T env fr.func) fr.locals.entries ∗
      TermPost (.Ub "the function at the bottom of the stack must not unwind") ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .ResumeUnwind).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hlocs, Hterm⟩
  iapply LLBC.IrisExt.iwp_stepTermLang_resumeUnwind_bottom SpawnOblig TermPost tid
    callers fr st up env Φ hpop
  isplitl [Hlocs]
  · iapply (live_slot_listSep_to_raw env fr.func); iexact Hlocs
  · iexact Hterm

/-- CFG-region WP rule for `Terminator.ResumeUnwind` (`stack_pop_action = .BottomOfStack`)
    lifted to `live_local_slot_res`. -/
theorem cfg_region_wp_resumeUnwind_bottom_live {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BottomOfStack) :
    ▷ (listSep (live_local_slot_res T env fr.func) fr.locals.entries ∗
        TermPost (.Ub "the function at the bottom of the stack must not unwind")) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply LLBC.IrisExt.cfg_region_wp_resumeUnwind_bottom env TermPost tid exits
    callers fr up blk hblk heq hterm hpop
  inext
  icases Hpre with ⟨Hlocs, Hterm⟩
  isplitl [Hlocs]
  · iapply (live_slot_listSep_to_raw env fr.func); iexact Hlocs
  · iexact Hterm

end LiveUnwindWP

end LLBC
