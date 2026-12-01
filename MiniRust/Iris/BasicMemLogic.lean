import MiniRust.Iris.BasicMemHeap

/-!
# BasicMemory & Split-Step Race Handler Soundness in Iris (`IProp GF`)

This file proves:
1. `basicMem_handler_sound`: `StatefulHandlerSound` for `basicMem_iHandler T` against
   `SharedMem.handleMemCastReq` (including invariant-opening `.Atomic` loads/stores and
   `.atomicRmw` CAS/FetchAndOp).
2. `raceMem_handler_sound`: `StatefulHandlerSound` for `raceMem_iHandler T` against
   `SharedMem.handleRaceMemCastReq` (`beginNaStore`, `beginNaStoreUnwrap`, `beginNaLoad`,
   `endAccess`, and all `.base` / `CastReq` ops).
3. `iwp_expandNonAtomic`: lifts any `lang_iHandler` WP to `raceLang_iHandler` over
   `expandNonAtomic t`, so all existing `LangWP` / `ConcLangWP` proofs carry over unchanged.
4. `Machine.new` initialization helpers (`iwp_basicMem_allocate_init`, `iwp_basicMem_storeUnwrap_init`).
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

section PerRequestSoundness

theorem basicMem_sound_retagPtr (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (fe : Unit) (ptr : Pointer (BasicProvenance Unit))
    (ptrTy : PtrType) (fnEntry implicitWrites : Bool)
    (vtableLookup : ThinPointer (BasicProvenance Unit) → PanicM VTable)
    (Φ : Pointer (BasicProvenance Unit) × Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗
        (basicMem_iHandler T LeakPost).handle (.inl (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  change iprop(basicMemInterp T shared ∗ Φ (ptr, ())) ⊢
    |={⊤}=> iprop(basicMemInterp T shared ∗ Φ (ptr, ()))
  iintro ⟨Hi, Hφ⟩
  imodintro
  iframe Hi Hφ

theorem basicMem_sound_endCall (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (fe : Unit) (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.endCall fe)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.endCall fe))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  change iprop(basicMemInterp T shared ∗ Φ ()) ⊢
    |={⊤}=> iprop(basicMemInterp T shared ∗ Φ ())
  iintro ⟨Hi, Hφ⟩
  imodintro
  iframe Hi Hφ

theorem basicMem_sound_leakCheck (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (shared : SharedMem (BasicMem T)) (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗
        (basicMem_iHandler T (TermPost .MemoryLeak)).handle (.inl .leakCheck) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl .leakCheck)).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  have hc := basicMem_leakCheck_cases T shared
  change iprop(basicMemInterp T shared ∗ (Φ () ∧ TermPost .MemoryLeak)) ⊢
    iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
      (ITree.bind (ITree.liftPanic shared.mem.leakCheck.run)
        (ExceptT.bindCont fun _ => pure ((), shared)))
      (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r))
  rcases hc with hok | hleak
  · rw [hok]
    change iprop(basicMemInterp T shared ∗ (Φ () ∧ TermPost .MemoryLeak)) ⊢
      |={⊤}=> iprop(basicMemInterp T shared ∗ Φ ())
    iintro ⟨Hi, Hand⟩
    imodintro
    isplitl [Hi]; · iexact Hi
    iapply and_elim_l $$ Hand
  · rw [hleak]
    change iprop(basicMemInterp T shared ∗ (Φ () ∧ TermPost .MemoryLeak)) ⊢
      |={⊤}=> TermPost .MemoryLeak
    iintro ⟨_, Hand⟩
    imodintro
    iapply and_elim_r $$ Hand

theorem basicMem_sound_expose (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inr (.expose ptr)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inr (.expose ptr))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [SharedMem.handleMemCastReq, SharedMem.handleCastReq, basicMem_iHandler, basicMem_handle,
    Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run, ITree.pure, iwp_itree]
  have hstep := basicMem_expose_step T (GF := GF) shared ptr
  cases hprov : ptr.provenance with
  | none =>
    rw [hprov] at hstep
    iintro ⟨Hi, Hh⟩
    iapply BIUpdateFUpdate.fupd_of_bupd
    imod hstep $$ Hi with ⟨Hi', _⟩
    imodintro
    iframe Hi' Hh
  | some p =>
    rw [hprov] at hstep
    iintro ⟨Hi, Hh⟩
    iapply BIUpdateFUpdate.fupd_of_bupd
    imod hstep $$ Hi with ⟨Hi', Hexp⟩
    imodintro
    isplitl [Hi']; { iexact Hi' }
    iapply Hh $$ Hexp

theorem basicMem_sound_int2ptr (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (addr : Int)
    (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inr (.int2ptr addr)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inr (.int2ptr addr))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleCastReq IntPtrCast.int2ptr
    basicMem_iHandler basicMem_handle
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, Pure.pure,
    ExceptT.pure, ITree.pure, ITree.bind, Functor.map, Function.comp, predictOptProv]
  dsimp only [iwp_itree, base_iHandler]
  iintro ⟨Hi, Hdisj⟩
  imodintro
  icases Hdisj with (Hnone | Hsome)
  · iexists ⟨none, rfl⟩
    imodintro
    iframe Hi Hnone
  · icases Hsome with ⟨%p, #Hexp, Hk⟩
    ihave %hcont := basicMem_exposed_lookup T shared p $$ Hi Hexp
    iexists ⟨some p, hcont⟩
    imodintro
    isplitl [Hi]; { iexact Hi }
    iapply Hk $$ Hexp

private theorem handleMemCastReq_allocate_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align)
    (hsz : Target.validSize T size = true) :
    let distr : IntDistribution := { start := 1, «end» := (2 : Int) ^ (Target.ptrSize T).bits.toNat, divisor := align.bytes }
    let pred : Int → Bool := fun addr =>
      if addr ≤ 0 then false
      else if !(align.isAligned addr) then false
      else if !(SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T)) then false
      else if shared.mem.memory.allocations.any (fun a => a.live && a.overlaps addr size) then false
      else true
    let id : AllocId := ⟨shared.mem.memory.allocations.len⟩
    (SharedMem.handleMemCastReq shared (.inl (.allocate kind size align))).run =
      .vis (.pick .int (some distr) pred) (fun x =>
        let alloc : Allocation Unit Unit :=
          { data := List.replicate size.bytesNat .Uninit, addr := x.val, align := align, kind := kind, live := true, extra := () }
        let mem' : BasicMem T := BasicMemory.mk (shared.mem.memory.allocations.push alloc)
        .ret (.ok ({ addr := x.val, provenance := some (id, ()) },
          { shared with mem := ConcurrentMemory.mk mem' shared.mem.active_accesses shared.mem.next_access_id }))) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
    ConcurrentMemory.allocate Memory.allocate instMemoryBasicMemOfTarget BasicMemory.allocate
  simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pickInt,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, Functor.map, Function.comp, ITree.pure, ITree.bind]
  rfl

theorem basicMem_sound_allocate (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align)
    (Φ : ThinPointer (BasicProvenance Unit) → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.allocate kind size align)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.allocate kind size align))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [basicMem_iHandler, basicMem_handle]
  iintro ⟨Hi, %hsz, Hk⟩
  rw [handleMemCastReq_allocate_ret shared kind size align hsz]
  dsimp only [iwp_itree, base_iHandler]
  imodintro
  iintro %x
  have hx := x.2
  dsimp only at hx
  have hpos : 0 < x.1 := by
    by_cases hle : x.1 ≤ 0
    · simp [hle] at hx
    · exact Int.not_le.mp hle
  have hal : align.isAligned x.1 = true := by
    by_cases hle : x.1 ≤ 0
    · simp [hle] at hx
    · cases ha : align.isAligned x.1
      · simp [hle, ha] at hx
      · rfl
  have hib : SpecInt.inBounds (x.1 + size.bytes) .Unsigned (Target.ptrSize T) = true := by
    by_cases hle : x.1 ≤ 0
    · simp [hle] at hx
    · cases ha : align.isAligned x.1
      · simp [hle, ha] at hx
      · cases hi : SpecInt.inBounds (x.1 + size.bytes) .Unsigned (Target.ptrSize T)
        · simp [hle, ha, hi] at hx
        · rfl
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod basicMem_alloc_step T shared kind size align x.1 hpos hal hib $$ Hi with ⟨Hi', #Hinfo, Hfree, Hslice⟩
  imodintro
  isplitl [Hi']; { iexact Hi' }
  ispecialize Hk $$ %⟨shared.mem.memory.allocations.length⟩ %x.1 %⟨hpos, hal, hib⟩ Hinfo Hfree Hslice
  dsimp only [SpecList.len]
  iexact Hk

private theorem handleMemCastReq_deallocate_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (kind : AllocationKind) (size : Size) (align : Align)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hdealloc : (shared.mem.deallocate ptr kind size align).run = .ret (.ok mem')) :
    (SharedMem.handleMemCastReq shared (.inl (.deallocate ptr kind size align))).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.deallocate ptr kind size align).run)
    (ExceptT.bindCont fun m => ITree.ret (Except.ok ((), { shared with mem := m }))) = _
  rw [hdealloc]; rfl

theorem basicMem_sound_deallocate (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (kind : AllocationKind) (size : Size) (align : Align) (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.deallocate ptr kind size align)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.deallocate ptr kind size align))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [basicMem_iHandler, basicMem_handle]
  iintro ⟨Hi, %id, %bs, %⟨hprov, hbs⟩, Hinfo, Hfree, Hslice, Hφ⟩
  iapply fupd_iwp_itree
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod basicMem_dealloc_step T shared ptr kind size align id bs hprov hbs $$ Hi Hinfo Hfree Hslice
    with ⟨%mem', %hdealloc, Hi'⟩
  rw [handleMemCastReq_deallocate_ret shared ptr kind size align hdealloc]
  dsimp only [iwp_itree]
  imodintro; imodintro
  iframe Hi' Hφ

private theorem handleMemCastReq_store_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.atomicStore ptr bytes align).run = .ret (.ok mem')) :
    (SharedMem.handleMemCastReq shared (.inl (.store ptr bytes align atomicity))).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.atomicStore ptr bytes align).run)
    (ExceptT.bindCont fun m => ITree.ret (Except.ok ((), { shared with mem := m }))) = _
  rw [hstore]; rfl

private theorem handleMemCastReq_storeUnwrap_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.atomicStore ptr bytes align).run = .ret (.ok mem')) :
    (SharedMem.handleMemCastReq shared (.inl (.storeUnwrap ptr bytes align atomicity))).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  have hunw : ResultPanicM.unwrapM (shared.mem.atomicStore ptr bytes align) = ITree.ret mem' := by
    unfold ResultPanicM.unwrapM
    change ITree.bind (shared.mem.atomicStore ptr bytes align).run _ = _
    rw [hstore]; rfl
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure, Functor.map]
  rw [hunw]; rfl

private theorem basicMem_store_spec_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Unit → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ basicMem_store_spec T ptr bytes align Φ ==∗
      ∃ mem' : ConcurrentMemory (BasicMem T),
        ⌜(shared.mem.atomicStore ptr bytes align).run = .ret (.ok mem')⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗ Φ () := by
  unfold basicMem_store_spec
  iintro Hi ⟨%hal, Hdisj⟩
  icases Hdisj with (Hnil | Hnon)
  · icases Hnil with ⟨%hnil, Hφ⟩
    subst hnil
    imodintro
    iexists shared.mem
    isplitr
    · ipureintro; exact basicMem_atomicStore_zero T shared ptr align hal
    isplitl [Hi]
    · unfold basicMemInterp; dsimp only; iexact Hi
    · iexact Hφ
  · icases Hnon with ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %⟨hprov, hoff, hlen⟩, Hinfo, Hslice, Hk⟩
    imod basicMem_atomicStore_step T shared ptr bytes align id kind ba asz aal off obs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
      with ⟨%mem', %hstore, Hi', Hslice'⟩
    imodintro
    iexists mem'
    isplitr; { ipureintro; exact hstore }
    isplitl [Hi']; { iexact Hi' }
    iapply Hk $$ Hslice'

theorem basicMem_sound_store (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.store ptr bytes align atomicity)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.store ptr bytes align atomicity))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  cases atomicity with
  | None =>
    dsimp only [basicMem_iHandler, basicMem_handle]
    iintro ⟨Hi, Hs⟩
    iapply fupd_iwp_itree
    iapply BIUpdateFUpdate.fupd_of_bupd
    imod basicMem_store_spec_step T shared ptr bytes align Φ $$ Hi Hs with ⟨%mem', %hstore, Hi', Hφ⟩
    rw [handleMemCastReq_store_ret shared ptr bytes align .None hstore]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi' Hφ
  | Atomic =>
    dsimp only [basicMem_iHandler, basicMem_handle]
    iintro ⟨Hi, %E, Hopen⟩
    iapply fupd_iwp_itree
    imod Hopen with Hs
    imod basicMem_store_spec_step T shared ptr bytes align (fun () => iprop(|={E, ⊤}=> Φ ())) $$ Hi Hs
      with ⟨%mem', %hstore, Hi', Hclose⟩
    imod Hclose with Hφ
    rw [handleMemCastReq_store_ret shared ptr bytes align .Atomic hstore]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi' Hφ

theorem basicMem_sound_storeUnwrap (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.storeUnwrap ptr bytes align atomicity)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.storeUnwrap ptr bytes align atomicity))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  cases atomicity with
  | None =>
    dsimp only [basicMem_iHandler, basicMem_handle]
    iintro ⟨Hi, Hs⟩
    iapply fupd_iwp_itree
    iapply BIUpdateFUpdate.fupd_of_bupd
    imod basicMem_store_spec_step T shared ptr bytes align Φ $$ Hi Hs with ⟨%mem', %hstore, Hi', Hφ⟩
    rw [handleMemCastReq_storeUnwrap_ret shared ptr bytes align .None hstore]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi' Hφ
  | Atomic =>
    dsimp only [basicMem_iHandler, basicMem_handle]
    iintro ⟨Hi, %E, Hopen⟩
    iapply fupd_iwp_itree
    imod Hopen with Hs
    imod basicMem_store_spec_step T shared ptr bytes align (fun () => iprop(|={E, ⊤}=> Φ ())) $$ Hi Hs
      with ⟨%mem', %hstore, Hi', Hclose⟩
    imod Hclose with Hφ
    rw [handleMemCastReq_storeUnwrap_ret shared ptr bytes align .Atomic hstore]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi' Hφ

private theorem size_ne_nil_of_isZero_false {len : Size} {α : Type} {bs : List α}
    (hnz : len.isZero = false) (hlen : bs.length = len.bytesNat) : bs ≠ [] := by
  intro h; rw [h, List.length_nil] at hlen
  have hz : len.isZero = true := by
    unfold Size.isZero; unfold Size.bytesNat at hlen; simp [← hlen]
  simp [hz] at hnz

private theorem handleMemCastReq_load_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align) (atomicity : Atomicity)
    {bs : SpecList (AbstractByte (BasicProvenance Unit))} {mem' : ConcurrentMemory (BasicMem T)}
    (hload : (shared.mem.atomicLoad ptr len align).run = .ret (.ok (bs, mem'))) :
    (SharedMem.handleMemCastReq shared (.inl (.load ptr len align atomicity))).run =
      .ret (.ok (bs, { shared with mem := mem' })) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.atomicLoad ptr len align).run)
    (ExceptT.bindCont fun p => ITree.ret (Except.ok (p.1, { shared with mem := p.2 }))) = _
  rw [hload]; rfl

private theorem basicMem_load_spec_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ basicMem_load_spec T ptr len align Φ -∗
      ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
        ⌜(shared.mem.atomicLoad ptr len align).run = .ret (.ok (bs, shared.mem))⌝ ∗
        basicMemInterp T shared ∗ Φ bs := by
  unfold basicMem_load_spec
  iintro Hi ⟨%hal, Hdisj⟩
  icases Hdisj with (Hz | Hnz)
  · icases Hz with ⟨%hz, Hφ⟩
    iexists []
    isplitr; · ipureintro; exact basicMem_atomicLoad_zero T shared ptr len align hal hz
    iframe Hi Hφ
  · icases Hnz with ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %⟨hprov, hoff, hlen⟩, Hinfo, Hslice, Hk⟩
    have hne := size_ne_nil_of_isZero_false hnz hlen
    ihave ⟨%hload, Hi', Hslice'⟩ :=
      basicMem_atomicLoad_step T shared ptr len align id kind ba asz aal off dq bs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
    iexists bs
    isplitr; · ipureintro; exact hload
    isplitl [Hi']; · iexact Hi'
    iapply Hk $$ Hslice'

theorem basicMem_sound_load (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align) (atomicity : Atomicity)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.load ptr len align atomicity)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.load ptr len align atomicity))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  cases atomicity with
  | None =>
    dsimp only [basicMem_iHandler, basicMem_handle]
    iintro ⟨Hi, Hl⟩
    icases basicMem_load_spec_step T shared ptr len align Φ $$ Hi Hl with ⟨%bs, %hload, Hi', Hφ⟩
    rw [handleMemCastReq_load_ret shared ptr len align .None hload]
    dsimp only [iwp_itree]
    imodintro
    iframe Hi' Hφ
  | Atomic =>
    dsimp only [basicMem_iHandler, basicMem_handle]
    iintro ⟨Hi, %E, Hopen⟩
    iapply fupd_iwp_itree
    imod Hopen with Hl
    icases basicMem_load_spec_step T shared ptr len align (fun bs => iprop(|={E, ⊤}=> Φ bs)) $$ Hi Hl
      with ⟨%bs, %hload, Hi', Hclose⟩
    imod Hclose with Hφ
    rw [handleMemCastReq_load_ret shared ptr len align .Atomic hload]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi' Hφ

private theorem handleMemCastReq_atomicRmw_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    {bs : SpecList (AbstractByte (BasicProvenance Unit))} {mem' : ConcurrentMemory (BasicMem T)}
    (hrmw : (shared.mem.atomicRmw ptr len align f).run = .ret (.ok (bs, mem'))) :
    (SharedMem.handleMemCastReq shared (.inl (.atomicRmw ptr len align f))).run =
      .ret (.ok (bs, { shared with mem := mem' })) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.atomicRmw ptr len align f).run)
    (ExceptT.bindCont fun p => ITree.ret (Except.ok (p.1, { shared with mem := p.2 }))) = _
  rw [hrmw]; rfl

theorem basicMem_sound_atomicRmw (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.atomicRmw ptr len align f)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.atomicRmw ptr len align f))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_atomicRmw_spec]
  iintro ⟨Hi, ⟨%hal, %hnz⟩, %E, Hopen⟩
  iapply fupd_iwp_itree
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %dq, %obs, %nextOpt, ⟨%hprov, %hoff, %hlen, %hf, %hcond⟩, #Hinfo, Hslice, Hclose⟩
  have hne := size_ne_nil_of_isZero_false hnz hlen
  ihave ⟨%hload, Hi', Hslice'⟩ :=
    basicMem_atomicLoad_step T shared ptr len align id kind ba asz aal off dq obs
      hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
  cases nextOpt with
  | none =>
    have hrmw : (shared.mem.atomicRmw ptr len align f).run = .ret (.ok (obs, shared.mem)) := by
      unfold ConcurrentMemory.atomicRmw
      simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
      change ITree.bind (shared.mem.atomicLoad ptr len align).run _ = _
      rw [hload]
      simp only [ITree.bind, ExceptT.bindCont]
      change ITree.bind (f obs).run _ = _
      rw [hf]; rfl
    dsimp only [Option.getD]
    imod Hclose $$ Hslice' with Hφ
    rw [handleMemCastReq_atomicRmw_ret shared ptr len align f hrmw]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi' Hφ
  | some new_bs =>
    obtain ⟨hdq, hnew_len⟩ := hcond
    subst hdq
    have hne_new : new_bs ≠ [] := by
      intro h; rw [h, List.length_nil] at hnew_len
      exact hne (List.eq_nil_of_length_eq_zero hnew_len.symm)
    imod basicMem_atomicStore_step T shared ptr new_bs align id kind ba asz aal off obs
        hal hprov hoff hnew_len hne_new $$ Hi' Hinfo Hslice'
      with ⟨%mem', %hstore, Hi'', Hslice''⟩
    have hrmw : (shared.mem.atomicRmw ptr len align f).run = .ret (.ok (obs, mem')) := by
      unfold ConcurrentMemory.atomicRmw
      simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
      change ITree.bind (shared.mem.atomicLoad ptr len align).run _ = _
      rw [hload]
      simp only [ITree.bind, ExceptT.bindCont]
      change ITree.bind (f obs).run _ = _
      rw [hf]
      simp only [ITree.bind, ExceptT.bindCont]
      change ITree.bind (shared.mem.atomicStore ptr new_bs align).run _ = _
      rw [hstore]; rfl
    dsimp only [Option.getD]
    imod Hclose $$ Hslice'' with Hφ
    rw [handleMemCastReq_atomicRmw_ret shared ptr len align f hrmw]
    dsimp only [iwp_itree]
    imodintro; imodintro
    iframe Hi'' Hφ

private theorem handleMemCastReq_deref_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (hd : (shared.mem.dereferenceable ptr len).run = .ret (.ok ())) :
    (SharedMem.handleMemCastReq shared (.inl (.dereferenceable ptr len))).run =
      .ret (.ok ((), shared)) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.dereferenceable ptr len).run) _ = _
  rw [hd]; rfl

theorem basicMem_sound_dereferenceable (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.dereferenceable ptr len)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.dereferenceable ptr len))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [basicMem_iHandler, basicMem_handle]
  iintro ⟨Hi, Hdisj⟩
  icases Hdisj with (Hz | Hnz)
  · icases Hz with ⟨%hz, Hφ⟩
    have hd0 : (shared.mem.dereferenceable ptr len).run = .ret (.ok ()) := by
      unfold ConcurrentMemory.dereferenceable Memory.dereferenceable
      dsimp only [ExceptT.run]
      change ITree.bind (shared.mem.memory.checkPtr ptr len).run _ = _
      rw [(basicMem_deref_zero T shared ptr len hz).1]; rfl
    rw [handleMemCastReq_deref_ret shared ptr len hd0]
    dsimp only [iwp_itree]
    imodintro
    iframe Hi Hφ
  · icases Hnz with ⟨%hnz, %id, %kind, %ba, %asz, %aal, %dq, %⟨hprov, hge, hle⟩, Hinfo, Halive, Hk⟩
    ihave %hd := basicMem_deref_alive_step T shared ptr len id kind ba asz aal dq hprov hge hle $$ Hi Hinfo Halive
    rw [handleMemCastReq_deref_ret shared ptr len hd.2]
    dsimp only [iwp_itree]
    imodintro
    isplitl [Hi]; { iexact Hi }
    iapply Hk $$ Halive

private theorem list_indexAtM_eq_ret {α : Type} (l : List α) (i : Int)
    (h0 : 0 ≤ i) (hlt : i.toNat < l.length) :
    SpecList.indexAtM l i = .ret (l[i.toNat]'hlt) := by
  unfold SpecList.indexAtM assertM Option.unwrapM
  have hge : decide (i ≥ 0) = true := decide_eq_true h0
  rw [List.getElem?_eq_getElem hlt]
  simp only [hge, ↓reduceIte, Bind.bind, ITree.bind, Pure.pure, ITree.pure]

private theorem handleMemCastReq_isDeref_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    {b : Bool} (hb : shared.mem.isDereferenceable ptr len = .ret b) :
    (SharedMem.handleMemCastReq shared (.inl (.isDereferenceable ptr len))).run =
      .ret (.ok (b, shared)) := by
  unfold SharedMem.handleMemCastReq SharedMem.handleMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure, Functor.map]
  change ITree.bind (ITree.liftPanic (ITree.bind (shared.mem.isDereferenceable ptr len) _)) _ = _
  rw [hb]; rfl

theorem basicMem_sound_isDereferenceable (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (Φ : Bool → IProp GF) :
    iprop(basicMemInterp T shared ∗ (basicMem_iHandler T LeakPost).handle (.inl (.isDereferenceable ptr len)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleMemCastReq shared (.inl (.isDereferenceable ptr len))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [basicMem_iHandler, basicMem_handle]
  iintro ⟨Hi, Hdisj⟩
  icases Hdisj with (Hz | Hrem)
  · icases Hz with ⟨%hz, Hφ⟩
    rw [handleMemCastReq_isDeref_ret shared ptr len (basicMem_deref_zero T shared ptr len hz).2]
    dsimp only [iwp_itree]
    imodintro; iframe Hi Hφ
  · icases Hrem with (Hnone | Hprov)
    · icases Hnone with ⟨%⟨hnz, hnone⟩, Hφ⟩
      have hisd : shared.mem.isDereferenceable ptr len = .ret false := by
        change shared.mem.memory.isDereferenceable ptr len = .ret false
        unfold BasicMemory.isDereferenceable; simp [hnz, hnone]; rfl
      rw [handleMemCastReq_isDeref_ret shared ptr len hisd]
      dsimp only [iwp_itree]
      imodintro; iframe Hi Hφ
    · icases Hprov with ⟨%hnz, %id, %kind, %ba, %asz, %aal, %hprov, Hinfo, Hcase⟩
      icases Hcase with (Hs | Hpure)
      · icases Hs with ⟨%dq, %⟨hge, hle⟩, Halive, Hk⟩
        ihave %hd := basicMem_deref_alive_step T shared ptr len id kind ba asz aal dq hprov hge hle $$ Hi Hinfo Halive
        rw [handleMemCastReq_isDeref_ret shared ptr len hd.1]
        dsimp only [iwp_itree]
        imodintro
        isplitl [Hi]; { iexact Hi }
        iapply Hk $$ Halive
      · ihave %hinfo := basicMem_lookup_info T shared id kind ba asz aal $$ Hi Hinfo
        obtain ⟨h0, hlt, hkind, haddr, hsz, hal⟩ := hinfo
        have hidx := list_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
        let alloc := shared.mem.memory.allocations[id.id.toNat]'hlt
        have hisd_base : shared.mem.isDereferenceable ptr len =
            (if !alloc.live then .ret false
             else if Bool.or (decide (ptr.addr - alloc.addr < 0)) (decide (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes)) then .ret false
             else (do let _ ← (Size.fromBytes (ptr.addr - alloc.addr)).unwrapM "BasicMemory.checkPtr: negative offset"; .ret true)) := by
          change shared.mem.memory.isDereferenceable ptr len = _
          unfold BasicMemory.isDereferenceable
          simp only [hnz, Bool.false_eq_true, ↓reduceIte, hprov, Bind.bind]
          rw [hidx]; rfl
        cases hlive : alloc.live
        · have hisd : shared.mem.isDereferenceable ptr len = .ret false := by rw [hisd_base, hlive]; rfl
          rw [handleMemCastReq_isDeref_ret shared ptr len hisd]
          dsimp only [iwp_itree]
          imodintro
          isplitl [Hi]; { iexact Hi }
          ispecialize Hpure $$ %false
          iapply Hpure
          ipureintro; intro hf; cases hf
        · by_cases hb : Bool.or (decide (ptr.addr - alloc.addr < 0)) (decide (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes)) = true
          · have hisd : shared.mem.isDereferenceable ptr len = .ret false := by rw [hisd_base, hlive, hb]; rfl
            rw [handleMemCastReq_isDeref_ret shared ptr len hisd]
            dsimp only [iwp_itree]
            imodintro
            isplitl [Hi]; { iexact Hi }
            ispecialize Hpure $$ %false
            iapply Hpure
            ipureintro; intro hf; cases hf
          · have hbF : Bool.or (decide (ptr.addr - alloc.addr < 0)) (decide (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes)) = false :=
              Bool.eq_false_iff.mpr hb
            have hnb : ¬ (ptr.addr - alloc.addr < 0) ∧ ¬ (ptr.addr - alloc.addr + len.bytes > alloc.size.bytes) := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbF; exact hbF
            have hge0 : 0 ≤ ptr.addr - alloc.addr := Int.not_lt.mp hnb.1
            have hle_sz : ptr.addr - alloc.addr + len.bytes ≤ alloc.size.bytes := Int.not_lt.mp hnb.2
            have hfrom : Size.fromBytes (ptr.addr - alloc.addr) = some ⟨(ptr.addr - alloc.addr).toNat⟩ := by
              unfold Size.fromBytes; simp only [Int.not_lt.mpr hge0, ↓reduceIte]
            have hisd : shared.mem.isDereferenceable ptr len = .ret true := by
              rw [hisd_base, hlive, hbF]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.unwrapM, hfrom]; rfl
            rw [handleMemCastReq_isDeref_ret shared ptr len hisd]
            dsimp only [iwp_itree]
            imodintro
            isplitl [Hi]; { iexact Hi }
            ispecialize Hpure $$ %true
            iapply Hpure
            ipureintro; intro _; rw [← haddr, ← hsz]; exact ⟨hge0, hle_sz⟩

end PerRequestSoundness

section RacePerRequestSoundness

private theorem handleRaceMemCastReq_beginNaStore_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    {tokOpt : Option AccessId} {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.beginNaStore ptr bytes align).run = .ret (.ok (tokOpt, mem'))) :
    (SharedMem.handleRaceMemCastReq shared (.inl (.beginNaStore ptr bytes align))).run =
      .ret (.ok (tokOpt, { shared with mem := mem' })) := by
  unfold SharedMem.handleRaceMemCastReq SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.beginNaStore ptr bytes align).run)
    (ExceptT.bindCont fun p => ITree.ret (Except.ok (p.1, { shared with mem := p.2 }))) = _
  rw [hstore]; rfl

private theorem handleRaceMemCastReq_beginNaStoreUnwrap_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    {tokOpt : Option AccessId} {mem' : ConcurrentMemory (BasicMem T)}
    (hstore : (shared.mem.beginNaStore ptr bytes align).run = .ret (.ok (tokOpt, mem'))) :
    (SharedMem.handleRaceMemCastReq shared (.inl (.beginNaStoreUnwrap ptr bytes align))).run =
      .ret (.ok (tokOpt, { shared with mem := mem' })) := by
  have hunw : ResultPanicM.unwrapM (shared.mem.beginNaStore ptr bytes align) = ITree.ret (tokOpt, mem') := by
    unfold ResultPanicM.unwrapM
    change ITree.bind (shared.mem.beginNaStore ptr bytes align).run _ = _
    rw [hstore]; rfl
  unfold SharedMem.handleRaceMemCastReq SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure, Functor.map]
  rw [hunw]; rfl

private theorem raceMem_beginNaStore_spec_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ raceMem_beginNaStore_spec T ptr bytes align Φ ==∗
      ∃ (tokOpt : Option AccessId) (mem' : ConcurrentMemory (BasicMem T)),
        ⌜(shared.mem.beginNaStore ptr bytes align).run = .ret (.ok (tokOpt, mem'))⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗ Φ tokOpt := by
  unfold raceMem_beginNaStore_spec
  iintro Hi ⟨%hal, Hdisj⟩
  icases Hdisj with (Hnil | Hnon)
  · icases Hnil with ⟨%hnil, Hφ⟩
    subst hnil
    imodintro
    iexists none, shared.mem
    isplitr
    · ipureintro; exact basicMem_beginNaStore_zero T shared ptr align hal
    isplitl [Hi]
    · unfold basicMemInterp; dsimp only; iexact Hi
    · iexact Hφ
  · icases Hnon with ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %⟨hprov, hoff, hlen⟩, Hinfo, Hslice, Hk⟩
    imod basicMem_beginNaStore_step T shared ptr bytes align id kind ba asz aal off obs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
      with ⟨%tok, %mem', %hstore, Hi', Htok⟩
    imodintro
    iexists (some tok), mem'
    isplitr; { ipureintro; exact hstore }
    isplitl [Hi']; { iexact Hi' }
    iapply Hk $$ %tok Htok

theorem raceMem_sound_beginNaStore (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) :
    iprop(basicMemInterp T shared ∗ (raceMem_iHandler T LeakPost).handle (.inl (.beginNaStore ptr bytes align)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleRaceMemCastReq shared (.inl (.beginNaStore ptr bytes align))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [raceMem_iHandler, raceMem_handle]
  iintro ⟨Hi, Hs⟩
  iapply fupd_iwp_itree
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod raceMem_beginNaStore_spec_step T shared ptr bytes align Φ $$ Hi Hs with ⟨%tokOpt, %mem', %hstore, Hi', Hφ⟩
  rw [handleRaceMemCastReq_beginNaStore_ret shared ptr bytes align hstore]
  dsimp only [iwp_itree]
  imodintro; imodintro
  iframe Hi' Hφ

theorem raceMem_sound_beginNaStoreUnwrap (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align)
    (Φ : Option AccessId → IProp GF) :
    iprop(basicMemInterp T shared ∗ (raceMem_iHandler T LeakPost).handle (.inl (.beginNaStoreUnwrap ptr bytes align)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleRaceMemCastReq shared (.inl (.beginNaStoreUnwrap ptr bytes align))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [raceMem_iHandler, raceMem_handle]
  iintro ⟨Hi, Hs⟩
  iapply fupd_iwp_itree
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod raceMem_beginNaStore_spec_step T shared ptr bytes align Φ $$ Hi Hs with ⟨%tokOpt, %mem', %hstore, Hi', Hφ⟩
  rw [handleRaceMemCastReq_beginNaStoreUnwrap_ret shared ptr bytes align hstore]
  dsimp only [iwp_itree]
  imodintro; imodintro
  iframe Hi' Hφ

private theorem handleRaceMemCastReq_beginNaLoad_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    {bs : SpecList (AbstractByte (BasicProvenance Unit))} {tokOpt : Option AccessId}
    {mem' : ConcurrentMemory (BasicMem T)}
    (hload : (shared.mem.beginNaLoad ptr len align).run = .ret (.ok (bs, tokOpt, mem'))) :
    (SharedMem.handleRaceMemCastReq shared (.inl (.beginNaLoad ptr len align))).run =
      .ret (.ok ((bs, tokOpt), { shared with mem := mem' })) := by
  unfold SharedMem.handleRaceMemCastReq SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.beginNaLoad ptr len align).run)
    (ExceptT.bindCont fun p => ITree.ret (Except.ok ((p.1, p.2.1), { shared with mem := p.2.2 }))) = _
  rw [hload]; rfl

theorem raceMem_sound_beginNaLoad (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) × Option AccessId → IProp GF) :
    iprop(basicMemInterp T shared ∗ (raceMem_iHandler T LeakPost).handle (.inl (.beginNaLoad ptr len align)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleRaceMemCastReq shared (.inl (.beginNaLoad ptr len align))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [raceMem_iHandler, raceMem_handle, raceMem_beginNaLoad_spec]
  iintro ⟨Hi, %hal, Hdisj⟩
  icases Hdisj with (Hz | Hnz)
  · icases Hz with ⟨%hz, Hφ⟩
    rw [handleRaceMemCastReq_beginNaLoad_ret shared ptr len align (basicMem_beginNaLoad_zero T shared ptr len align hal hz)]
    dsimp only [iwp_itree]
    imodintro
    iframe Hi Hφ
  · icases Hnz with ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %⟨hprov, hoff, hlen⟩, Hinfo, Hslice, Hk⟩
    have hne := size_ne_nil_of_isZero_false hnz hlen
    iapply fupd_iwp_itree
    iapply BIUpdateFUpdate.fupd_of_bupd
    imod basicMem_beginNaLoad_step T shared ptr len align id kind ba asz aal off dq bs
        hal hprov hoff hlen.symm hne $$ Hi Hinfo Hslice
      with ⟨%hload, Hi', Htok⟩
    rw [handleRaceMemCastReq_beginNaLoad_ret shared ptr len align hload]
    dsimp only [iwp_itree]
    imodintro; imodintro
    isplitl [Hi']; { iexact Hi' }
    iapply Hk $$ %shared.mem.next_access_id Htok

private theorem handleRaceMemCastReq_endAccess_ret {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (tok : AccessId)
    {mem' : ConcurrentMemory (BasicMem T)}
    (hend : (shared.mem.endAccess tok).run = .ret (.ok mem')) :
    (SharedMem.handleRaceMemCastReq shared (.inl (.endAccess tok))).run =
      .ret (.ok ((), { shared with mem := mem' })) := by
  unfold SharedMem.handleRaceMemCastReq SharedMem.handleRaceMemReq
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (ITree.liftPanic (shared.mem.endAccess tok).run)
    (ExceptT.bindCont fun m => ITree.ret (Except.ok ((), { shared with mem := m }))) = _
  rw [hend]; rfl

theorem raceMem_sound_endAccess (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    {LeakPost : IProp GF} {TermPost : TerminationInfo → IProp GF}
    (shared : SharedMem (BasicMem T)) (tok : AccessId) (Φ : Unit → IProp GF) :
    iprop(basicMemInterp T shared ∗ (raceMem_iHandler T LeakPost).handle (.inl (.endAccess tok)) Φ) ⊢
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (SharedMem.handleRaceMemCastReq shared (.inl (.endAccess tok))).run
        (fun (r, shared') => iprop(basicMemInterp T shared' ∗ Φ r)) := by
  dsimp only [raceMem_iHandler, raceMem_handle]
  iintro ⟨Hi, %e, Htok, Hk⟩
  iapply fupd_iwp_itree
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod basicMem_endAccess_step T shared tok e $$ Hi Htok with ⟨%mem', %hend, Hi', Hslice⟩
  rw [handleRaceMemCastReq_endAccess_ret shared tok hend]
  dsimp only [iwp_itree]
  imodintro; imodintro
  isplitl [Hi']; { iexact Hi' }
  iapply Hk $$ Hslice

end RacePerRequestSoundness

section HandlerSoundness

/-- Soundness of `basicMem_iHandler T (TermPost .MemoryLeak)` against `SharedMem.handleMemCastReq`. -/
theorem basicMem_handler_sound (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    StatefulHandlerSound (basicMemInterp T (GF := GF))
      (SharedMem.handleMemCastReq (M := BasicMem T))
      (basicMem_iHandler T (TermPost .MemoryLeak) (GF := GF))
      (base_iHandler (BasicProvenance Unit)) TermPost := by
  intro shared q Φ
  rcases q with (mq | cq)
  · cases mq with
    | allocate kind size align => exact basicMem_sound_allocate T shared kind size align Φ
    | deallocate ptr kind size align => exact basicMem_sound_deallocate T shared ptr kind size align Φ
    | store ptr bytes align atomicity => exact basicMem_sound_store T shared ptr bytes align atomicity Φ
    | storeUnwrap ptr bytes align atomicity => exact basicMem_sound_storeUnwrap T shared ptr bytes align atomicity Φ
    | load ptr len align atomicity => exact basicMem_sound_load T shared ptr len align atomicity Φ
    | atomicRmw ptr len align f => exact basicMem_sound_atomicRmw T shared ptr len align f Φ
    | isDereferenceable ptr len => exact basicMem_sound_isDereferenceable T shared ptr len Φ
    | dereferenceable ptr len => exact basicMem_sound_dereferenceable T shared ptr len Φ
    | retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup =>
      exact basicMem_sound_retagPtr T shared fe ptr ptrTy fnEntry implicitWrites vtableLookup Φ
    | endCall fe => exact basicMem_sound_endCall T shared fe Φ
    | leakCheck => exact basicMem_sound_leakCheck T TermPost shared Φ
  · cases cq with
    | expose ptr => exact basicMem_sound_expose T shared ptr Φ
    | int2ptr addr => exact basicMem_sound_int2ptr T shared addr Φ

/-- Soundness of `raceMem_iHandler T (TermPost .MemoryLeak)` against `SharedMem.handleRaceMemCastReq`. -/
theorem raceMem_handler_sound (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    StatefulHandlerSound (basicMemInterp T (GF := GF))
      (SharedMem.handleRaceMemCastReq (M := BasicMem T))
      (raceMem_iHandler T (TermPost .MemoryLeak) (GF := GF))
      (base_iHandler (BasicProvenance Unit)) TermPost := by
  intro shared q Φ
  rcases q with (rq | cq)
  · cases rq with
    | beginNaStore ptr bytes align => exact raceMem_sound_beginNaStore T shared ptr bytes align Φ
    | beginNaStoreUnwrap ptr bytes align => exact raceMem_sound_beginNaStoreUnwrap T shared ptr bytes align Φ
    | beginNaLoad ptr len align => exact raceMem_sound_beginNaLoad T shared ptr len align Φ
    | endAccess tok => exact raceMem_sound_endAccess T shared tok Φ
    | base mq => exact basicMem_handler_sound T TermPost shared (.inl mq) Φ
  · exact basicMem_handler_sound T TermPost shared (.inr cq) Φ

private theorem step_fupd_intro_top {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    P ⊢ iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> P) := by
  iintro HP
  iapply (fupd_mask_intro (PROP := IProp GF) (E1 := ⊤) (E2 := ∅)
    (fun _ h => absurd h CoPset.mem_empty))
  iintro Hclose
  inext
  imod Hclose
  imodintro
  iexact HP

private theorem expandNaStore_lift (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) (P Q : IProp GF) (hPQ : P ⊢ Q) :
    iprop(|={⊤}=> basicMem_store_spec T ptr bytes align (fun () => P)) ⊢@{IProp GF}
      iprop(|={⊤}=> raceMem_beginNaStore_spec T ptr bytes align (fun
        | some tok => iprop(|={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> |={⊤}=>
            ∃ e : AccessTicket, access_ticket (T := T) tok e ∗
              (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗ Q))
        | none => Q)) := by
  unfold basicMem_store_spec raceMem_beginNaStore_spec
  iintro >⟨%hal, Hdisj⟩
  imodintro
  isplitr; · ipureintro; exact hal
  icases Hdisj with (Hnil | Hnon)
  · icases Hnil with ⟨%hnil, Hk⟩
    ileft; isplitr; · ipureintro; exact hnil
    iapply hPQ $$ Hk
  · icases Hnon with ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %hp, #Hi, Hs, Hk⟩
    iright; isplitr; · ipureintro; exact hne
    iexists id, kind, ba, asz, aal, off, obs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hs]; · iexact Hs
    iintro %tok Htok
    imodintro
    iapply step_fupd_intro_top
    imodintro
    iexists (AccessTicket.mk id off (.own 1) bytes .Store)
    isplitl [Htok]; · iexact Htok
    iintro Hsl'
    iapply hPQ $$ (Hk $$ Hsl')

private theorem expandNaLoad_lift (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (P : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF)
    (R : SpecList (AbstractByte (BasicProvenance Unit)) × Option AccessId → IProp GF)
    (hNone : ∀ bs, P bs ⊢ R (bs, none))
    (hSome : ∀ bs tok, iprop(|={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> |={⊤}=>
        ∃ e : AccessTicket, access_ticket (T := T) tok e ∗
          (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗ P bs)) ⊢ R (bs, some tok)) :
    iprop(|={⊤}=> basicMem_load_spec T ptr len align P) ⊢@{IProp GF}
      iprop(|={⊤}=> raceMem_beginNaLoad_spec T ptr len align R) := by
  unfold basicMem_load_spec raceMem_beginNaLoad_spec
  iintro >⟨%hal, Hdisj⟩
  imodintro
  isplitr; · ipureintro; exact hal
  icases Hdisj with (Hz | Hnz)
  · icases Hz with ⟨%hz, Hk⟩
    ileft; isplitr; · ipureintro; exact hz
    iapply (hNone []) $$ Hk
  · icases Hnz with ⟨%hnz, %id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %hp, #Hi, Hs, Hk⟩
    iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, ba, asz, aal, off, dq, bs
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    isplitl [Hs]; · iexact Hs
    iintro %tok Htok
    iapply (hSome bs tok)
    imodintro
    iapply step_fupd_intro_top
    imodintro
    iexists (AccessTicket.mk id off dq bs .Load)
    isplitl [Htok]; · iexact Htok
    iintro Hsl'
    iapply Hk $$ Hsl'

/-- **Split-Step Non-Atomic Lifting Lemma (`iwp_expandNonAtomic`)**:
Any `lang_iHandler` weakest precondition on `t` automatically lifts to a `raceLang_iHandler`
weakest precondition on `expandNonAtomic t`, transferring non-atomic slice ownership into the
machine's ticket map across `.yield` and reclaiming it at `.endAccess`. -/
theorem iwp_expandNonAtomic (T : Type) [Target T] {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α)) (Φ : α → IProp GF) :
    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost t Φ ⊢
      iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic t) Φ := by
  have hBaseMem : ∀ (mq : MemReq (BasicProvenance Unit) Unit)
      (k : MemResp (BasicProvenance Unit) Unit mq → ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (hexp : expandNonAtomic (M := BasicMem T) (.vis (.inr (.inl mq)) k) =
        .vis (.inr (.inl (.base mq))) (fun r => expandNonAtomic (M := BasicMem T) (k r)))
      (ih : ∀ r, iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (k r) Φ ⊢
        iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (M := BasicMem T) (k r)) Φ),
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (.vis (.inr (.inl mq)) k) Φ ⊢
        iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (M := BasicMem T) (.vis (.inr (.inl mq)) k)) Φ := by
    intro mq k hexp ih
    rw [hexp]
    change iprop(|={⊤}=> (basicMem_iHandler T LeakPost).handle (.inl mq) _) ⊢
      iprop(|={⊤}=> (basicMem_iHandler T LeakPost).handle (.inl mq) _)
    exact BIFUpdate.mono ((basicMem_iHandler T LeakPost).mono_ext (.inl mq) ih)
  induction t with
  | ret res =>
    cases res <;> exact .rfl
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | castq⟩)
    · rw [show expandNonAtomic (M := BasicMem T) (.vis (.inl (.inl bq)) k) =
        .vis (.inl (.inl bq)) (fun r => expandNonAtomic (k r)) from rfl]
      change iprop(|={⊤}=> (base_iHandler (BasicProvenance Unit)).handle bq _) ⊢
        iprop(|={⊤}=> (base_iHandler (BasicProvenance Unit)).handle bq _)
      exact BIFUpdate.mono ((base_iHandler (BasicProvenance Unit)).mono_ext bq ih)
    · rw [show expandNonAtomic (M := BasicMem T) (.vis (.inl (.inr cq)) k) =
        .vis (.inl (.inr (.base cq))) (fun r => expandNonAtomic (k r)) from rfl]
      change iprop(|={⊤}=> H_conc.handle cq _) ⊢ iprop(|={⊤}=> H_conc.handle cq _)
      exact BIFUpdate.mono (H_conc.mono_ext cq ih)
    · cases mq with
      | store ptr bytes align atomicity =>
        cases atomicity with
        | Atomic => exact hBaseMem (.store ptr bytes align .Atomic) k rfl ih
        | None =>
          unfold expandNonAtomic
          change iprop(|={⊤}=> basicMem_store_spec T ptr bytes align (fun () =>
              iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (k ()) Φ)) ⊢
            iprop(|={⊤}=> raceMem_beginNaStore_spec T ptr bytes align (fun tokOpt =>
              iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost
                (match tokOpt with
                 | some tok => .vis (.inl (.inr .yield)) fun () =>
                     .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
                 | none => expandNonAtomic (k ())) Φ))
          have hcont : (fun tokOpt : Option AccessId =>
              iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost
                (match tokOpt with
                 | some tok => .vis (.inl (.inr .yield)) fun () =>
                     .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
                 | none => expandNonAtomic (k ())) Φ) =
              (fun tokOpt : Option AccessId =>
                match tokOpt with
                | some tok => iprop(|={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> |={⊤}=>
                    ∃ e : AccessTicket, access_ticket (T := T) tok e ∗
                      (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗
                        iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (k ())) Φ))
                | none => iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (k ())) Φ) := by
            funext tokOpt; cases tokOpt <;> rfl
          rw [hcont]
          exact expandNaStore_lift T ptr bytes align _ _ (ih ())
      | storeUnwrap ptr bytes align atomicity =>
        cases atomicity with
        | Atomic => exact hBaseMem (.storeUnwrap ptr bytes align .Atomic) k rfl ih
        | None =>
          unfold expandNonAtomic
          change iprop(|={⊤}=> basicMem_store_spec T ptr bytes align (fun () =>
              iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (k ()) Φ)) ⊢
            iprop(|={⊤}=> raceMem_beginNaStore_spec T ptr bytes align (fun tokOpt =>
              iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost
                (match tokOpt with
                 | some tok => .vis (.inl (.inr .yield)) fun () =>
                     .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
                 | none => expandNonAtomic (k ())) Φ))
          have hcont : (fun tokOpt : Option AccessId =>
              iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost
                (match tokOpt with
                 | some tok => .vis (.inl (.inr .yield)) fun () =>
                     .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k ())
                 | none => expandNonAtomic (k ())) Φ) =
              (fun tokOpt : Option AccessId =>
                match tokOpt with
                | some tok => iprop(|={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> |={⊤}=>
                    ∃ e : AccessTicket, access_ticket (T := T) tok e ∗
                      (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗
                        iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (k ())) Φ))
                | none => iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (k ())) Φ) := by
            funext tokOpt; cases tokOpt <;> rfl
          rw [hcont]
          exact expandNaStore_lift T ptr bytes align _ _ (ih ())
      | load ptr len align atomicity =>
        cases atomicity with
        | Atomic => exact hBaseMem (.load ptr len align .Atomic) k rfl ih
        | None =>
          unfold expandNonAtomic
          change iprop(|={⊤}=> basicMem_load_spec T ptr len align (fun bytes =>
              iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (k bytes) Φ)) ⊢
            iprop(|={⊤}=> raceMem_beginNaLoad_spec T ptr len align (fun (bytes, tokOpt) =>
              iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost
                (match tokOpt with
                 | some tok => .vis (.inl (.inr .yield)) fun () =>
                     .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k bytes)
                 | none => expandNonAtomic (k bytes)) Φ))
          refine expandNaLoad_lift T ptr len align
            (fun bytes => iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (k bytes) Φ)
            (fun (bytes, tokOpt) =>
              iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost
                (match tokOpt with
                 | some tok => .vis (.inl (.inr .yield)) fun () =>
                     .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k bytes)
                 | none => expandNonAtomic (k bytes)) Φ)
            (fun bs => ih bs) (fun bs tok => ?_)
          change iprop(|={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> |={⊤}=>
              ∃ e : AccessTicket, access_ticket (T := T) tok e ∗
                (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗
                  iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (k bs) Φ)) ⊢
            iprop(|={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> |={⊤}=>
              ∃ e : AccessTicket, access_ticket (T := T) tok e ∗
                (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗
                  iwp_itree (raceLang_iHandler T H_conc LeakPost) TermPost (expandNonAtomic (k bs)) Φ))
          iintro >Hupd
          imodintro
          iapply step_fupd_wand $$ Hupd
          iintro >⟨%e, Htok, Hw⟩
          imodintro
          iexists e
          isplitl [Htok]; · iexact Htok
          iintro Hsl
          iapply (ih bs) $$ (Hw $$ Hsl)
      | allocate kind size align => exact hBaseMem (.allocate kind size align) k rfl ih
      | deallocate ptr kind size align => exact hBaseMem (.deallocate ptr kind size align) k rfl ih
      | atomicRmw ptr len align f => exact hBaseMem (.atomicRmw ptr len align f) k rfl ih
      | isDereferenceable ptr len => exact hBaseMem (.isDereferenceable ptr len) k rfl ih
      | dereferenceable ptr len => exact hBaseMem (.dereferenceable ptr len) k rfl ih
      | retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup =>
        exact hBaseMem (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup) k rfl ih
      | endCall fe => exact hBaseMem (.endCall fe) k rfl ih
      | leakCheck => exact hBaseMem .leakCheck k rfl ih
    · rw [show expandNonAtomic (M := BasicMem T) (.vis (.inr (.inr castq)) k) =
        .vis (.inr (.inr castq)) (fun r => expandNonAtomic (k r)) from rfl]
      change iprop(|={⊤}=> (basicMem_iHandler T LeakPost).handle (.inr castq) _) ⊢
        iprop(|={⊤}=> (basicMem_iHandler T LeakPost).handle (.inr castq) _)
      exact BIFUpdate.mono ((basicMem_iHandler T LeakPost).mono_ext (.inr castq) ih)

end HandlerSoundness

section MachineInitHelpers

/-- Step `ConcurrentMemory.allocate` directly under `iwp_itree (base_iHandler _)` during `Machine.new`. -/
theorem iwp_basicMem_allocate_init (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (shared : SharedMem (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align)
    (TermPost : TerminationInfo → IProp GF)
    (hsz : Target.validSize T size = true) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (shared.mem.allocate kind size align).run
        (fun (ptr, mem') =>
          let id : AllocId := ⟨shared.mem.memory.allocations.length⟩
          iprop(basicMemInterp T { shared with mem := mem' } ∗
            ⌜ptr.provenance = some (id, ()) ∧ 0 < ptr.addr ∧ align.isAligned ptr.addr = true ∧
              SpecInt.inBounds (ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            alloc_info (T := T) id kind ptr.addr size align ∗
            alloc_alive (T := T) id kind size (.own 1) ∗
            alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit))) := by
  have halloc :
      let distr : IntDistribution := { start := 1, «end» := (2 : Int) ^ (Target.ptrSize T).bits.toNat, divisor := align.bytes }
      let pred : Int → Bool := fun addr =>
        if addr ≤ 0 then false
        else if !(align.isAligned addr) then false
        else if !(SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T)) then false
        else if shared.mem.memory.allocations.any (fun a => a.live && a.overlaps addr size) then false
        else true
      let id : AllocId := ⟨shared.mem.memory.allocations.length⟩
      (shared.mem.allocate kind size align).run =
        .vis (.pick .int (some distr) pred) (fun x =>
          let alloc : Allocation Unit Unit :=
            { data := List.replicate size.bytesNat .Uninit, addr := x.val, align := align, kind := kind, live := true, extra := () }
          let mem' : BasicMem T := BasicMemory.mk (shared.mem.memory.allocations.push alloc)
          .ret (.ok ({ addr := x.val, provenance := some (id, ()) },
            ConcurrentMemory.mk mem' shared.mem.active_accesses shared.mem.next_access_id))) := by
    unfold ConcurrentMemory.allocate Memory.allocate instMemoryBasicMemOfTarget BasicMemory.allocate SpecList.len
    simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pickInt,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
      Pure.pure, ExceptT.pure, Functor.map, Function.comp, ITree.pure, ITree.bind]
    congr 1
  rw [halloc]
  dsimp only [iwp_itree, base_iHandler]
  iintro Hi
  imodintro
  iintro %x
  have hx := x.2
  dsimp only at hx
  have hpos : 0 < x.1 := by
    by_cases hle : x.1 ≤ 0
    · simp [hle] at hx
    · exact Int.not_le.mp hle
  have hal : align.isAligned x.1 = true := by
    by_cases hle : x.1 ≤ 0
    · simp [hle] at hx
    · cases ha : align.isAligned x.1
      · simp [hle, ha] at hx
      · rfl
  have hib : SpecInt.inBounds (x.1 + size.bytes) .Unsigned (Target.ptrSize T) = true := by
    by_cases hle : x.1 ≤ 0
    · simp [hle] at hx
    · cases ha : align.isAligned x.1
      · simp [hle, ha] at hx
      · cases hi : SpecInt.inBounds (x.1 + size.bytes) .Unsigned (Target.ptrSize T)
        · simp [hle, ha, hi] at hx
        · rfl
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod basicMem_alloc_step T shared kind size align x.1 hpos hal hib $$ Hi with ⟨Hi', #Hinfo, Hfree, Hslice⟩
  imodintro
  isplitl [Hi']; { iexact Hi' }
  isplitr; { ipureintro; exact ⟨rfl, hpos, hal, hib⟩ }
  isplitr; { iexact Hinfo }
  isplitl [Hfree]; { iexact Hfree }
  iexact Hslice

/-- Step `liftM (ResultPanicM.unwrapM (mem.store ...))` directly under `iwp_itree (base_iHandler _)` during `Machine.new`. -/
theorem iwp_basicMem_storeUnwrap_init (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (align : Align) (atomicity : Atomicity)
    (TermPost : TerminationInfo → IProp GF)
    (Φ : ConcurrentMemory (BasicMem T) → IProp GF) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      basicMem_store_spec T ptr bytes align (fun () => iprop(∀ mem', basicMemInterp T { shared with mem := mem' } -∗ Φ mem')) -∗
      iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
        (liftM (ResultPanicM.unwrapM (shared.mem.store ptr bytes align atomicity)) :
          NdResultM (BasicProvenance Unit) (ConcurrentMemory (BasicMem T))).run Φ := by
  iintro Hi Hs
  iapply fupd_iwp_itree
  iapply BIUpdateFUpdate.fupd_of_bupd
  imod basicMem_store_spec_step T shared ptr bytes align
      (fun () => iprop(∀ mem', basicMemInterp T { shared with mem := mem' } -∗ Φ mem')) $$ Hi Hs
    with ⟨%mem', %hstore, Hi', Hw⟩
  have hunw : (liftM (ResultPanicM.unwrapM (shared.mem.store ptr bytes align atomicity)) :
      NdResultM (BasicProvenance Unit) (ConcurrentMemory (BasicMem T))).run = .ret (.ok mem') := by
    have h1 : ResultPanicM.unwrapM (shared.mem.store ptr bytes align atomicity) = ITree.ret mem' := by
      unfold ResultPanicM.unwrapM
      change ITree.bind (shared.mem.atomicStore ptr bytes align).run _ = _
      rw [hstore]; rfl
    simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map]
    rw [h1]; rfl
  rw [hunw]
  dsimp only [iwp_itree]
  imodintro; imodintro
  ispecialize Hw $$ %mem'
  iapply Hw $$ Hi'

end MachineInitHelpers

end MiniRust.Iris
