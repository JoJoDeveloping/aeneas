import Proofs.MiniRust.Iris.LangWPBase

/-!
# MiniRust Language Weakest Preconditions (`MiniRust.Iris.LangWP`)

Statement, terminator, intrinsic, single-step, and end-to-end demo `WPi` rules over the
`IrisITree` handler stack `langH T SpawnOblig TermPost`, built on top of `MiniRust.Iris.LangWPBase`.

Sections:
1. `StatementWP`: `StorageDead`, `StorageLive`, `Assign`, `PlaceMention`, `retagValLang`, `Validate`, `Deinit`.
2. `TerminatorAndStepWP`: `typedLoadLang`, `typedStoreLang_uninit`, `prepareForInplacePassingLang`,
   `Goto`, `Switch`, `Call`, `Return` (bottom & backToCaller), `Intrinsic` (`Allocate`, `Deallocate`,
   `Expose`, `Exit`, `PrintStdout`, `PrintStderr`), and `stepLang_{stmt,terminator}_singleton`.
3. `DemoMutRefSplit`: end-to-end fractional `alloc_alive` split/recombine showcase (`iwp_demo_mutRef_load_store_dealloc`).
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

section StatementWP

private theorem stackFrame_storageDeadLang_some_eq {T : Type} [Target T]
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals')) :
    frame.storageDeadLang loc =
      (triggerMem (.deallocate ptr .Stack size align) >>= fun () =>
        pure { frame with locals := locals' } : LangStepM (BasicMem T) (StackFrame (BasicMem T))) := by
  unfold StackFrame.storageDeadLang
  have h1 : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure ty := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hfty]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized size align)
      "WF ensures all locals are sized") : LangStepM (BasicMem T) Size) = pure size := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized size align)
      "WF ensures all locals are sized") : LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  dsimp only; rw [hrem]

private theorem stackFrame_storageDeadLang_none_eq {T : Type} [Target T]
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals')) :
    frame.storageDeadLang loc = (pure { frame with locals := locals' } : LangStepM (BasicMem T) _) := by
  unfold StackFrame.storageDeadLang
  have h1 : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure ty := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hfty]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized size align)
      "WF ensures all locals are sized") : LangStepM (BasicMem T) Size) = pure size := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized size align)
      "WF ensures all locals are sized") : LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  dsimp only; rw [hrem]

theorem iwp_stackFrame_storageDeadLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ()))
    (hlen : bs.length = size.bytesNat) :
    alloc_info (T := T) id .Stack ptr.addr size align ∗
      alloc_alive (T := T) id .Stack size (.own 1) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ⊢
      WPi (embedLangStep tid (frame.storageDeadLang loc).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ⌜frame' = { frame with locals := locals' }⌝ }} := by
  iintro ⟨Hinfo, Hfree, Hslice⟩
  rw [stackFrame_storageDeadLang_some_eq frame loc ty size align ptr locals' hfty hlay hrem]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_deallocate (T := T) (H := langH T SpawnOblig NoErrPost)
    Ms Ms ptr .Stack size align id bs hprov hlen) $$ Hinfo Hfree Hslice
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure; ipureintro; rfl

theorem iwp_stackFrame_storageDeadLang_none {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals')) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (frame.storageDeadLang loc).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ⌜frame' = { frame with locals := locals' }⌝ }} := by
  iintro _
  rw [stackFrame_storageDeadLang_none_eq frame loc ty size align locals' hfty hlay hrem,
    embedLangStep_pure]
  iapply wpi_pure; ipureintro; rfl

theorem iwp_stackFrame_storageLiveLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (frame.storageLiveLang loc).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            frame' = { frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) }} := by
  iintro Hemp
  unfold StackFrame.storageLiveLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave Hsd := iwp_stackFrame_storageDeadLang_none SpawnOblig NoErrPost tid (Ms := Ms) frame loc ty size align locals'
    hfty hlay hrem $$ Hemp
  iapply wpi_wand $$ Hsd
  iintro %frame1 %hfr; subst hfr
  dsimp only
  have h1 : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure ty := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hfty]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized size align) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized size align) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_allocate (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms .Stack size align hsz)
  iintro %id %addr %hb Hinfo Hfree Hslice
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hb.1, hb.2.1, hb.2.2, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  iexact Hslice

theorem iwp_evalStatement_storageDead {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ()))
    (hlen : bs.length = size.bytesNat) :
    alloc_info (T := T) id .Stack ptr.addr size align ∗
      alloc_alive (T := T) id .Stack size (.own 1) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  iintro Hres
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _
    (iprop(alloc_info (T := T) id .Stack ptr.addr size align ∗
      alloc_alive (T := T) id .Stack size (.own 1) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs)))
  · iintro Hres'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hsd := iwp_stackFrame_storageDeadLang SpawnOblig NoErrPost tid (Ms := Ms) frame loc ty size align ptr locals' id bs
      hfty hlay hrem hprov hlen $$ Hres'
    iapply wpi_wand $$ Hsd
    iintro %frame' %hfr; subst hfr
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure; ipureintro; rfl
  · iexact Hres

theorem iwp_evalStatement_storageDead_none {T : Type} [Target T]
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
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals')) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  iintro Hemp
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _ (emp : IProp GF))
  · iintro Hemp'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hsd := iwp_stackFrame_storageDeadLang_none SpawnOblig NoErrPost tid (Ms := Ms) frame loc ty size align locals'
      hfty hlay hrem $$ Hemp'
    iapply wpi_wand $$ Hsd
    iintro %frame' %hfr; subst hfr
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure; ipureintro; rfl
  · iexact Hemp

theorem iwp_evalStatement_storageLive {T : Type} [Target T]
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
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) }} := by
  iintro Hemp
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _ (emp : IProp GF))
  · iintro Hemp'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hsl := iwp_stackFrame_storageLiveLang SpawnOblig NoErrPost tid (Ms := Ms) frame loc ty size align locals'
      hfty hlay hrem hsz $$ Hemp'
    iapply wpi_wand $$ Hsl
    iintro %frame' ⟨%id, %addr, ⟨%h1, %h2, %h3, %hfr⟩, Hinfo, Hfree, Hslice⟩; subst hfr
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure
    iexists id, addr
    isplitr; · ipureintro; exact ⟨h1, h2, h3, rfl⟩
    isplitl [Hinfo]; · iexact Hinfo
    isplitl [Hfree]; · iexact Hfree
    iexact Hslice
  · iexact Hemp

theorem iwp_evalStatement_storageLive_place_pts_uninit {T : Type} [Target T]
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
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          alloc_alive (T := T) id .Stack size ∗
          place_pts_uninit T env
            { ptr := ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty }} := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro Hemp
  ihave Hsl := iwp_evalStatement_storageLive SpawnOblig TermPost tid (Ms := Ms) self env init frame loc ty size align locals'
    hstack hfty hlay hrem hsz $$ Hemp
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, Hinfo, Hfree, Hslice⟩
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  isplitl [Hfree]; · iexact Hfree
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate size.bytesNat .Uninit)
  iexists id, .Stack, addr, size, align, ⟨0⟩, size, align
  isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay, hal, List.length_replicate⟩
  isplitl [Hinfo]; · iexact Hinfo
  iexact Hslice

theorem iwp_evalStatement_assign {T : Type} [Target T]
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
              place_pts_uninit T env p (.own 1) ty_dst ∗ val_valid T env v ty_dst ∗
              (place_pts T env p (.own 1) v ty_dst -∗ Φ th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Assign dst src)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hsrc
  rcases res1 with ⟨⟨p, ty_dst⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ Hsrc
  iintro %res2 ⟨⟨%hty, %hwide, %hwf⟩, Huninit, Hv, Hwand⟩
  rcases res2 with ⟨⟨v, ty_src⟩, th2⟩
  subst hty
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hst := iwp_placeStore_uninit hwide SpawnOblig NoErrPost tid env p v ty_dst hwf $$ [Hv Huninit]
  · isplitl [Hv]; · iexact Hv
    · iexact Huninit
  iapply wpi_wand $$ Hst
  iintro %u Hp; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Hp

theorem iwp_evalStatement_placeMention {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env place).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun (_, th1) => Φ th1 }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.PlaceMention place)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res HΦ
  rcases res with ⟨_, th1⟩
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

mutual
  theorem iwp_retagValLang {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
      (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
      (fn_entry : Bool)
      (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
      (hstack : self.stack = init ++ [frame]) :
      ∀ (val : Value (BasicProvenance Unit)) (ty : Ty),
        val_valid T env val ty ⊢
          WPi (embedLangStep tid (self.retagValLang env val ty fn_entry).run) @>
            langH T SpawnOblig TermPost; Ms
            {{ res, ⌜res = (val, self)⌝ }}
    | val, .Int _ => by
      cases val
      case Int _ =>
        iintro _; unfold Thread.retagValLang
        rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Bool => by
      cases val
      case Bool _ =>
        iintro _; unfold Thread.retagValLang
        rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Union _ _ _ _ => by
      cases val
      case Union _ =>
        iintro _; unfold Thread.retagValLang
        rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Ptr ptr_type => by
      cases val
      case Ptr ptr =>
        iintro _
        unfold Thread.retagValLang
        iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
        iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _ (emp : IProp GF))
        · iintro _
          iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
          rw [embedLangStep_triggerMem]
          iapply (wpi_mem_retagPtr (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms)
          imodintro
          rw [embedLangStep_pure]
          iapply wpi_pure
          dsimp only
          rw [embedLangStep_pure]
          iapply wpi_pure; ipureintro
          have hfr : ({ frame with extra := () } : StackFrame (BasicMem T)) = frame := by
            cases frame; rfl
          rw [hfr, ← hstack]
        · itrivial
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .PatternedPrim innerTy _ => by
      iintro Hv
      icases (show val_valid T env val (.PatternedPrim innerTy _) ⊢@{IProp GF} val_valid T env val innerTy from by
        conv => lhs; unfold val_valid
        iintro ⟨H1, _⟩; iexact H1) $$ Hv with Hv'
      cases val with
      | Int _ | Bool _ | Union _ =>
        unfold Thread.retagValLang
        rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      | Ptr p =>
        rw [show self.retagValLang env (.Ptr p) (.PatternedPrim innerTy _) fn_entry =
          self.retagValLang env (.Ptr p) innerTy fn_entry from by conv => lhs; unfold Thread.retagValLang]
        iapply (iwp_retagValLang SpawnOblig TermPost tid (Ms := Ms) self env fn_entry init frame hstack (.Ptr p) innerTy) $$ Hv'
      | Tuple vs =>
        rw [show self.retagValLang env (.Tuple vs) (.PatternedPrim innerTy _) fn_entry =
          self.retagValLang env (.Tuple vs) innerTy fn_entry from by conv => lhs; unfold Thread.retagValLang]
        iapply (iwp_retagValLang SpawnOblig TermPost tid (Ms := Ms) self env fn_entry init frame hstack (.Tuple vs) innerTy) $$ Hv'
      | Variant d data =>
        rw [show self.retagValLang env (.Variant d data) (.PatternedPrim innerTy _) fn_entry =
          self.retagValLang env (.Variant d data) innerTy fn_entry from by conv => lhs; unfold Thread.retagValLang]
        iapply (iwp_retagValLang SpawnOblig TermPost tid (Ms := Ms) self env fn_entry init frame hstack (.Variant d data) innerTy) $$ Hv'
    | val, .Tuple sized_fields _ none => by
      cases val
      case Tuple vals =>
        iintro Hv
        icases (show val_valid T env (.Tuple vals) (.Tuple sized_fields _ none) ⊢@{IProp GF}
            tuple_fields_valid T env vals sized_fields from by
          simp only [val_valid]; iintro ⟨_, Ht⟩; iexact Ht) $$ Hv with Ht
        rw [show self.retagValLang env (.Tuple vals) (.Tuple sized_fields _ none) fn_entry =
          (self.retagTupleFieldsLang env vals sized_fields fn_entry >>= fun (vals', self') =>
            pure (.Tuple vals', self')) from by unfold Thread.retagValLang; rfl]
        iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
        ihave Htf := iwp_retagTupleFieldsLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack vals sized_fields $$ Ht
        iapply wpi_wand $$ Htf
        iintro %res %heq
        rcases res with ⟨vals', self'⟩
        cases heq
        rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | _, .Tuple _ _ (some _) | _, .Slice _ | _, .TraitObject _ => by
      conv => lhs; unfold val_valid
      iintro Hf; iexfalso; iexact Hf
    | val, .Array elem count => by
      cases val
      case Tuple vals =>
        iintro Hv
        icases (show val_valid T env (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
            array_elems_valid T env elem vals from by
          simp only [val_valid]; iintro ⟨_, Ha⟩; iexact Ha) $$ Hv with Ha
        rw [show self.retagValLang env (.Tuple vals) (.Array elem count) fn_entry =
          (self.retagArrayValsLang env vals elem fn_entry >>= fun (vals', self') =>
            pure (.Tuple vals', self')) from by unfold Thread.retagValLang; rfl]
        iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
        ihave Har := iwp_retagArrayValsLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack vals elem $$ Ha
        iapply wpi_wand $$ Har
        iintro %res %heq
        rcases res with ⟨vals', self'⟩
        cases heq
        rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Enum variants layout size align disc_ty => by
      cases val
      case Variant discriminant data =>
        cases hvar : variants.get discriminant with
        | none =>
          iintro Hv
          have Hbot : val_valid T env (.Variant discriminant data) (.Enum variants layout size align disc_ty) ⊢@{IProp GF} iprop(False) := by
            conv => lhs; unfold val_valid
            dsimp only; split
            · exact .rfl
            · next v' hvar' => rw [hvar] at hvar'; cases hvar'
          iexfalso; iapply Hbot; iexact Hv
        | some var =>
          rcases var with ⟨vty, vtagger⟩
          have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
          iintro Hv
          icases (show val_valid T env (.Variant discriminant data) (.Enum variants layout size align disc_ty) ⊢@{IProp GF}
              val_valid T env data vty from by
            conv => lhs; unfold val_valid
            dsimp only; split
            · next hvar' => rw [hvar] at hvar'; cases hvar'
            · next v' hvar' => rw [hvar] at hvar'; cases hvar'; exact .rfl) $$ Hv with Hd
          rw [show self.retagValLang env (.Variant discriminant data) (.Enum variants layout size align disc_ty) fn_entry =
            (self.retagValLang env data vty fn_entry >>= fun (data', self') =>
              pure (.Variant discriminant data', self')) from by
            conv => lhs; unfold Thread.retagValLang
            dsimp only; split
            · next hvar' => rw [hvar] at hvar'; cases hvar'
            · next v' hvar' => rw [hvar] at hvar'; cases hvar'; rfl]
          iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
          ihave Hr := iwp_retagValLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack data vty $$ Hd
          iapply wpi_wand $$ Hr
          iintro %res %heq
          rcases res with ⟨data', self'⟩
          cases heq
          rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
  termination_by _ ty => (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      apply Prod.Lex.left; simp_wf; omega

  theorem iwp_retagTupleFieldsLang {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
      (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
      (fn_entry : Bool)
      (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
      (hstack : self.stack = init ++ [frame]) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)),
        tuple_fields_valid T env vals fields ⊢
          WPi (embedLangStep tid (self.retagTupleFieldsLang env vals fields fn_entry).run) @>
            langH T SpawnOblig TermPost; Ms
            {{ res, ⌜res = (vals, self)⌝ }}
    | [], [] => by
      iintro _; unfold Thread.retagTupleFieldsLang
      rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    | v :: vs, (_off, fty) :: fs => by
      simp only [tuple_fields_valid]
      iintro ⟨Hv, Hfs⟩
      unfold Thread.retagTupleFieldsLang
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
      ihave H1 := iwp_retagValLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack v fty $$ Hv
      iapply wpi_wand $$ H1
      iintro %res1 %heq1
      rcases res1 with ⟨v', self1⟩
      cases heq1
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
      ihave H2 := iwp_retagTupleFieldsLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack vs fs $$ Hfs
      iapply wpi_wand $$ H2
      iintro %res2 %heq2
      rcases res2 with ⟨vs', self2⟩
      cases heq2
      rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    | [], _ :: _ | _ :: _, [] => by
      simp only [tuple_fields_valid]
      iintro %hf; cases hf
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  theorem iwp_retagArrayValsLang {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
      (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
      (fn_entry : Bool)
      (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
      (hstack : self.stack = init ++ [frame]) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (elem : Ty),
        array_elems_valid T env elem vals ⊢
          WPi (embedLangStep tid (self.retagArrayValsLang env vals elem fn_entry).run) @>
            langH T SpawnOblig TermPost; Ms
            {{ res, ⌜res = (vals, self)⌝ }}
    | [], _ => by
      iintro _; unfold Thread.retagArrayValsLang
      rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    | v :: vs, elem => by
      simp only [array_elems_valid]
      iintro ⟨Hv, Hvs⟩
      unfold Thread.retagArrayValsLang
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
      ihave H1 := iwp_retagValLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack v elem $$ Hv
      iapply wpi_wand $$ H1
      iintro %res1 %heq1
      rcases res1 with ⟨v', self1⟩
      cases heq1
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
      ihave H2 := iwp_retagArrayValsLang SpawnOblig NoErrPost tid (Ms := Ms) self env fn_entry init frame hstack vs elem $$ Hvs
      iapply wpi_wand $$ H2
      iintro %res2 %heq2
      rcases res2 with ⟨vs', self2⟩
      cases heq2
      rw [embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
  termination_by vals elem => (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

theorem iwp_evalStatement_validate {T : Type} [Target T]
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
        iprop(∃ (v : Value (BasicProvenance Unit)) (D : IProp GF),
          ⌜ty.Wf T env.prog ∧ Target.WidePtrWf T ∧
            (∃ init frame, th1.stack = init ++ [frame]) ∧
            (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          place_pts T env p (.own 1) v ty ∗ D ∗
          (place_pts T env p (.own 1) v ty ∗ D -∗ Φ th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Validate place fn_entry)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%v, %D, %⟨hwf, hwide, ⟨init, frame, hstack⟩, hDeref⟩, Hp, HD, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hld := iwp_placeLoad SpawnOblig NoErrPost tid env p (.own 1) v ty D hwf hDeref $$ [Hp HD]
  · isplitl [Hp]
    · iexact Hp
    · iexact HD
  iapply wpi_wand $$ Hld
  iintro %val0 ⟨%hval0, Hp', HD'⟩; subst val0
  icases (place_pts_decode T env p (.own 1) v ty) $$ Hp' with ⟨%bs, _, Hraw, #Hv⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hret := iwp_retagValLang SpawnOblig NoErrPost tid (Ms := ⊤) th1 env fn_entry init frame hstack v ty $$ Hv
  iapply wpi_wand $$ Hret
  iintro %res2 %hret_eq
  rcases res2 with ⟨val1, th2⟩
  cases hret_eq
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hst := iwp_placeStore_raw hwide SpawnOblig NoErrPost tid env p bs v ty hwf $$ [Hraw]
  · isplitr; · iexact Hv
    · iexact Hraw
  iapply wpi_wand $$ Hst
  iintro %u Hp''; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  isplitl [Hp'']
  · iexact Hp''
  · iexact HD'

theorem iwp_deinitLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (ty : Ty) (sz : Size) (al : Align)
    (hal : al.isAligned p.ptr.thin_pointer.addr = true)
    (hlaysz : ∃ align, ty.layout? T = some (.Sized sz align)) :
    place_pts_uninit T env p (.own 1) ty ⊢
      WPi (embedLangStep tid (deinitLang (M := BasicMem T) p.ptr.thin_pointer sz al).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => place_pts_uninit T env p (.own 1) ty }} := by
  iintro Huninit
  unfold place_pts_uninit place_pts_raw
  icases Huninit with
    ⟨%old_bs, %id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  rcases hlaysz with ⟨align', hlay'⟩
  rw [hlay_opt] at hlay'; cases hlay'
  unfold deinitLang
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_store_na (T := T) (H := langH T SpawnOblig TermPost) ⊤
    p.ptr.thin_pointer (List.replicate sz.bytesNat .Uninit) al)
  unfold basicMem_store_spec
  isplitr; · ipureintro; exact hal
  by_cases hnil : List.replicate sz.bytesNat (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit)) = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by
      have := congrArg List.length hnil; simp [List.length_replicate] at this; exact this))
    ileft; isplitr; · ipureintro; exact hnil
    subst hold_nil
    imodintro
    iexists [], id, kind, base_addr, alloc_sz, alloc_al, off, sz, align
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  · iright; isplitr; · ipureintro; exact hnil
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen.trans List.length_replicate.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    imodintro
    iexists (List.replicate sz.bytesNat .Uninit), id, kind, base_addr, alloc_sz, alloc_al, off, sz, align
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, List.length_replicate⟩
    isplitr; · iexact Hinfo
    iexact Hslice'

theorem iwp_evalStatement_deinit {T : Type} [Target T]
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
        iprop(place_pts_uninit T env p (.own 1) ty ∗ (place_pts_uninit T env p (.own 1) ty -∗ Φ th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalStatementLang env (.Deinit place)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hplace $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨Huninit, Hwand⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(⌜p.aligned = true ∧ ∃ size align, ty.layout? T = some (.Sized size align) ∧ ty.layout T = .ret (.Sized size align)⌝ ∗
        place_pts_uninit T env p (.own 1) ty) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%hpa, %h2, %h3, %h4, %h5, %h6, %h7⟩, #Hinf, Hsl⟩
      isplitr; · ipureintro; exact ⟨hpa, sz, al, h4, h5⟩
      iexists bs, id, kind, ba, asz, aal, off, sz, al
      isplitr; · ipureintro; exact ⟨hpa, h2, h3, h4, h5, h6, h7⟩
      isplitr; · iexact Hinf
      iexact Hsl) $$ Huninit with ⟨⟨%hpa, %size, %align, %hlay_opt, %hlay_ret⟩, Huninit⟩
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay_ret]; rfl
  have hl2 : (liftM (LayoutStrategy.expectSize (.Sized size align) "WF ensures deinits are sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  simp only [hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl1, pure_bind, hl2]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hd := iwp_deinitLang SpawnOblig NoErrPost tid env p ty size Align.ONE hal1 ⟨align, hlay_opt⟩ $$ Huninit
  iapply wpi_wand $$ Hd
  iintro %u Huninit'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Huninit'

end StatementWP

section TerminatorAndStepWP

private instance instLawfulBEqBasicProvLocal : LawfulBEq (BasicProvenance Unit) where
  rfl {a} := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    change (x == x) && true = true; simp
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨xa⟩, ⟨⟩⟩; rcases b with ⟨⟨xb⟩, ⟨⟩⟩
    have heq : ((xa == xb) && true) = true := h
    simp only [Bool.and_true, beq_iff_eq] at heq; cases heq; rfl

private theorem beq_eq_of_lawful_local {α : Type} (b1 b2 : BEq α)
    (h1 : @LawfulBEq α b1) (h2 : @LawfulBEq α b2) : b1 = b2 := by
  cases b1 with | mk f1 => cases b2 with | mk f2 =>
  congr 1; funext a b; apply Bool.eq_iff_iff.mpr
  exact (@beq_iff_eq α ⟨f1⟩ h1 a b).trans (@beq_iff_eq α ⟨f2⟩ h2 a b).symm

private def typedLoadContLocal {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ty : Ty)
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) :
    LangStepM (BasicMem T) (Value (BasicProvenance Unit)) := do
  match ← liftM (OptionT.run (Ty.decode T ty bytes)) with
  | some val =>
    liftM (env.checkValue val ty)
    env.checkValueDerefLang val ty
    return val
  | none =>
    throwUb s!"load at type {reprStr ty} but the data in memory violates the language invariant"

private theorem typedLoadContLocal_decode_some_run_eq {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ty : Ty)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit))
    (hdec : OptionT.run (Ty.decode T ty bs) = .ret (some v))
    (hck : (env.checkValue v ty).run = .ret (.ok ())) :
    (typedLoadContLocal env ty bs).run = (do env.checkValueDerefLang v ty; return v).run := by
  unfold typedLoadContLocal
  have h1 : (liftM (OptionT.run (Ty.decode T ty bs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = pure (some v) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (OptionT.run (Ty.decode T ty bs))) = _; rw [hdec]; rfl
  have h2 : (liftM (env.checkValue v ty) : LangStepM (BasicMem T) Unit) = pure () := by
    change Specr.ITree.liftPanic (ExceptT.run (env.checkValue v ty)) = _; rw [hck]; rfl
  rw [h1, pure_bind]; dsimp only; rw [h2, pure_bind]

private theorem typedLoadLang_eq_of_layout_al {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (al : Align) (size : Size) (align : Align)
    (hlay : ty.layout T = .ret (.Sized size align)) :
    env.typedLoadLang ptr ty al .None =
      (triggerMem (.load ptr size al .None) >>= typedLoadContLocal env ty) := by
  unfold GlobalEnv.typedLoadLang typedLoadContLocal
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) ty) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized size align) "the callers ensure `ty` is sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  rw [h1, pure_bind, h2, pure_bind]
  congr 1; funext bytes; congr 1
  · have hbeq : @instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _) =
        (inferInstance : BEq (BasicProvenance Unit)) :=
      beq_eq_of_lawful_local _ _ inferInstance instLawfulBEqBasicProvLocal
    simp only [Memory.T, Memory.Provenance] at *
    rw [hbeq]
  · funext opt; cases opt <;> rfl

theorem iwp_typedLoadLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (D : IProp GF)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D ⊢
      WPi (embedLangStep tid (env.typedLoadLang ptr ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D }} := by
  let _ := hwf
  iintro ⟨Hp, HD⟩
  icases (place_pts_decode T env { ptr := ptr.widen none, aligned := true } dq v ty) $$ Hp with
    ⟨%bs, %hdec, Hraw, #Hv⟩
  ihave %hck := val_valid_checkValue env v ty $$ Hv
  ieval (unfold place_pts_raw) at Hraw
  icases Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  rw [typedLoadLang_eq_of_layout_al env ptr ty al size align hlay_ret]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_load_na (T := T) (H := langH T SpawnOblig NoErrPost) ⊤ ptr size al)
  unfold basicMem_load_spec
  isplitr; · ipureintro; exact hal
  have hcont : alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      val_valid T env v ty -∗
      alloc_slice_pts (T := T) id off dq bs -∗ D -∗
      |={⊤}=> WPi (embedLangStep tid (typedLoadContLocal env ty bs).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D }} := by
    iintro #Hinfo' #Hv' Hsl HD'
    imodintro
    rw [typedLoadContLocal_decode_some_run_eq env ty bs v hdec hck]
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.checkValueDerefLang v ty))
    ihave Hdf := hDeref $$ HD'
    iapply wpi_wand $$ Hdf
    iintro %u HD_f; cases u
    rw [embedLangStep_pure]
    iapply wpi_pure
    isplitr; · ipureintro; rfl
    isplitl [Hsl]
    · iapply (place_pts_of_decode T env { ptr := ptr.widen none, aligned := true } dq v bs ty hdec) $$ [Hsl]
      · unfold place_pts_raw
        iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
        isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
        isplitr; · iexact Hinfo'
        iexact Hsl
      · iexact Hv'
    · iexact HD_f
  by_cases hz : size.isZero = true
  · have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by simp [Size.isZero, Size.bytesNat] at hz ⊢; omega))
    ileft; isplitr; · ipureintro; exact hz
    subst hbs_nil
    iapply hcont $$ Hinfo Hv Hslice HD
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, dq, bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hsl
    iapply hcont $$ Hinfo Hv Hsl HD

theorem iwp_typedLoadLang_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢
      WPi (embedLangStep tid (env.typedLoadLang ptr ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty }} := by
  iintro Hp
  icases (show place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢@{IProp GF}
      place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ val_valid T env v ty from by
    unfold place_pts; iintro ⟨%bs, %hdec, Hraw, #Hv⟩
    isplitl [Hraw]
    · iexists bs; isplitr; · ipureintro; exact hdec
      isplitl [Hraw]
      · iexact Hraw
      · iexact Hv
    · iexact Hv) $$ Hp with ⟨Hp', #Hv⟩
  ihave Hwp := iwp_typedLoadLang SpawnOblig TermPost tid env ptr al dq v ty (val_valid T env v ty) hal hwf
    (by
      iintro #Hv'
      ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv'
      iapply wpi_wand $$ Hdf
      iintro %u _; cases u; iexact Hv') $$ [Hp']
  · isplitl [Hp']
    · iexact Hp'
    · iexact Hv
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hp'', _⟩
  isplitr; · ipureintro; exact hres
  iexact Hp''

private theorem typedStoreLang_eq_bind_enc_al {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (val : Value (BasicProvenance Unit)) (ty : Ty) (al : Align)
    (new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (henc : Ty.encode T ty val = .ret new_bs) :
    env.typedStoreLang ptr val ty al .None =
      (liftM (ResultPanicM.isOk (env.checkValue val ty)) >>= fun ok =>
        (liftM (assertM ok "trying to store ill-formed value for type") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        triggerMem (.store ptr new_bs al .None)) := by
  unfold GlobalEnv.typedStoreLang
  congr 1; funext ok; congr 1; funext _
  have h1 : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T)) ty val) :
      LangStepM (BasicMem T) (SpecList (AbstractByte (BasicProvenance Unit)))) = pure new_bs := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.encode T ty val)) = _; rw [henc]; rfl
  rw [h1, pure_bind]

theorem iwp_typedStoreLang_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (env.typedStoreLang ptr v ty al .None).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty }} := by
  iintro ⟨#Hv, Huninit⟩
  ihave %hisok := val_valid_isOk env v ty $$ Hv
  icases (val_valid_imp_ValueValid T env v ty) $$ Hv with ⟨%hvv, _⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty v hwf hvv
  ieval (unfold place_pts_uninit place_pts_raw) at Huninit
  icases Huninit with
    ⟨%old_bs, %id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  have hnew_len : new_bs.length = size.bytesNat :=
    Ty.encode_length env.prog ty v new_bs size align hwf hlay_opt ((runPanic_eq_ok_iff _ _).mpr henc)
  have hisok_lift : (liftM (ResultPanicM.isOk (env.checkValue v ty)) : LangStepM (BasicMem T) Bool) =
      Pure.pure true := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hisok]; rfl
  have hassert : (liftM (assertM true "trying to store ill-formed value for type") :
      LangStepM (BasicMem T) Unit) = pure () := rfl
  rw [typedStoreLang_eq_bind_enc_al env ptr v ty al new_bs henc, hisok_lift, pure_bind, hassert, pure_bind,
    embedLangStep_triggerMem]
  iapply (wpi_mem_store_na (T := T) (H := langH T SpawnOblig TermPost) ⊤ ptr new_bs al)
  unfold basicMem_store_spec
  isplitr; · ipureintro; exact hal
  by_cases hnil : new_bs = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [← hnew_len, hnil]; rfl))
    ileft; isplitr; · ipureintro; exact hnil
    subst hnil hold_nil
    imodintro
    iapply (place_pts_of_encode T env { ptr := ptr.widen none, aligned := true } (.own 1) v [] ty hwf henc) $$ [Hslice]
    · unfold place_pts_raw
      iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr; · iexact Hinfo
      iexact Hslice
    · iexact Hv
  · iright; isplitr; · ipureintro; exact hnil
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen.trans hnew_len.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    imodintro
    iapply (place_pts_of_encode T env { ptr := ptr.widen none, aligned := true } (.own 1) v new_bs ty hwf henc) $$ [Hslice']
    · unfold place_pts_raw
      iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hnew_len⟩
      isplitr; · iexact Hinfo
      iexact Hslice'
    · iexact Hv

theorem iwp_prepareForInplacePassingLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty) :
    place_pts_uninit T env p (.own 1) ty ⊢
      WPi (embedLangStep tid (env.prepareForInplacePassingLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => place_pts_uninit T env p (.own 1) ty }} := by
  iintro Huninit
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(⌜∃ size align, ty.layout? T = some (.Sized size align) ∧ ty.layout T = .ret (.Sized size align) ∧
        align.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ place_pts_uninit T env p (.own 1) ty) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, #Hinf, Hsl⟩
      isplitr; · ipureintro; exact ⟨sz, al, h4, h5, h6⟩
      iexists bs, id, kind, ba, asz, aal, off, sz, al
      isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
      isplitr; · iexact Hinf
      iexact Hsl) $$ Huninit with ⟨⟨%size, %align, %hlay_opt, %hlay_ret, %hal⟩, Huninit⟩
  unfold GlobalEnv.prepareForInplacePassingLang
  have h1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay_ret]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized size align)
      "WF ensures arguments and return types are sized") : LangStepM (BasicMem T) Size) = pure size := rfl
  have h3 : (liftM (LayoutStrategy.expectAlign (.Sized size align)
      "WF ensures arguments and return types are sized") : LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  iapply (iwp_deinitLang SpawnOblig TermPost tid env p ty size align hal ⟨align, hlay_opt⟩) $$ Huninit

theorem iwp_evalTerminator_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self th' : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (block : BbName)
    (hjmp : self.jumpToBlock block = .ret th') :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env (.Goto block)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = th'⌝ }} := by
  rw [evalTerminatorLang_goto]
  exact wpi_lang_liftPanic SpawnOblig TermPost tid Ms (self.jumpToBlock block) hjmp

theorem iwp_evalTerminator_goto_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (block : BbName) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env
          (.Goto block)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ({ stack := [fr.jumpToBlock block], state := st, unwind_payloads := up } :
          Thread (BasicMem T))⌝ }} := by
  rw [evalTerminatorLang_goto_singleton, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

theorem iwp_evalTerminator_switch {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env value).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2⌝ ∗ Φ th2) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalTerminatorLang env (.Switch value cases fallback)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalTerminatorLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hval $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%v, %th2, ⟨%hv, %hjmp⟩, HΦ⟩
  rcases res with ⟨⟨val, _⟩, th1⟩
  subst hv
  have h1 : (liftM (th1.jumpToBlock ((cases.get v).getD fallback)) : LangStepM (BasicMem T) (Thread (BasicMem T))) =
      pure th2 := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hjmp]; rfl
  dsimp only; rw [h1, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalTerminator_call {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (callee : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (next_block unwind_block : Option BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        iprop(place_pts_uninit T env ret_place (.own 1) ret_ty ∗
          (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
            WPi (embedLangStep tid (th1.evalValueLang env callee).run) @>
              langH T SpawnOblig NoErrPost; ⊤
              {{ fun ((callee_val, _), th2) => iprop(∃ callee_fn : Function,
                ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
                WPi (embedLangStep tid
                  (SpecList.mapStateM arguments th2 fun arg th => th.evalArgumentLang env arg).run) @>
                  langH T SpawnOblig NoErrPost; ⊤
                  {{ fun (evalArgs, th3) =>
                    WPi (embedLangStep tid
                      (th3.evalCallLang env callee_fn caller_conv evalArgs (ret_place, ret_ty)
                        next_block unwind_block).run) @>
                      langH T SpawnOblig TermPost; ⊤ {{ Φ }} }}) }})) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Call callee caller_conv arguments ret_expr next_block unwind_block)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  rw [evalTerminatorLang_call]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨Huninit, Hwand⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hp := iwp_prepareForInplacePassingLang SpawnOblig NoErrPost tid env ret_place ret_ty $$ Huninit
  iapply wpi_wand $$ Hp
  iintro %u Huninit'; cases u
  ihave Hcal := Hwand $$ Huninit'
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ Hcal
  iintro %res2 ⟨%callee_fn, %hfn, Hargs⟩
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  have hfn_lift : (liftM (env.fnFromPtr callee_val) : LangStepM (BasicMem T) Function) = pure callee_fn := by
    change Specr.ITree.liftPanic (ExceptT.run (env.fnFromPtr callee_val)) = _; rw [hfn]; rfl
  dsimp only; rw [hfn_lift, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iexact Hargs

/-- Low-level bottom-of-stack `Return` terminator rule parameterized by a `WPi` premise for
`triggerConcLang .finishBottomFrame`. -/
theorem iwp_evalTerminator_return_bottom_post {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (callee_ty : Ty) (callee_lay : LayoutStrategy)
    (align : Align) (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (ret_val : Value (BasicProvenance Unit))
    (R Q P : IProp GF)
    (hpop : fr.stack_pop_action = .BottomOfStack)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hlay : callee_ty.layout T = .ret callee_lay)
    (hal_exp : callee_lay.expectAlign "the return value is a local and thus sized" = .ret align)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hal : align.isAligned ret_local_ptr.addr = true)
    (hwf : callee_ty.Wf T env.prog)
    (htear : R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => Q }})
    (hDeref : R ⊢ WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => R }}) :
    R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
      (Q -∗ WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) .finishBottomFrame).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ fun () => P }}) ⊢
      WPi (embedLangStep tid
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ th, ⌜th = { stack := [], state := .Terminated, unwind_payloads := up }⌝ ∗ P }} := by
  iintro ⟨HR, Hpts, Hconc⟩
  rw [evalTerminatorLang_return_bottom fr st up env callee_ty callee_lay align ret_local_ptr hpop hret hlay hal_exp hloc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hld := iwp_typedLoadLang SpawnOblig NoErrPost tid env ret_local_ptr align dq ret_val callee_ty R hal hwf hDeref $$
    [Hpts HR]
  · isplitl [Hpts]
    · iexact Hpts
    · iexact HR
  iapply wpi_wand $$ Hld
  iintro %_ ⟨_, Hpts', HR⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Htd := htear $$ [HR Hpts']
  · isplitl [HR]
    · iexact HR
    · iexact Hpts'
  iapply wpi_wand $$ Htd
  iintro %u HQ; cases u
  rw [embedLangStep_bind]
  iapply (wpi_bind (A := Unit))
  ihave Hfin := Hconc $$ HQ
  iapply wpi_wand $$ Hfin
  iintro %u HP; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iexact HP

/-- High-level bottom-of-stack `Return` terminator rule for spawned worker threads,
discharging any postcondition `Φ` via `finish_oblig N γ tid Q_fin ∗ ▷ Q_fin ∗ ▷ TermPost .Deadlock`. -/
theorem iwp_evalTerminator_return_bottom {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (callee_ty : Ty) (callee_lay : LayoutStrategy)
    (align : Align) (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (ret_val : Value (BasicProvenance Unit))
    (R Q Q_fin : IProp GF) (Φ : Thread (BasicMem T) → IProp GF)
    (hpop : fr.stack_pop_action = .BottomOfStack)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hlay : callee_ty.layout T = .ret callee_lay)
    (hal_exp : callee_lay.expectAlign "the return value is a local and thus sized" = .ret align)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hal : align.isAligned ret_local_ptr.addr = true)
    (hwf : callee_ty.Wf T env.prog)
    (htear : R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => Q }})
    (hDeref : R ⊢ WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => R }}) :
    R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
      (Q -∗ finish_oblig N γ tid Q_fin ∗ ▷ Q_fin ∗ ▷ TermPost .Deadlock) ⊢
      WPi (embedLangStep tid
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨HR, Hpts, Hfin⟩
  ihave H := iwp_evalTerminator_return_bottom_post SpawnOblig TermPost tid
    fr st up env callee_ty callee_lay align ret_local_ptr dq ret_val R Q iprop(False)
    hpop hret hlay hal_exp hloc hal hwf htear hDeref $$ [HR Hpts Hfin]
  · isplitl [HR]; · iexact HR
    isplitl [Hpts]; · iexact Hpts
    iintro HQ
    icases Hfin $$ HQ with ⟨Hfob, HQfin, Hdead⟩
    iapply (wpi_lang_finishBottomFrame SpawnOblig TermPost N γ tid Q_fin (fun () => iprop(False)))
      $$ Hfob HQfin Hdead
  iapply wpi_wand $$ H
  iintro %_ ⟨_, Hf⟩
  iexfalso; iexact Hf

theorem iwp_evalTerminator_return_backToCaller {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr fr : StackFrame (BasicMem T))
    (caller_rest : SpecList (StackFrame (BasicMem T))) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (callee_lay : LayoutStrategy) (align : Align)
    (dq : DFrac) (ret_val : Value (BasicProvenance Unit))
    (th' : Thread (BasicMem T)) (R Q : IProp GF)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hlay : callee_ty.layout T = .ret callee_lay)
    (hal_exp : callee_lay.expectAlign "the return value is a local and thus sized" = .ret align)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hal_src : align.isAligned ret_local_ptr.addr = true)
    (hal_dst : align.isAligned caller_ret_ptr.addr = true)
    (hwf : callee_ty.Wf T env.prog)
    (hjmp : ({ stack := caller_rest ++ [caller_fr], state := st, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret th')
    (htear : R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => Q }})
    (hDeref : R ⊢ WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => R }}) :
    R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ⊢
      WPi (embedLangStep tid
        (({ stack := caller_rest ++ [caller_fr, fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ th, ⌜th = th'⌝ ∗ Q ∗
          place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty }} := by
  iintro ⟨HR, Hpts, Hdst⟩
  rw [evalTerminatorLang_return_backToCaller caller_fr fr caller_rest st up env nb ub caller_ret_ptr
    ret_local_ptr callee_ty callee_lay align hpop hret hlay hal_exp hloc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hld := iwp_typedLoadLang SpawnOblig NoErrPost tid env ret_local_ptr align dq ret_val callee_ty R hal_src hwf hDeref $$
    [Hpts HR]
  · isplitl [Hpts]
    · iexact Hpts
    · iexact HR
  iapply wpi_wand $$ Hld
  iintro %rv ⟨%hrv, Hpts', HR⟩; subst rv
  icases (show place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ⊢@{IProp GF}
      place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
        val_valid T env ret_val callee_ty from by
    unfold place_pts; iintro ⟨%bs, %hdec, Hraw, #Hv⟩
    isplitl [Hraw]
    · iexists bs; isplitr; · ipureintro; exact hdec
      isplitl [Hraw]; · iexact Hraw
      iexact Hv
    · iexact Hv) $$ Hpts' with ⟨Hpts', #Hv⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Htd := htear $$ [HR Hpts']
  · isplitl [HR]
    · iexact HR
    · iexact Hpts'
  iapply wpi_wand $$ Htd
  iintro %u HQ; cases u
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hst := iwp_typedStoreLang_uninit hwide SpawnOblig NoErrPost tid env caller_ret_ptr align ret_val callee_ty
    hal_dst hwf $$ [Hdst]
  · isplitr; · iexact Hv
    · iexact Hdst
  iapply wpi_wand $$ Hst
  iintro %u Hdst'; cases u
  have hjmp_run : (liftM (({ stack := caller_rest ++ [caller_fr], state := st, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb) : LangStepM (BasicMem T) (Thread (BasicMem T))).run = .ret (.ok th') := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hjmp]; rfl
  rw [hjmp_run, embedLangStep_ret_ok]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  isplitl [HQ]; · iexact HQ
  iexact Hdst'

theorem iwp_evalTerminator_intrinsic {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep tid
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run) @>
              langH T SpawnOblig NoErrPost; ⊤
              {{ fun (value, th3) =>
                iprop(∃ th4, ⌜ret_ty.Wf T env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
                  val_valid T env value ret_ty ∗
                  place_pts_uninit T env ret_place (.own 1) ret_ty ∗
                  (place_pts T env ret_place (.own 1) value ret_ty -∗ Φ th4)) }} }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic intrinsic arguments ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  rw [evalTerminatorLang_intrinsic]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ Hargs
  iintro %res2 Hintr
  rcases res2 with ⟨evalArgs, th2⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ Hintr
  iintro %res3 ⟨%th4, ⟨%hwf, %hjmp⟩, Hv, Huninit, Hwand⟩
  rcases res3 with ⟨value, th3⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hst := iwp_placeStore_uninit hwide SpawnOblig NoErrPost tid env ret_place value ret_ty hwf $$ [Hv Huninit]
  · isplitl [Hv]; · iexact Hv
    · iexact Huninit
  iapply wpi_wand $$ Hst
  iintro %u Hpts; cases u
  have hjmp_run : (liftM (th3.jumpToBlock nb) : LangStepM (BasicMem T) (Thread (BasicMem T))).run = .ret (.ok th4) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hjmp]; rfl
  rw [hjmp_run, embedLangStep_ret_ok]
  iapply wpi_pure
  iapply Hwand $$ Hpts

theorem iwp_evalIntrinsic_allocate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizeBytes alignBytes : Int) (szTy alTy : Ty) (ptr_ty : PtrType)
    (size : Size) (align : Align)
    (hsb : Size.fromBytes sizeBytes = some size)
    (hab : Align.fromBytes alignBytes = some align)
    (hmk : ptr_ty.metaKind = .None)
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Allocate
          [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] (.Ptr ptr_ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            res = (.Ptr (({ addr := addr, provenance := some (id, ()) } :
              ThinPointer (BasicProvenance Unit)).widen none), self)⌝ ∗
          alloc_info (T := T) id .Heap addr size align ∗
          alloc_alive (T := T) id .Heap size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) }} := by
  iintro _
  rw [evalIntrinsicLang_allocate self env sizeBytes alignBytes szTy alTy ptr_ty size align hsb hab hmk]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_allocate (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms .Heap size align hsz)
  iintro %id %addr %hb Hinfo Hfree Hslice
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hb.1, hb.2.1, hb.2.2, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  iexact Hslice

theorem iwp_evalIntrinsic_deallocate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (sizeBytes alignBytes : Int) (ptrTy szTy alTy : Ty)
    (size : Size) (align : Align) (id : AllocId)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hsb : Size.fromBytes sizeBytes = some size)
    (hab : Align.fromBytes alignBytes = some align)
    (hprov : ptr.provenance = some (id, ()))
    (hlen : bs.length = size.bytesNat) :
    alloc_info (T := T) id .Heap ptr.addr size align ∗
      alloc_alive (T := T) id .Heap size (.own 1) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Deallocate
          [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (unitValue, self)⌝ }} := by
  iintro ⟨Hinfo, Hfree, Hslice⟩
  rw [evalIntrinsicLang_deallocate self env ptr sizeBytes alignBytes ptrTy szTy alTy size align hsb hab]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_deallocate (T := T) (H := langH T SpawnOblig NoErrPost)
    Ms Ms ptr .Heap size align id bs hprov hlen) $$ Hinfo Hfree Hslice
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure; ipureintro; rfl

theorem iwp_evalIntrinsic_expose {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .PointerExposeProvenance [(.Ptr (ptr.widen none), ptrTy)]
          (.Int { signed := .Unsigned, size := Target.ptrSize T })).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (.Int ptr.addr, self)⌝ ∗
          match ptr.provenance with | none => emp | some p => is_exposed p }} := by
  iintro _
  erw [evalIntrinsicLang_pointerExposeProvenance self env ptr ptrTy]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerCast]
  iapply (wpi_cast_expose (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms ptr)
  cases hp : ptr.provenance with
  | none =>
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    isplitr; · ipureintro; rfl
    itrivial
  | some p =>
    iintro Hexp
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    isplitr; · ipureintro; rfl
    iexact Hexp

theorem iwp_evalIntrinsic_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) (ret_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak) ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env .Exit args ret_ty).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro Hpre
  rw [evalIntrinsicLang_exit]
  unfold GlobalEnv.exitLang throwMachineStop
  rw [bind_assoc, embedLangStep_bind, embedLangStep_triggerMem]
  iapply (wpi_bind (A := Unit))
  iapply (wpi_mem_leakCheck (T := T) (H := langH T SpawnOblig TermPost) (TermPost := TermPost) ⊤ ⊤)
  isplit
  · imodintro
    ieval (dsimp only [throw, throwThe, MonadExceptOf.throw, ExceptT.pure, Pure.pure,
      Specr.ITree.pure, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      Specr.ITree.bind])
    rw [embedLangStep_ret_error]
    iapply (wpi_term (H := langH T SpawnOblig TermPost) (TermPost := TermPost) ⊤ .MachineStop Φ)
    iapply BI.and_elim_l $$ Hpre
  · imodintro
    iapply BI.and_elim_r $$ Hpre

def evalPrintOutput : SpecList (Value (BasicProvenance Unit) × Ty) → String
  | [] => ""
  | (.Int i, _) :: tl => toString i ++ "\n" ++ evalPrintOutput tl
  | (.Bool b, _) :: tl => (if b = true then "true\n" else "false\n") ++ evalPrintOutput tl
  | _ :: tl => evalPrintOutput tl

private theorem iwp_evalPrint_aux {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (stream : DynWrite)
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hargs : ∀ p ∈ args, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))
    (s : String) :
    output_is stream s ⊢
      WPi (embedLangStep tid (liftSpecLang (M := BasicMem T) (GlobalEnv.evalPrint stream args)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => output_is stream (s ++ evalPrintOutput args) }} := by
  rw [embedLangStep_liftSpecLang]
  induction args generalizing s with
  | nil =>
    unfold GlobalEnv.evalPrint evalPrintOutput
    simp only [List.forIn_nil, Bind.bind, ExceptT.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure,
      Specr.ITree.pure, Specr.ITree.bind, ExceptT.run, ExceptT.mk, String.append_empty]
    dsimp only [embedResultITree]
    iintro Hs; iapply wpi_pure; iexact Hs
  | cons hd tl ih =>
    have hhd := hargs hd (by simp)
    have htl : ∀ p ∈ tl, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b) := fun p hp => hargs p (by simp [hp])
    rcases hd with ⟨arg, ty⟩
    have run_write : ∀ (text : String),
        (GlobalEnv.evalPrint stream ((arg, ty) :: tl)).run =
          Specr.ITree.vis (MiniRustReq.write stream text) (fun _ => (GlobalEnv.evalPrint stream tl).run) →
        evalPrintOutput ((arg, ty) :: tl) = text ++ evalPrintOutput tl →
        output_is stream s ⊢
          WPi (embedResultITree (GE := langE (BasicMem T)) triggerMiniRustBase
            (GlobalEnv.evalPrint stream ((arg, ty) :: tl)).run) @>
            langH T SpawnOblig TermPost; Ms
            {{ fun () => output_is stream (s ++ evalPrintOutput ((arg, ty) :: tl)) }} := by
      intro text hstep hout
      rw [hstep, hout]
      have hbind : embedResultITree (GE := langE (BasicMem T)) triggerMiniRustBase
          (Specr.ITree.vis (MiniRustReq.write stream text) (fun _ => (GlobalEnv.evalPrint stream tl).run)) =
          ((miniRustBaseE (BasicProvenance Unit)).trigger (.write stream text) >>= fun () =>
            embedResultITree (GE := langE (BasicMem T)) triggerMiniRustBase
              (GlobalEnv.evalPrint stream tl).run) := rfl
      rw [hbind]
      iintro Hs
      iapply (wpi_bind_strong Ms)
      iapply (wpi_write (Prov := BasicProvenance Unit) (H := langH T SpawnOblig TermPost)
        Ms Ms stream s text) $$ Hs
      iintro Hs'
      imodintro
      rw [← String.append_assoc]
      iapply (ih htl (s ++ text)) $$ Hs'
    rcases hhd with ⟨i, hi⟩ | ⟨b, hb⟩
    · dsimp only at hi; subst hi
      refine run_write (toString i ++ "\n") ?_ rfl
      unfold GlobalEnv.evalPrint
      rw [List.forIn_cons]
      simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, DynWrite.writeStr,
        Bind.bind, ExceptT.bind, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk,
        Functor.map, Specr.ITree.pure, Specr.ITree.bind]
      rfl
    · dsimp only at hb; subst hb
      refine run_write (if b = true then "true\n" else "false\n") ?_ rfl
      unfold GlobalEnv.evalPrint
      rw [List.forIn_cons]
      simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, DynWrite.writeStr,
        Bind.bind, ExceptT.bind, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk,
        Functor.map, Specr.ITree.pure, Specr.ITree.bind]
      rfl

private theorem evalIntrinsicLang_printStderr {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (args : SpecList (Value inst.Provenance × Ty)) :
    self.evalIntrinsicLang env .PrintStderr args unitTy = (do
      liftSpecLang (GlobalEnv.evalPrint env.stderr args)
      return (unitValue, self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  have hunit : (unitTy == unitTy) = true := by
    simp [BEq.beq, unitTy]; unfold Ty.beq; simp [Ty.beqFields, Ty.beqOpt]; rfl
  simp [bne, hunit]

theorem iwp_evalIntrinsic_printStdout {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hargs : ∀ p ∈ args, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))
    (s : String) :
    output_is env.stdout s ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env .PrintStdout args unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (unitValue, self)⌝ ∗
          output_is env.stdout (s ++ evalPrintOutput args) }} := by
  iintro Hs
  rw [evalIntrinsicLang_printStdout]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave Hpr := iwp_evalPrint_aux SpawnOblig NoErrPost tid (Ms := Ms) env.stdout args hargs s $$ Hs
  iapply wpi_wand $$ Hpr
  iintro %u Hs'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iexact Hs'

theorem iwp_evalIntrinsic_printStderr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hargs : ∀ p ∈ args, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))
    (s : String) :
    output_is env.stderr s ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env .PrintStderr args unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (unitValue, self)⌝ ∗
          output_is env.stderr (s ++ evalPrintOutput args) }} := by
  iintro Hs
  rw [evalIntrinsicLang_printStderr]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave Hpr := iwp_evalPrint_aux SpawnOblig NoErrPost tid (Ms := Ms) env.stderr args hargs s $$ Hs
  iapply wpi_wand $$ Hpr
  iintro %u Hs'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iexact Hs'

private theorem list_indexAtM_append_singleton_local {α : Type} (init : List α) (x : α) :
    SpecList.indexAtM (init ++ [x]) (Int.ofNat (init ++ [x]).length - 1) = .ret x := by
  have hlen : Int.ofNat (init ++ [x]).length - 1 = Int.ofNat init.length := by simp [List.length_append]
  rw [hlen]; unfold SpecList.indexAtM
  have hge : decide (Int.ofNat init.length ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hget : (init ++ [x])[init.length]? = some x := by simp
  simp only [assertM, hge, ↓reduceIte, Option.unwrapM, Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure]
  change (match (init ++ [x])[init.length]? with | some a => Specr.ITree.ret a | none => _) = _
  rw [hget]

private theorem list_set_append_singleton_local {α : Type} (init : List α) (x y : α) :
    (init ++ [x]).set (Int.ofNat (init ++ [x]).length - 1).toNat y = init ++ [y] := by
  have hlen : (Int.ofNat (init ++ [x]).length - 1).toNat = init.length := by simp [List.length_append]
  rw [hlen]; induction init with | nil => rfl | cons a rest ih => simp [ih]

private theorem mutateCurFrame_nextStmt_eq {M : Type} [Memory M]
    (th : Thread M) (init : List (StackFrame M)) (fr : StackFrame M)
    (hstack : th.stack = init ++ [fr]) :
    (th.mutateCurFrame (m := PanicM) fun fr' => pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })) =
      .ret ((), { th with stack := init ++ [{ fr with next_stmt := fr.next_stmt + 1 }] }) := by
  unfold Thread.mutateCurFrame
  have hne : (init ++ [fr]).isEmpty = false := by cases init <;> rfl
  rw [hstack]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold SpecList.mutateAtM SpecList.len
  rw [list_indexAtM_append_singleton_local]
  simp only [Bind.bind, Pure.pure, Specr.ITree.bind, Specr.ITree.pure, list_set_append_singleton_local,
    liftM, MonadLiftT.monadLift]

theorem iwp_stepLang_stmt_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (heval : P ⊢ WPi (embedLangStep tid
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalStatementLang env stmt).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ th1, ∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1]⌝ ∗
        Φ { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] } }}) :
    P ⊢ WPi (embedLangStep tid
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  rw [Thread.stepLang_stmt_singleton fr st up env blk stmt hblk hne hstmt]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := heval $$ HP
  iapply wpi_wand $$ H1
  iintro %th1 ⟨%init1, %fr1, %hstack, HΦ⟩
  have hmut : (liftM (th1.mutateCurFrame (m := PanicM) fun fr' =>
      pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })) :
      LangStepM (BasicMem T) (Unit × Thread (BasicMem T))) =
      pure ((), { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
    rw [mutateCurFrame_nextStmt_eq th1 init1 fr1 hstack]; rfl
  rw [hmut, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_stepLang_terminator_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hterm : P ⊢ WPi (embedLangStep tid
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env
        blk.terminator).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }}) :
    P ⊢ WPi (embedLangStep tid
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  rw [Thread.stepLang_terminator_singleton fr st up env blk hblk heq]
  exact hterm

end TerminatorAndStepWP

section DemoMutRefSplit

private def demoI32Ty : Ty :=
  .Int { signed := .Signed, size := Size.fromBytesConst 4 }

private def demoMutI32Pointee : PointeeInfo :=
  { layout := .Sized (Size.fromBytesConst 4) { log2 := 2 }
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true }

private def demoMutI32RefTy : Ty :=
  .Ptr (.Ref .Mutable demoMutI32Pointee)

/-- End-to-end fractional `alloc_alive` split/recombine demo: loads `r : &mut i32` via one half of
`alloc_alive`, mutates `*r` via full `place_pts`, recombines both halves, and deallocates the heap allocation. -/
theorem iwp_demo_mutRef_load_store_dealloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (p_ref : Place (BasicProvenance Unit))
    (r_thin : ThinPointer (BasicProvenance Unit)) (id : AllocId) (old_v new_v : Int) (szTy alTy : Ty)
    (hwf_ref : demoMutI32RefTy.Wf T env.prog) (hwf_i32 : demoI32Ty.Wf T env.prog)
    (hprov : r_thin.provenance = some (id, ()))
    (hnew : ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent new_v = true) :
    alloc_info (T := T) id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } ∗
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own 1) ∗
      place_pts T env p_ref (.own 1) (.Ptr (r_thin.widen none)) demoMutI32RefTy ∗
      place_pts T env { ptr := r_thin.widen none, aligned := true } (.own 1) (.Int old_v) demoI32Ty ⊢
      WPi (embedLangStep tid
        (do
          let loaded ← env.placeLoadLang p_ref demoMutI32RefTy
          let deref_ptr ← match loaded with
            | .Ptr ptr => pure ptr
            | _ => liftM (specPanic "not a pointer")
          env.placeStoreLang { ptr := deref_ptr, aligned := true } (.Int new_v) demoI32Ty
          let (_, th1) ← self.evalIntrinsicLang env .Deallocate
            [(.Ptr (r_thin.widen none), demoMutI32RefTy), (.Int 4, szTy), (.Int 4, alTy)] unitTy
          return th1).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ th, ⌜th = self⌝ ∗
          place_pts T env p_ref (.own 1) (.Ptr (r_thin.widen none)) demoMutI32RefTy }} := by
  iintro ⟨#Hinfo, Halive, Hpref, Hpval⟩
  have hhalf_eq : (1 : Qp).half + (1 : Qp).half = 1 := by apply Subtype.ext; simp [Qp.half]; grind
  have hsplit : (alloc_alive (T := T) (GF := GF) id .Heap (Size.fromBytesConst 4) (.own 1) : IProp GF) ⊢
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half) ∗
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half) := by
    conv => lhs; rw [← hhalf_eq]
    exact (alloc_alive_split (T := T) (GF := GF) id .Heap (Size.fromBytesConst 4) (1 : Qp).half (1 : Qp).half).mp
  have hcombine : alloc_alive (T := T) (GF := GF) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half) ∗
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half) ⊢@{IProp GF}
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own 1) := by
    conv => rhs; rw [← hhalf_eq]
    exact (alloc_alive_split (T := T) (GF := GF) id .Heap (Size.fromBytesConst 4) (1 : Qp).half (1 : Qp).half).mpr
  icases hsplit $$ Halive with ⟨Halive1, Halive2⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤ (env.placeLoadLang p_ref demoMutI32RefTy))
  let D : IProp GF := iprop(alloc_info (T := T) id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } ∗
    alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half))
  have hDeref : D ⊢ WPi (embedLangStep tid
      (env.checkValueDerefLang (.Ptr (r_thin.widen none)) demoMutI32RefTy).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }} := by
    unfold demoMutI32RefTy
    iapply (iwp_checkValueDerefLang_ptr SpawnOblig NoErrPost tid (Ms := ⊤) env (r_thin.widen none)
      (.Ref .Mutable demoMutI32Pointee) D (fun () => D))
    iintro ⟨#Hi, Ha⟩
    ihave Hal' := iwp_checkPtrDerefLang_alive SpawnOblig NoErrPost tid (Ms := ⊤) env (r_thin.widen none)
      (.Ref .Mutable demoMutI32Pointee) demoMutI32Pointee (Size.fromBytesConst 4)
      id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } (.own (1 : Qp).half)
      rfl rfl hprov (by simp [ThinPointer.widen]) (by simp [ThinPointer.widen, Size.bytes]) $$ [Ha]
    · isplitr; · iexact Hi
      · iexact Ha
    iapply wpi_wand $$ Hal'
    iintro %u Ha'; cases u
    isplitr; · iexact Hi
    · iexact Ha'
  ihave Hld := iwp_placeLoad SpawnOblig NoErrPost tid env p_ref (.own 1) (.Ptr (r_thin.widen none))
    demoMutI32RefTy D hwf_ref hDeref $$ [Hpref Halive1]
  · isplitl [Hpref]
    · iexact Hpref
    · isplitr; · iexact Hinfo
      · iexact Halive1
  iapply wpi_wand $$ Hld
  iintro %loaded ⟨%hloaded, Hpref', _, Halive1⟩; subst hloaded
  dsimp only; rw [pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  have Hvnew : (⊢@{IProp GF} val_valid T env (.Int new_v) demoI32Ty) := by
    simp only [demoI32Ty]; unfold val_valid; dsimp only; ipureintro; exact hnew
  ihave Hst := iwp_placeStore hwide SpawnOblig NoErrPost tid env { ptr := r_thin.widen none, aligned := true }
    (.Int old_v) (.Int new_v) demoI32Ty hwf_i32 $$ [Hpval]
  · isplitr
    · iapply Hvnew
    · iexact Hpval
  iapply wpi_wand $$ Hst
  iintro %u Hpval'; cases u
  icases (place_pts_decode T env { ptr := r_thin.widen none, aligned := true } (.own 1)
    (.Int new_v) demoI32Ty) $$ Hpval' with ⟨%bs, _, Hraw, _⟩
  ieval (unfold place_pts_raw) at Hraw
  icases Hraw with
    ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al',
      ⟨_, %hprov', %hoff', %hlay', _, _, %hlen'⟩, #Hinfo', Hslice⟩
  have hid : id' = id := by dsimp only [ThinPointer.widen] at hprov'; rw [hprov] at hprov'; cases hprov'; rfl
  subst id'
  ihave %hagree := alloc_info_agree (T := T) id kind' .Heap ba' r_thin.addr asz' (Size.fromBytesConst 4)
    aal' { log2 := 2 } $$ Hinfo' Hinfo
  rcases hagree with ⟨rfl, rfl, rfl, rfl⟩
  have hoff0 : off' = ⟨0⟩ := by
    have h0 : off'.bytes = 0 := by simpa [ThinPointer.widen] using hoff'
    cases off' with | mk r => simp [Size.bytes] at h0; subst h0; rfl
  subst hoff0
  have hsz4 : sz' = Size.fromBytesConst 4 := by
    simp only [demoI32Ty, Ty.layout?] at hlay'
    cases IntType.align? T { signed := .Signed, size := Size.fromBytesConst 4 } <;> cases hlay' <;> rfl
  subst hsz4
  ihave Halive := hcombine $$ [Halive1 Halive2]
  · isplitl [Halive1]
    · iexact Halive1
    · iexact Halive2
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hde := iwp_evalIntrinsic_deallocate SpawnOblig NoErrPost tid (Ms := ⊤) self env r_thin 4 4 demoMutI32RefTy szTy alTy
    (Size.fromBytesConst 4) { log2 := 2 } id bs rfl (by decide) hprov hlen' $$ [Halive Hslice]
  · isplitr; · iexact Hinfo'
    isplitl [Halive]; · iexact Halive
    iexact Hslice
  iapply wpi_wand $$ Hde
  iintro %res %hres
  rcases res with ⟨_, th1⟩
  cases hres
  rw [embedLangStep_pure]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iexact Hpref'

end DemoMutRefSplit

end MiniRust.Iris
