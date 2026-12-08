import Proofs.MiniRust.Iris.LangWPBase

/-!
# SC-DRF Atomic Intrinsic WP Rules (`MiniRust.Iris.AtomicWP`)

This module provides generic mask-polymorphic `IrisITree` weakest-precondition rules
(`WPi ... @> langH T SpawnOblig TermPost; Ms {{ Φ }}`) for all atomic memory intrinsics in
`Thread.evalIntrinsicLang` (`AtomicStore`, `AtomicLoad`, `AtomicCompareExchange`, and
`AtomicFetchAndOp` for `.Add`/`.Sub`), allowing each atomic step to open an arbitrary Iris
invariant mask `|={Ms, E}=> ... ={E, Ms}=∗` around the underlying `MemReq.store ... .Atomic`,
`MemReq.load ... .Atomic`, or `MemReq.atomicRmw` operation.

Two layers are provided:
1. **Low-level byte-slice rules** (`iwp_evalIntrinsic_atomicStore`,
   `iwp_evalIntrinsic_atomicLoad`, `iwp_evalIntrinsic_atomicCompareExchange`,
   `iwp_evalIntrinsic_atomicFetchAndOp`, plus `atomicFetchAdd`/`atomicFetchSub`)
   operating directly on `alloc_info` and `alloc_slice_pts`.
2. **`place_pts`-level rules** (`*_place`, `*_place_uninit`) lifting the low-level rules
   to `place_pts` / `place_pts_uninit` for ergonomic reasoning about atomic fields and
   reference counts (`Arc`, `Rc`, atomic flags, counters).
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

namespace MiniRust.Iris

section AtomicHelpers

private theorem atomic_ty_bne_unitTy_self : (unitTy != unitTy) = false := by
  change (!(Ty.beq unitTy unitTy)) = false
  unfold unitTy Ty.beq Ty.beqFields Ty.beqOpt
  simp [BEq.beq]; rfl

private theorem atomic_ty_bne_int_self (it : IntType) : (Ty.Int it != Ty.Int it) = false := by
  rcases it with ⟨s, ⟨r⟩⟩
  cases s <;> simp [bne, BEq.beq, Ty.beq, instBEqIntType.beq, instBEqSignedness.beq, instBEqSize.beq]

private theorem atomic_ty_decode_int_beq_irrel (T : Type) [Target T] {Prov : Type}
    (b1 b2 : BEq Prov) (it : IntType) (bs : SpecList (AbstractByte Prov)) :
    @Ty.decode T _ Prov b1 (.Int it) bs = @Ty.decode T _ Prov b2 (.Int it) bs := by
  unfold Ty.decode; rfl

private theorem atomic_checkValue_int_ret {T : Type} [Target T] (env : GlobalEnv (BasicMem T))
    (it : IntType) (v : Int) (hv : it.canRepresent v = true) :
    env.checkValue (.Int v) (.Int it) = Pure.pure () := by
  unfold GlobalEnv.checkValue ensureElseUb
  simp [hv]

private theorem atomic_liftM_indexAtM_0 {M : Type} [Memory M] {α : Type} (x : α) (xs : List α) :
    (liftM (SpecList.indexAtM (x :: xs) 0) : LangStepM M α) = pure x := rfl

private theorem atomic_liftM_indexAtM_1 {M : Type} [Memory M] {α : Type} (x y : α) (xs : List α) :
    (liftM (SpecList.indexAtM (x :: y :: xs) 1) : LangStepM M α) = pure y := rfl

private theorem atomic_liftM_indexAtM_2 {M : Type} [Memory M] {α : Type} (x y z : α) (xs : List α) :
    (liftM (SpecList.indexAtM (x :: y :: z :: xs) 2) : LangStepM M α) = pure z := rfl

private theorem atomic_liftM_panic_ret {M : Type} [Memory M] {α : Type} (x : α) (t : PanicM α)
    (ht : t = .ret x) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic (Functor.map Except.ok t) = _
  rw [ht]; rfl

private theorem atomic_liftM_resultPanic_ret {M : Type} [Memory M] {α : Type} (x : α) (t : ResultPanicM α)
    (ht : t.run = .ret (.ok x)) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic t.run = _
  rw [ht]; rfl

private theorem atomic_liftM_specPanic_bind {M : Type} [Memory M] {α β : Type}
    (msg : String) (k : α → LangStepM M β) :
    ((liftM (specPanic msg) : LangStepM M α) >>= k) = liftM (specPanic msg) := by
  change Specr.ITree.vis _ _ = Specr.ITree.vis _ _
  congr 1; funext e; exact Empty.elim e

private theorem atomic_size_isZero_false_of_alignFromBytes {size : Size} {a : Align}
    (hab : Align.fromBytes size.bytes = some a) : size.isZero = false := by
  unfold Align.fromBytes SpecInt.isPowerOfTwo Size.bytes Size.isZero at *
  cases h : size.raw with
  | zero =>
    simp [h] at hab
  | succ _ =>
    simp

private theorem atomic_int_layout_size (T : Type) [Target T] (int_ty : IntType)
    (size : Size) (tyAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign)) :
    size = int_ty.size := by
  unfold Ty.layout at hlay
  cases ha : int_ty.align T with
  | ret al =>
    change Specr.ITree.bind (int_ty.align T) _ = _ at hlay
    rw [ha] at hlay
    simp only [Specr.ITree.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.ret.injEq,
      LayoutStrategy.Sized.injEq] at hlay
    exact hlay.1.symm
  | vis e k =>
    change Specr.ITree.bind (int_ty.align T) _ = _ at hlay
    rw [ha] at hlay
    cases hlay

private theorem atomic_int_encode_exists (T : Type) [Target T] (int_ty : IntType) (v : Int)
    (hv : int_ty.canRepresent v = true) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      Ty.encode T (.Int int_ty) (.Int v) = .ret bs ∧ bs.length = int_ty.size.bytesNat := by
  obtain ⟨bs_u8, _, henc, hlen⟩ := encodeIntBytes_eq_ret T int_ty v hv (Prov := BasicProvenance Unit)
  refine ⟨bs_u8.map (fun b => .Init b none), ?_, ?_⟩
  · unfold Ty.encode
    exact henc
  · simp [hlen, Size.bytesNat]

end AtomicHelpers

/-! ## Section 1: Generic Iris Atomic Intrinsic WP Rules -/

section AtomicIntrinsicWP

/-- Atomic store WP rule opening an invariant mask `E` around `MemReq.store ... .Atomic`. -/
theorem iwp_evalIntrinsic_atomicStore {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (val : Value (BasicProvenance Unit)) (ty : Ty)
    (size : Size) (tyAlign atomicAlign : Align)
    (new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hchk : (env.checkValue val ty).run = .ret (.ok ()))
    (henc : Ty.encode T ty val = .ret new_bs)
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hne : new_bs ≠ [])
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ id kind base_addr alloc_sz alloc_al off old_bs,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          old_bs.length = new_bs.length⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
        (alloc_slice_pts (T := T) id off (.own 1) new_bs ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (val, ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hisok : (liftM (ResultPanicM.isOk (env.checkValue val ty)) : LangStepM (BasicMem T) Bool) =
      Pure.pure true := by
    refine atomic_liftM_panic_ret true _ ?_
    unfold ResultPanicM.isOk ResultM.isOk
    change Specr.ITree.bind (env.checkValue val ty).run _ = .ret true
    rw [hchk]; rfl
  have heq : self.evalIntrinsicLang env .AtomicStore
        [(.Ptr (ptr.widen none), ptrTy), (val, ty)] unitTy =
      (triggerMem (.store ptr new_bs atomicAlign .Atomic) >>= fun () => Pure.pure (unitValue, self)) := by
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
    have hlen : (SpecList.len [((.Ptr { thin_pointer := ptr, metadata := none } : Value (BasicProvenance Unit)), ptrTy), (val, ty)] != 2) = false := rfl
    have hlay_m : (liftM (@Ty.layout (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _) ty) :
        LangStepM (BasicMem T) LayoutStrategy) = Pure.pure (.Sized size tyAlign) :=
      atomic_liftM_panic_ret _ _ hlay
    have henc_m : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T)) ty val) :
        LangStepM (BasicMem T) (SpecList (AbstractByte (BasicProvenance Unit)))) = Pure.pure new_bs :=
      atomic_liftM_panic_ret _ _ henc
    have hassert : ∀ msg, (liftM (assertM true msg) : LangStepM (BasicMem T) Unit) = Pure.pure () :=
      fun _ => rfl
    have hmax' : ¬ (size > @Target.maxAtomicSize (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)) := hmax
    simp only [ThinPointer.widen, hlen, Bool.false_eq_true, ↓reduceIte, atomic_liftM_indexAtM_0, atomic_liftM_indexAtM_1,
      hlay_m, hab, hmax', atomic_ty_bne_unitTy_self,
      GlobalEnv.typedStoreLang, hisok, hassert, henc_m, pure_bind, bind_assoc]
  rw [heq]
  iintro ⟨%E, Hopen⟩
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %obs, ⟨%hprov, %hoff, %hlen⟩, #Hinfo, Hsl, Hclose⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms
    (triggerMem (.store ptr new_bs atomicAlign .Atomic)))
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_store_slice (T := T) (H := langH T SpawnOblig NoErrPost) E Ms
    ptr new_bs atomicAlign .Atomic (fun h => by cases h) id kind ba asz aal off obs
    hal hne hprov hoff hlen) $$ Hinfo Hsl
  iintro Hsl'
  imod Hclose $$ Hsl' with Hφ
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexact Hφ

/-- Atomic integer load WP rule opening an invariant mask `E` around `MemReq.load ... .Atomic`. -/
theorem iwp_evalIntrinsic_atomicLoad {T : Type} [Target T]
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
    (hnz : size.isZero = false)
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ id kind base_addr alloc_sz alloc_al off dq bs v,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          bs.length = size.bytesNat ∧
          OptionT.run (Ty.decode T (.Int int_ty) bs) = .ret (some (.Int v)) ∧
          int_ty.canRepresent v = true⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off dq bs ∗
        (alloc_slice_pts (T := T) id off dq bs ={E, Ms}=∗ Φ (.Int v, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have heq : self.evalIntrinsicLang env .AtomicLoad
        [(.Ptr (ptr.widen none), ptrTy)] (.Int int_ty) =
      (triggerMem (.load ptr size atomicAlign .Atomic) >>= fun bytes => do
        match ← liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
            (Memory.Provenance (BasicMem T))
            (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) bytes)) with
        | some val =>
          liftM (env.checkValue val (.Int int_ty))
          env.checkValueDerefLang val (.Int int_ty)
          Pure.pure (val, self)
        | none =>
          throwUb s!"load at type {reprStr (Ty.Int int_ty)} but the data in memory violates the language invariant") := by
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
    have hlen : (SpecList.len [((.Ptr { thin_pointer := ptr, metadata := none } : Value (BasicProvenance Unit)), ptrTy)] != 1) = false := rfl
    have hlay_m : (liftM (@Ty.layout (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _) (.Int int_ty)) :
        LangStepM (BasicMem T) LayoutStrategy) = Pure.pure (.Sized size tyAlign) :=
      atomic_liftM_panic_ret _ _ hlay
    have hexp : ∀ msg, (liftM ((LayoutStrategy.Sized size tyAlign).expectSize msg) :
        LangStepM (BasicMem T) Size) = Pure.pure size := fun _ => rfl
    have hmax' : ¬ (size > @Target.maxAtomicSize (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)) := hmax
    simp only [ThinPointer.widen, hlen, Bool.false_eq_true, ↓reduceIte, atomic_liftM_indexAtM_0,
      hlay_m, hexp, hab, hmax', GlobalEnv.typedLoadLang, pure_bind, bind_assoc]
    congr 1; funext bytes
    congr 1; funext opt
    cases opt with
    | some _ => simp only [pure_bind, bind_assoc]
    | none => rfl
  rw [heq]
  iintro ⟨%E, Hopen⟩
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %dq, %bs, %v,
    ⟨%hprov, %hoff, %hlen, %hdec, %hrep⟩, #Hinfo, Hsl, Hclose⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms
    (triggerMem (.load ptr size atomicAlign .Atomic)))
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_load_slice (T := T) (H := langH T SpawnOblig NoErrPost) E Ms
    ptr size atomicAlign .Atomic (fun h => by cases h) id kind ba asz aal off dq bs
    hal hnz hprov hoff hlen) $$ Hinfo Hsl
  iintro Hsl'
  imod Hclose $$ Hsl' with Hφ
  imodintro
  have hdec' : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) bs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = Pure.pure (some (.Int v)) := by
    refine atomic_liftM_panic_ret _ _ ?_
    exact (congrArg OptionT.run (atomic_ty_decode_int_beq_irrel T
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _))
      (inferInstance : BEq (BasicProvenance Unit)) int_ty bs)).trans hdec
  have hchk' : (liftM (env.checkValue (.Int v) (.Int int_ty)) : LangStepM (BasicMem T) Unit) = pure () :=
    atomic_liftM_resultPanic_ret () _ (by rw [atomic_checkValue_int_ret env int_ty v hrep]; rfl)
  have hderef : env.checkValueDerefLang (.Int v) (.Int int_ty) = pure () := by
    unfold GlobalEnv.checkValueDerefLang; rfl
  simp only [hdec', hchk', hderef, pure_bind]
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexact Hφ

/-- Atomic CAS WP rule opening an Iris invariant **once** across `MemReq.atomicRmw`.
A failing CAS (`currVal ≠ oldVal`) only requires fractional/discardable ownership `dq`;
a succeeding CAS (`currVal = oldVal`) requires full ownership `dq = .own 1` and updates
the slice to `next_bs`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (int_ty : IntType) (currVal nextVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (next_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hnz : size.isZero = false)
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hnext_rep : int_ty.canRepresent nextVal = true)
    (hnext_enc : Ty.encode T (.Int int_ty) (.Int nextVal) = .ret next_bs)
    (hnext_len : next_bs.length = size.bytesNat)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ id kind base_addr alloc_sz alloc_al off dq old_bs oldVal,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          old_bs.length = size.bytesNat ∧
          OptionT.run (Ty.decode T (.Int int_ty) old_bs) = .ret (some (.Int oldVal)) ∧
          int_ty.canRepresent oldVal = true ∧
          (currVal = oldVal → dq = .own 1)⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off dq old_bs ∗
        (alloc_slice_pts (T := T) id off dq (if currVal = oldVal then next_bs else old_bs)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy), (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  let f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))) := fun before_bytes => do
    let before ← match ← liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T))
        (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) before_bytes)) with
      | some val =>
        env.checkValue val (.Int int_ty)
        Pure.pure val
      | none =>
        throwUb s!"load at type {reprStr (Ty.Int int_ty)} but the data in memory violates the language invariant"
    if (Value.Int currVal : Value (BasicProvenance Unit)) == before then
      let ok ← liftM (ResultPanicM.isOk (env.checkValue (.Int nextVal) (.Int int_ty)))
      liftM (assertM ok "trying to store ill-formed value for type")
      let next_bytes ← liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T)) (.Int int_ty) (.Int nextVal))
      return some next_bytes
    else
      return none
  have heq : self.evalIntrinsicLang env .AtomicCompareExchange
        [(.Ptr (ptr.widen none), ptrTy), (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)]
        (.Int int_ty) =
      (triggerMem (.atomicRmw ptr size atomicAlign f) >>= fun before_bytes => do
        let some before ← liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
            (Memory.Provenance (BasicMem T))
            (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) before_bytes))
          | liftM (specPanic "AtomicCompareExchange: decode failed after atomicRmw")
        return (before, self)) := by
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
    have hlen : (SpecList.len [((.Ptr { thin_pointer := ptr, metadata := none } : Value (BasicProvenance Unit)), ptrTy),
        (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)] != 3) = false := rfl
    have hlay_m : (liftM (@Ty.layout (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _) (.Int int_ty)) :
        LangStepM (BasicMem T) LayoutStrategy) = Pure.pure (.Sized size tyAlign) :=
      atomic_liftM_panic_ret _ _ hlay
    have hexp : ∀ msg, (liftM ((LayoutStrategy.Sized size tyAlign).expectSize msg) :
        LangStepM (BasicMem T) Size) = Pure.pure size := fun _ => rfl
    have hunw : ∀ msg, (liftM ((some atomicAlign).unwrapM msg) :
        LangStepM (BasicMem T) Align) = Pure.pure atomicAlign := fun _ => rfl
    have hmax' : ¬ (size > @Target.maxAtomicSize (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)) := hmax
    simp only [ThinPointer.widen, hlen, Bool.false_eq_true, ↓reduceIte, atomic_liftM_indexAtM_0, atomic_liftM_indexAtM_1,
      atomic_liftM_indexAtM_2, atomic_ty_bne_int_self, hlay_m, hexp,
      hab, hunw, hmax', pure_bind, bind_assoc]
    congr 1
    · congr 2; funext before_bytes
      dsimp only [f]
      simp only [pure_bind]
      congr 1; funext opt
      cases opt with
      | some val => cases val <;> rfl
      | none => rfl
    · funext before_bytes
      congr 1; funext opt
      cases opt with
      | some _ => simp only [pure_bind]
      | none => exact atomic_liftM_specPanic_bind _ _
  rw [heq]
  iintro ⟨%E, Hopen⟩
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %dq, %obs, %oldVal,
    ⟨%hprov, %hoff, %hlen, %hdec, %hrep, %hdq⟩, #Hinfo, Hsl, Hclose⟩
  have hdec_f : (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) obs)) =
      .ret (some (.Int oldVal)) :=
    (congrArg OptionT.run (atomic_ty_decode_int_beq_irrel T
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _))
      (inferInstance : BEq (BasicProvenance Unit)) int_ty obs)).trans hdec
  have hf_run : (f obs).run = .ret (.ok (if currVal = oldVal then some next_bs else none)) := by
    dsimp only [f]
    have h1 : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T))
        (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) obs)) :
        ResultPanicM (Option (Value (BasicProvenance Unit)))) = Pure.pure (some (.Int oldVal)) := by
      rw [hdec_f]; rfl
    rw [h1, pure_bind]
    dsimp only
    rw [atomic_checkValue_int_ret env int_ty oldVal hrep, pure_bind, pure_bind]
    have hbeq : ((Value.Int currVal : Value (BasicProvenance Unit)) == Value.Int oldVal) =
        decide (currVal = oldVal) := by
      change (currVal == oldVal) = decide (currVal = oldVal)
      by_cases h : currVal = oldVal <;> simp [h]
    rw [hbeq]
    by_cases h : currVal = oldVal
    · simp only [h, _root_.decide_true, ↓reduceIte]
      rw [atomic_checkValue_int_ret env int_ty nextVal hnext_rep]
      have hisok_r : (liftM (ResultPanicM.isOk (Pure.pure () : ResultPanicM Unit)) : ResultPanicM Bool) = Pure.pure true := rfl
      have hassert_r : ∀ msg, (liftM (assertM true msg) : ResultPanicM Unit) = Pure.pure () := fun _ => rfl
      have henc_r : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
          (Memory.Provenance (BasicMem T)) (.Int int_ty) (.Int nextVal)) :
          ResultPanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = Pure.pure next_bs := by
        change liftM (Ty.encode T (.Int int_ty) (.Int nextVal)) = _
        rw [hnext_enc]; rfl
      simp only [hisok_r, hassert_r, henc_r, pure_bind]; rfl
    · simp only [h, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  have hdec_m : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) obs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = pure (some (.Int oldVal)) :=
    atomic_liftM_panic_ret _ _ hdec_f
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms
    (triggerMem (.atomicRmw ptr size atomicAlign f)))
  rw [embedLangStep_triggerMem]
  by_cases h : currVal = oldVal
  · simp only [h, ↓reduceIte] at hf_run
    iapply (wpi_mem_atomicRmw_slice (T := T) (H := langH T SpawnOblig NoErrPost) E Ms
      ptr size atomicAlign f id kind ba asz aal off dq obs (some next_bs)
      hal hnz hprov hoff hlen hf_run ⟨hdq h, hnext_len.trans hlen.symm⟩) $$ Hinfo Hsl
    iintro Hsl'
    dsimp only [Option.getD]
    imod Hclose $$ [Hsl'] with Hφ
    · simp only [h, ↓reduceIte]; iexact Hsl'
    imodintro
    rw [hdec_m, pure_bind, embedLangStep_pure]
    iapply wpi_pure
    iexact Hφ
  · simp only [h, ↓reduceIte] at hf_run
    iapply (wpi_mem_atomicRmw_slice (T := T) (H := langH T SpawnOblig NoErrPost) E Ms
      ptr size atomicAlign f id kind ba asz aal off dq obs none
      hal hnz hprov hoff hlen hf_run trivial) $$ Hinfo Hsl
    iintro Hsl'
    dsimp only [Option.getD]
    imod Hclose $$ [Hsl'] with Hφ
    · simp only [h, ↓reduceIte]; iexact Hsl'
    imodintro
    rw [hdec_m, pure_bind, embedLangStep_pure]
    iapply wpi_pure
    iexact Hφ

/-- Atomic fetch-and-op WP rule opening an Iris invariant **once** across `MemReq.atomicRmw`.
Covers `IntrinsicOp.AtomicFetchAndOp op` (in particular `.Add` and `.Sub`), returning the old
value `.Int oldVal` while updating the atomic byte slice to the newly encoded `newVal`. -/
theorem iwp_evalIntrinsic_atomicFetchAndOp {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ id kind base_addr alloc_sz alloc_al off old_bs oldVal newVal,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          old_bs.length = size.bytesNat ∧
          OptionT.run (Ty.decode T (.Int int_ty) old_bs) = .ret (some (.Int oldVal)) ∧
          int_ty.canRepresent oldVal = true ∧
          GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
          int_ty.canRepresent newVal = true⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
        (∀ new_bs,
          ⌜Ty.encode T (.Int int_ty) (.Int newVal) = .ret new_bs ∧
            new_bs.length = size.bytesNat⌝ -∗
          alloc_slice_pts (T := T) id off (.own 1) new_bs ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp op)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnz : size.isZero = false := atomic_size_isZero_false_of_alignFromBytes hab
  have hsz_eq : size = int_ty.size := atomic_int_layout_size T int_ty size tyAlign hlay
  let f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))) := fun before_bytes => do
    let previous ← match ← liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T))
        (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) before_bytes)) with
      | some val =>
        env.checkValue val (.Int int_ty)
        Pure.pure val
      | none =>
        throwUb s!"load at type {reprStr (Ty.Int int_ty)} but the data in memory violates the language invariant"
    let .Int previous_int := previous | liftM (specPanic "AtomicFetchAndOp: non-integer previous")
    let next_int ← liftM (GlobalEnv.evalIntBinOp op previous_int deltaVal int_ty)
    let next : Value (BasicProvenance Unit) := .Int next_int
    let ok ← liftM (ResultPanicM.isOk (env.checkValue next (.Int int_ty)))
    liftM (assertM ok "trying to store ill-formed value for type")
    let next_bytes ← liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T)) (.Int int_ty) next)
    return some next_bytes
  have heq : self.evalIntrinsicLang env (.AtomicFetchAndOp op)
        [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)] (.Int int_ty) =
      (triggerMem (.atomicRmw ptr size atomicAlign f) >>= fun before_bytes => do
        let some previous ← liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
            (Memory.Provenance (BasicMem T))
            (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) before_bytes))
          | liftM (specPanic "AtomicFetchAndOp: decode failed after atomicRmw")
        return (previous, self)) := by
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
    have hlen : (SpecList.len [((.Ptr { thin_pointer := ptr, metadata := none } : Value (BasicProvenance Unit)), ptrTy),
        (.Int deltaVal, .Int int_ty)] != 2) = false := rfl
    have hlay_m : (liftM (@Ty.layout (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _) (.Int int_ty)) :
        LangStepM (BasicMem T) LayoutStrategy) = Pure.pure (.Sized size tyAlign) :=
      atomic_liftM_panic_ret _ _ hlay
    have hexp : ∀ msg, (liftM ((LayoutStrategy.Sized size tyAlign).expectSize msg) :
        LangStepM (BasicMem T) Size) = Pure.pure size := fun _ => rfl
    have hunw : ∀ msg, (liftM ((some atomicAlign).unwrapM msg) :
        LangStepM (BasicMem T) Align) = Pure.pure atomicAlign := fun _ => rfl
    have hmax' : ¬ (size > @Target.maxAtomicSize (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)) := hmax
    simp only [ThinPointer.widen, hlen, Bool.false_eq_true, ↓reduceIte, atomic_liftM_indexAtM_0, atomic_liftM_indexAtM_1,
      atomic_ty_bne_int_self, hlay_m, hexp,
      hab, hunw, hmax', pure_bind, bind_assoc]
    congr 1
    · congr 2; funext before_bytes
      dsimp only [f]
      simp only [pure_bind]
      congr 1; funext opt
      cases opt with
      | some val => cases val <;> rfl
      | none => rfl
    · funext before_bytes
      congr 1; funext opt
      cases opt with
      | some _ => simp only [pure_bind]
      | none => exact atomic_liftM_specPanic_bind _ _
  rw [heq]
  iintro ⟨%E, Hopen⟩
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %obs, %oldVal, %newVal,
    ⟨%hprov, %hoff, %hlen, %hdec, %hrep, %heval, %hnew_rep⟩, #Hinfo, Hsl, Hclose⟩
  obtain ⟨new_bs, hnew_enc, hnew_len_int⟩ := atomic_int_encode_exists T int_ty newVal hnew_rep
  have hnew_len : new_bs.length = size.bytesNat := by
    rw [hsz_eq]; exact hnew_len_int
  have hdec_f : (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) obs)) =
      .ret (some (.Int oldVal)) :=
    (congrArg OptionT.run (atomic_ty_decode_int_beq_irrel T
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _))
      (inferInstance : BEq (BasicProvenance Unit)) int_ty obs)).trans hdec
  have hf_run : (f obs).run = .ret (.ok (some new_bs)) := by
    dsimp only [f]
    have h1 : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T))
        (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) obs)) :
        ResultPanicM (Option (Value (BasicProvenance Unit)))) = Pure.pure (some (.Int oldVal)) := by
      rw [hdec_f]; rfl
    rw [h1, pure_bind]
    dsimp only
    rw [atomic_checkValue_int_ret env int_ty oldVal hrep, pure_bind, pure_bind]
    dsimp only
    have heval_r : (liftM (GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty) : ResultPanicM Int) =
        Pure.pure newVal := heval
    rw [heval_r, pure_bind]
    rw [atomic_checkValue_int_ret env int_ty newVal hnew_rep]
    have hisok_r : (liftM (ResultPanicM.isOk (Pure.pure () : ResultPanicM Unit)) : ResultPanicM Bool) = Pure.pure true := rfl
    have hassert_r : ∀ msg, (liftM (assertM true msg) : ResultPanicM Unit) = Pure.pure () := fun _ => rfl
    have henc_r : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
        (Memory.Provenance (BasicMem T)) (.Int int_ty) (.Int newVal)) :
        ResultPanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = Pure.pure new_bs := by
      change liftM (Ty.encode T (.Int int_ty) (.Int newVal)) = _
      rw [hnew_enc]; rfl
    simp only [hisok_r, hassert_r, henc_r, pure_bind]; rfl
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms
    (triggerMem (.atomicRmw ptr size atomicAlign f)))
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_atomicRmw_slice (T := T) (H := langH T SpawnOblig NoErrPost) E Ms
    ptr size atomicAlign f id kind ba asz aal off (.own 1) obs (some new_bs)
    hal hnz hprov hoff hlen hf_run ⟨rfl, hnew_len.trans hlen.symm⟩) $$ Hinfo Hsl
  iintro Hsl'
  dsimp only [Option.getD]
  ispecialize Hclose $$ %new_bs %⟨hnew_enc, hnew_len⟩
  imod Hclose $$ Hsl' with Hφ
  imodintro
  have hdec_m : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) (.Int int_ty) obs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = pure (some (.Int oldVal)) :=
    atomic_liftM_panic_ret _ _ hdec_f
  rw [hdec_m, pure_bind, embedLangStep_pure]
  iapply wpi_pure
  iexact Hφ

/-- Specialized atomic fetch-add WP rule (`AtomicFetchAndOp .Add`). -/
theorem iwp_evalIntrinsic_atomicFetchAdd {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ id kind base_addr alloc_sz alloc_al off old_bs oldVal,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          old_bs.length = size.bytesNat ∧
          OptionT.run (Ty.decode T (.Int int_ty) old_bs) = .ret (some (.Int oldVal)) ∧
          int_ty.canRepresent oldVal = true ∧
          int_ty.canRepresent (oldVal + deltaVal) = true⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
        (∀ new_bs,
          ⌜Ty.encode T (.Int int_ty) (.Int (oldVal + deltaVal)) = .ret new_bs ∧
            new_bs.length = size.bytesNat⌝ -∗
          alloc_slice_pts (T := T) id off (.own 1) new_bs ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Add)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp SpawnOblig TermPost tid self env .Add
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %obs, %oldVal,
    ⟨%hprov, %hoff, %hlen, %hdec, %hrep, %hnew_rep⟩, #Hinfo, Hsl, Hclose⟩
  imodintro
  iexists id, kind, ba, asz, aal, off, obs, oldVal, (oldVal + deltaVal)
  isplitr; · ipureintro; exact ⟨hprov, hoff, hlen, hdec, hrep, rfl, hnew_rep⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iexact Hclose

/-- Specialized atomic fetch-sub WP rule (`AtomicFetchAndOp .Sub`). -/
theorem iwp_evalIntrinsic_atomicFetchSub {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ id kind base_addr alloc_sz alloc_al off old_bs oldVal,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          old_bs.length = size.bytesNat ∧
          OptionT.run (Ty.decode T (.Int int_ty) old_bs) = .ret (some (.Int oldVal)) ∧
          int_ty.canRepresent oldVal = true ∧
          int_ty.canRepresent (oldVal - deltaVal) = true⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
        (∀ new_bs,
          ⌜Ty.encode T (.Int int_ty) (.Int (oldVal - deltaVal)) = .ret new_bs ∧
            new_bs.length = size.bytesNat⌝ -∗
          alloc_slice_pts (T := T) id off (.own 1) new_bs ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Sub)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp SpawnOblig TermPost tid self env .Sub
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%id, %kind, %ba, %asz, %aal, %off, %obs, %oldVal,
    ⟨%hprov, %hoff, %hlen, %hdec, %hrep, %hnew_rep⟩, #Hinfo, Hsl, Hclose⟩
  imodintro
  iexists id, kind, ba, asz, aal, off, obs, oldVal, (oldVal - deltaVal)
  isplitr; · ipureintro; exact ⟨hprov, hoff, hlen, hdec, hrep, rfl, hnew_rep⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iexact Hclose

end AtomicIntrinsicWP

/-! ## Section 2: `place_pts`-Level Atomic Intrinsic WP Rules -/

section AtomicPlaceWP

/-- Atomic store WP rule lifted to `place_pts_uninit` for any well-formed sized `ty`. -/
theorem iwp_evalIntrinsic_atomicStore_place_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (val : Value (BasicProvenance Unit)) (ty : Ty)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf : ty.Wf T env.prog)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(val_valid T env val ty ∗
      ∃ (E : CoPset), |={Ms, E}=>
        place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) val ty
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (val, ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨#Hv, %E, Hopen⟩
  ihave %hchk := val_valid_checkValue env val ty $$ Hv
  icases (val_valid_imp_ValueValid T env val ty) $$ Hv with ⟨%hvv, _⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty val hwf hvv
  have hnz : size.isZero = false := atomic_size_isZero_false_of_alignFromBytes hab
  obtain ⟨sz0, al0, hlay0_opt, hlay0_ret⟩ := ty_layout_sized_of_valid T env.prog ty val hwf hvv
  have hsz0 : sz0 = size := by
    rw [hlay] at hlay0_ret; injection hlay0_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  have hnew_len0 : new_bs.length = size.bytesNat := by
    rw [← hsz0]
    exact Ty.encode_length env.prog ty val new_bs sz0 al0 hwf hlay0_opt ((runPanic_eq_ok_iff _ _).mpr henc)
  have hne : new_bs ≠ [] := by
    intro h
    rw [h, List.length_nil] at hnew_len0
    simp only [Size.isZero] at hnz
    cases hsraw : size.raw with
    | zero => simp [hsraw] at hnz
    | succ _ => simp [Size.bytesNat, hsraw] at hnew_len0
  iapply (iwp_evalIntrinsic_atomicStore SpawnOblig TermPost tid self env ptr ptrTy val ty
    size tyAlign atomicAlign new_bs hlay hab hmax hchk henc hal hne Φ)
  iexists E
  imod Hopen with ⟨Huninit, Hclose⟩
  imodintro
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      iprop(∃ obs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) obs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%obs, Hraw⟩
  unfold place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz_eq : sz' = size := by
    rw [hlay] at hlay_ret; injection hlay_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  iexists id, kind, ba, asz, aal, off, obs
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
    · exact hlen.trans (by rw [hsz_eq, hnew_len0])
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  have hnew_dec : OptionT.run (Ty.decode T ty new_bs) = .ret (some val) :=
    _root_.MiniRust.Ty.decode_encode_roundtrip_ret (T := T) (Prov := BasicProvenance Unit)
      env.prog ty val new_bs hwf hvv (by rw [henc]; rfl)
  unfold place_pts place_pts_raw
  iexists new_bs
  isplitr; · ipureintro; exact hnew_dec
  isplitl [Hsl']
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, by rw [hsz_eq]; exact hnew_len0⟩
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · iexact Hv

/-- Atomic store WP rule lifted to `place_pts` for any well-formed sized `ty`. -/
theorem iwp_evalIntrinsic_atomicStore_place {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (val : Value (BasicProvenance Unit)) (ty : Ty)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf : ty.Wf T env.prog)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(val_valid T env val ty ∗
      ∃ (E : CoPset), |={Ms, E}=>
        ∃ oldVal,
          place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal ty ∗
          (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) val ty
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
  imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro
  isplitl [Hpts]
  · iapply (place_pts_to_uninit T env _ (.own 1) oldVal ty) $$ Hpts
  · iexact Hclose

/-- Atomic integer store WP rule lifted to `place_pts_uninit` without `Target.WidePtrWf` or `Ty.Wf`. -/
theorem iwp_evalIntrinsic_atomicStore_int_place_uninit {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
      (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty)
        ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Int val, .Int int_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  have hsz_eq : size = int_ty.size := atomic_int_layout_size T int_ty size tyAlign hlay
  have hnz : size.isZero = false := atomic_size_isZero_false_of_alignFromBytes hab
  have hchk : (env.checkValue (.Int val) (.Int int_ty)).run = .ret (.ok ()) := by
    rw [atomic_checkValue_int_ret env int_ty val hrep]; rfl
  obtain ⟨new_bs, henc, hnew_len_int⟩ := atomic_int_encode_exists T int_ty val hrep
  have hnew_len : new_bs.length = size.bytesNat := by rw [hsz_eq]; exact hnew_len_int
  have hne : new_bs ≠ [] := by
    intro h
    rw [h, List.length_nil] at hnew_len
    simp only [Size.isZero] at hnz
    cases hsraw : size.raw with
    | zero => simp [hsraw] at hnz
    | succ _ => simp [Size.bytesNat, hsraw] at hnew_len
  iapply (iwp_evalIntrinsic_atomicStore SpawnOblig TermPost tid self env ptr ptrTy (.Int val) (.Int int_ty)
    size tyAlign atomicAlign new_bs hlay hab hmax hchk henc hal hne Φ)
  iexists E
  imod Hopen with ⟨Huninit, Hclose⟩
  imodintro
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int int_ty) ⊢@{IProp GF}
      iprop(∃ obs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) obs (.Int int_ty)) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%obs, Hraw⟩
  unfold place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz' : sz' = size := by
    rw [hlay] at hlay_ret; injection hlay_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  iexists id, kind, ba, asz, aal, off, obs
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
    · exact hlen.trans (by rw [hsz', hnew_len])
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  have hnew_dec : OptionT.run (Ty.decode T (.Int int_ty) new_bs) = .ret (some (.Int val)) :=
    int_roundtrip_core T int_ty val new_bs ((runPanic_eq_ok_iff _ _).mpr henc)
  unfold place_pts place_pts_raw val_valid
  iexists new_bs
  isplitr; · ipureintro; exact hnew_dec
  isplitl [Hsl']
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, by rw [hsz']; exact hnew_len⟩
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · ipureintro; exact hrep

/-- Atomic integer store WP rule lifted to `place_pts` without `Target.WidePtrWf` or `Ty.Wf`. -/
theorem iwp_evalIntrinsic_atomicStore_int_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty)
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Int val, .Int int_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_int_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy val int_ty size tyAlign atomicAlign hlay hab hmax hal hrep Φ)
  iexists E
  imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro
  isplitl [Hpts]
  · iapply (place_pts_to_uninit T env _ (.own 1) oldVal (.Int int_ty)) $$ Hpts
  · iexact Hclose

/-- Atomic integer load WP rule lifted to `place_pts` (with fractional/discardable `dq`). -/
theorem iwp_evalIntrinsic_atomicLoad_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldVal,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnz : size.isZero = false := atomic_size_isZero_false_of_alignFromBytes hab
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad SpawnOblig TermPost tid self env ptr ptrTy int_ty
    size tyAlign atomicAlign hlay hab hmax hnz hal Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldVal, Hpts, Hclose⟩
  imodintro
  unfold place_pts place_pts_raw val_valid
  icases Hpts with ⟨%bs, %hdec, Hraw, %hrep⟩
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz' : sz' = size := by
    rw [hlay] at hlay_ret; injection hlay_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  iexists id, kind, ba, asz, aal, off, dq, bs, oldVal
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, hdec, hrep⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
    · exact hlen.trans (by rw [hsz'])
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  iexists bs
  isplitr; · ipureintro; exact hdec
  isplitl [Hsl']
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, hlen⟩
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · ipureintro; exact hrep

/-- Atomic CAS WP rule lifted to `place_pts`.
A failing CAS (`currVal ≠ oldVal`) only requires fractional/discardable ownership `dq`;
a succeeding CAS (`currVal = oldVal`) requires full ownership `dq = .own 1` and updates
the `place_pts` value to `.Int nextVal`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldVal,
        ⌜currVal = oldVal → dq = .own 1⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Int (if currVal = oldVal then nextVal else oldVal)) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy), (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnz : size.isZero = false := atomic_size_isZero_false_of_alignFromBytes hab
  have hsz_eq : size = int_ty.size := atomic_int_layout_size T int_ty size tyAlign hlay
  obtain ⟨next_bs, hnext_enc, hnext_len_int⟩ := atomic_int_encode_exists T int_ty nextVal hnext_rep
  have hnext_len : next_bs.length = size.bytesNat := by rw [hsz_eq]; exact hnext_len_int
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange SpawnOblig TermPost tid self env ptr ptrTy int_ty
    currVal nextVal size tyAlign atomicAlign next_bs hlay hab hmax hnz hal
    hnext_rep hnext_enc hnext_len Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldVal, %hdq, Hpts, Hclose⟩
  imodintro
  unfold place_pts place_pts_raw val_valid
  icases Hpts with ⟨%obs, %hold_dec, Hraw, %hold_rep⟩
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz' : sz' = size := by
    rw [hlay] at hlay_ret; injection hlay_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  iexists id, kind, ba, asz, aal, off, dq, obs, oldVal
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, hold_dec, hold_rep, hdq⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
    · exact hlen.trans (by rw [hsz'])
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  by_cases h : currVal = oldVal
  · simp only [h, ↓reduceIte]
    have hnext_dec : OptionT.run (Ty.decode T (.Int int_ty) next_bs) = .ret (some (.Int nextVal)) :=
      int_roundtrip_core T int_ty nextVal next_bs ((runPanic_eq_ok_iff _ _).mpr hnext_enc)
    iexists next_bs
    isplitr; · ipureintro; exact hnext_dec
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr; · ipureintro; exact ⟨trivial, hprov, hoff, hlay_opt, hlay_ret, hal_ty, by rw [hsz']; exact hnext_len⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · ipureintro; exact hnext_rep
  · simp only [h, ↓reduceIte]
    iexists obs
    isplitr; · ipureintro; exact hold_dec
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr; · ipureintro; exact ⟨trivial, hprov, hoff, hlay_opt, hlay_ret, hal_ty, hlen⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · ipureintro; exact hold_rep

/-- Atomic fetch-and-op WP rule lifted to `place_pts`. -/
theorem iwp_evalIntrinsic_atomicFetchAndOp_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal newVal,
        ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
          int_ty.canRepresent newVal = true⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp op)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp SpawnOblig TermPost tid self env op ptr ptrTy int_ty
    deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%oldVal, %newVal, ⟨%heval, %hnew_rep⟩, Hpts, Hclose⟩
  imodintro
  unfold place_pts place_pts_raw val_valid
  icases Hpts with ⟨%obs, %hold_dec, Hraw, %hold_rep⟩
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz' : sz' = size := by
    rw [hlay] at hlay_ret; injection hlay_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  iexists id, kind, ba, asz, aal, off, obs, oldVal, newVal
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, hold_dec, hold_rep, heval, hnew_rep⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
    · exact hlen.trans (by rw [hsz'])
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro %new_bs ⟨%hnew_enc, %hnew_len⟩ Hsl'
  iapply Hclose
  have hnew_dec : OptionT.run (Ty.decode T (.Int int_ty) new_bs) = .ret (some (.Int newVal)) :=
    int_roundtrip_core T int_ty newVal new_bs ((runPanic_eq_ok_iff _ _).mpr hnew_enc)
  iexists new_bs
  isplitr; · ipureintro; exact hnew_dec
  isplitl [Hsl']
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, by rw [hsz']; exact hnew_len⟩
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · ipureintro; exact hnew_rep

/-- Specialized `place_pts`-level atomic fetch-add WP rule (`AtomicFetchAndOp .Add`). -/
theorem iwp_evalIntrinsic_atomicFetchAdd_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        ⌜int_ty.canRepresent (oldVal + deltaVal) = true⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int (oldVal + deltaVal)) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Add)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp_place SpawnOblig TermPost tid self env .Add
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%oldVal, %hnew_rep, Hpts, Hclose⟩
  imodintro
  iexists oldVal, (oldVal + deltaVal)
  isplitr; · ipureintro; exact ⟨rfl, hnew_rep⟩
  isplitl [Hpts]; · iexact Hpts
  iexact Hclose

/-- Specialized `place_pts`-level atomic fetch-sub WP rule (`AtomicFetchAndOp .Sub`). -/
theorem iwp_evalIntrinsic_atomicFetchSub_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        ⌜int_ty.canRepresent (oldVal - deltaVal) = true⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int (oldVal - deltaVal)) (.Int int_ty)
          ={E, Ms}=∗ Φ (.Int oldVal, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Sub)
          [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
          (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp_place SpawnOblig TermPost tid self env .Sub
    ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal Φ)
  iexists E
  imod Hopen with ⟨%oldVal, %hnew_rep, Hpts, Hclose⟩
  imodintro
  iexists oldVal, (oldVal - deltaVal)
  isplitr; · ipureintro; exact ⟨rfl, hnew_rep⟩
  isplitl [Hpts]; · iexact Hpts
  iexact Hclose

end AtomicPlaceWP

end MiniRust.Iris
