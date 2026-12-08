import Proofs.MiniRust.Iris.AtomicWP
import Proofs.MiniRust.Iris.PlaceAlgebra
import Proofs.MiniRust.Iris.MachineInit

/-!
# Non-Integer Atomic WP Rules & Persistent Read-Only Globals (`LLBC.IrisExt.AtomicExtWP`)

This module extends `MiniRust.Iris.AtomicWP` with:
1. **General `Ty.decode`-based `AtomicLoad` WP rules** (`iwp_evalIntrinsic_atomicLoad_place_gen`,
   `iwp_evalIntrinsic_atomicLoad_place_noSafePtrs`) for any sized `ty` supported by
   `Thread.evalIntrinsicLang ... .AtomicLoad`.
2. **Atomic `Bool` WP rules** (`iwp_evalIntrinsic_atomicLoad_bool_place`,
   `iwp_evalIntrinsic_atomicStore_bool_place_uninit`, `iwp_evalIntrinsic_atomicStore_bool_place`,
   plus the `u8` CAS bridge `iwp_evalIntrinsic_atomicCompareExchange_u8_bool_place`, since
   `Thread.evalIntrinsicLang ... .AtomicCompareExchange` in MiniRust only accepts integer types).
3. **Atomic Thin Pointer WP rules** (`iwp_evalIntrinsic_atomicLoad_ptr_place_gen`,
   `iwp_evalIntrinsic_atomicLoad_ptr_place`, `iwp_evalIntrinsic_atomicStore_ptr_place_uninit`,
   `iwp_evalIntrinsic_atomicStore_ptr_place`, `*_rawPtr_*`, plus the `usize` CAS bridge
   `iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_place` and
   `iwp_evalIntrinsic_atomicCompareExchange_usize_rawPtr_place`).
4. **Persistent Read-Only Global Memory** (`global_ro_pts_raw`, `global_ro_pts`) with
   `Persistent`/`Timeless` instances, freezing lemmas (`global_ro_pts_raw_persist`,
   `global_ro_pts_persist`, `global_ro_pts_raw_of_init_res`), `global_ro_pts_of_raw_decode`,
   `global_ro_pts_agree`, and persistent load rules (`global_ro_pts_load`,
   `global_ro_pts_load_noSafePtrs`, `global_ro_pts_atomicLoad_noSafePtrs`).
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

section Helpers

private theorem liftM_indexAtM_0 {M : Type} [Memory M] {α : Type} (x : α) (xs : List α) :
    (liftM (SpecList.indexAtM (x :: xs) 0) : LangStepM M α) = pure x := rfl

private theorem liftM_panic_ret {M : Type} [Memory M] {α : Type} (x : α) (t : PanicM α)
    (ht : t = .ret x) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic (Functor.map Except.ok t) = _
  rw [ht]; rfl

private theorem liftM_resultPanic_ret {M : Type} [Memory M] {α : Type} (x : α) (t : ResultPanicM α)
    (ht : t.run = .ret (.ok x)) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic t.run = _
  rw [ht]; rfl

private theorem size_isZero_false_of_alignFromBytes {size : Size} {a : Align}
    (hab : Align.fromBytes size.bytes = some a) : size.isZero = false := by
  unfold Align.fromBytes SpecInt.isPowerOfTwo Size.bytes Size.isZero at *
  cases h : size.raw with
  | zero => simp [h] at hab
  | succ _ => simp

private theorem align_one_isAligned (addr : Int) : Align.ONE.isAligned addr = true := by
  simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]
  exact Int.emod_one _

private theorem align_one_min (a : Align) : min Align.ONE a = Align.ONE := by
  have hle : Align.ONE ≤ a := Nat.zero_le a.log2
  change (if Align.ONE ≤ a then Align.ONE else a) = Align.ONE
  simp [hle]

private theorem align_min_le_left (a b : Align) : min a b ≤ a := by
  change (if a ≤ b then a else b).log2 ≤ a.log2
  by_cases h : a ≤ b
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact Nat.le_of_not_le (show ¬ a.log2 ≤ b.log2 from h)

private theorem align_fromBytes_one :
    Align.fromBytes (Size.fromBytesConst 1).bytes = some Align.ONE := by
  decide

private instance instLawfulBEqBasicProvLocal : LawfulBEq (BasicProvenance Unit) where
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨ia⟩, ua⟩; rcases b with ⟨⟨ib⟩, ub⟩
    cases ua; cases ub
    have h' : (ia == ib && true) = true := h
    simp only [Bool.and_true, beq_iff_eq] at h'
    subst h'; rfl
  rfl {a} := by
    rcases a with ⟨⟨ia⟩, ua⟩; cases ua
    change (ia == ia && true) = true
    simp

private theorem beq_eq_of_lawful_local {α : Type} (b1 b2 : BEq α)
    (h1 : @LawfulBEq α b1) (h2 : @LawfulBEq α b2) : b1 = b2 := by
  cases b1 with | mk f1 => cases b2 with | mk f2 =>
  congr 1; funext x y
  cases hx : f1 x y <;> cases hy : f2 x y
  · rfl
  · have heq := @LawfulBEq.eq_of_beq α ⟨f2⟩ h2 x y hy; subst heq
    have hself : f1 x x = true := @beq_iff_eq α ⟨f1⟩ h1 |>.mpr rfl
    rw [hself] at hx; cases hx
  · have heq := @LawfulBEq.eq_of_beq α ⟨f1⟩ h1 x y hx; subst heq
    have hself : f2 x x = true := @beq_iff_eq α ⟨f2⟩ h2 |>.mpr rfl
    rw [hself] at hy; cases hy
  · rfl

private theorem ty_decode_beq_irrel (T : Type) [Target T]
    (b1 b2 : BEq (BasicProvenance Unit))
    (hb1 : @LawfulBEq (BasicProvenance Unit) b1)
    (hb2 : @LawfulBEq (BasicProvenance Unit) b2)
    (ty : Ty) (bs : SpecList (AbstractByte (BasicProvenance Unit))) :
    @Ty.decode T _ (BasicProvenance Unit) b1 ty bs =
      @Ty.decode T _ (BasicProvenance Unit) b2 ty bs := by
  rw [beq_eq_of_lawful_local b1 b2 hb1 hb2]

private theorem optionT_run_bind_eq_ret {E : EffectSig} {α β : Type}
    (x : OptionM E α) (f : α → OptionM E β) (res : β)
    (h : OptionT.run (x >>= f) = ITree.ret (some res)) :
    ∃ a, OptionT.run x = ITree.ret (some a) ∧ OptionT.run (f a) = ITree.ret (some res) := by
  rw [OptionT.run_bind] at h
  cases hx : OptionT.run x with
  | ret oa =>
    rw [hx] at h
    cases oa with
    | none =>
      simp only [Option.elimM] at h
      cases h
    | some a =>
      simp only [Option.elimM] at h
      exact ⟨a, rfl, h⟩
  | vis e k =>
    rw [hx] at h
    cases h

private theorem optionT_run_mk_eq_ret {E : EffectSig} {α : Type}
    (x : ITree E (Option α)) (res : α)
    (h : OptionT.run (OptionT.mk x) = ITree.ret (some res)) :
    x = ITree.ret (some res) := h

private theorem optionT_run_lift_eq_ret {E : EffectSig} {α : Type}
    (x : ITree E α) (res : α)
    (h : OptionT.run (OptionT.lift x) = ITree.ret (some res)) :
    x = ITree.ret res := by
  simp only [OptionT.run_lift] at h
  cases hx : x with
  | ret a =>
    rw [hx] at h
    cases h; rfl
  | vis e k =>
    rw [hx] at h
    cases h

end Helpers

/-! ## Section 1: General `Ty.decode`-Based Atomic Load WP Rules -/

section AtomicLoadGen

/-- General mask-polymorphic `AtomicLoad` WP rule for any sized `ty` supported by
`Thread.evalIntrinsicLang ... .AtomicLoad`, threading a dereferenceability witness `D v`
across `checkValueDerefLang` at mask `Ms`. -/
theorem iwp_evalIntrinsic_atomicLoad_place_gen {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (ty : Ty) (size : Size) (tyAlign atomicAlign : Align)
    (D : Value (BasicProvenance Unit) → IProp GF)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hDeref : ∀ v, D v ∗ val_valid T env v ty ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => D v }})
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq v,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ={E, Ms}=∗
          D v ∗ (D v -∗ Φ (v, self)))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnz : size.isZero = false := size_isZero_false_of_alignFromBytes hab
  have heq : self.evalIntrinsicLang env .AtomicLoad
        [(.Ptr (ptr.widen none), ptrTy)] ty =
      (triggerMem (.load ptr size atomicAlign .Atomic) >>= fun bytes => do
        match ← liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
            (Memory.Provenance (BasicMem T))
            (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) ty bytes)) with
        | some val =>
          liftM (env.checkValue val ty)
          env.checkValueDerefLang val ty
          Pure.pure (val, self)
        | none =>
          throwUb s!"load at type {reprStr ty} but the data in memory violates the language invariant") := by
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
    have hlen : (SpecList.len [((.Ptr { thin_pointer := ptr, metadata := none } : Value (BasicProvenance Unit)), ptrTy)] != 1) = false := rfl
    have hlay_m : (liftM (@Ty.layout (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _) ty) :
        LangStepM (BasicMem T) LayoutStrategy) = Pure.pure (.Sized size tyAlign) :=
      liftM_panic_ret _ _ hlay
    have hexp : ∀ msg, (liftM ((LayoutStrategy.Sized size tyAlign).expectSize msg) :
        LangStepM (BasicMem T) Size) = Pure.pure size := fun _ => rfl
    have hmax' : ¬ (size > @Target.maxAtomicSize (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)) := hmax
    simp only [ThinPointer.widen, hlen, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_0,
      hlay_m, hexp, hab, hmax', GlobalEnv.typedLoadLang, pure_bind, bind_assoc]
    congr 1; funext bytes
    congr 1; funext opt
    cases opt with
    | some _ => simp only [pure_bind, bind_assoc]
    | none => rfl
  rw [heq]
  iintro ⟨%E, Hopen⟩
  imod Hopen with ⟨%dq, %v, Hpts, Hclose⟩
  icases (place_pts_decode T env _ dq v ty) $$ Hpts with ⟨%bs, %hdec, Hraw, #Hv⟩
  ihave %hchk := val_valid_checkValue env v ty $$ Hv
  unfold place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz' : sz' = size := by
    rw [hlay] at hlay_ret; injection hlay_ret with hs
    exact (LayoutStrategy.Sized.inj hs).1.symm
  have hlen' : bs.length = size.bytesNat := hlen.trans (by rw [hsz'])
  have hprov' : ptr.provenance = some (id, ()) := by simpa [ThinPointer.widen] using hprov
  have hoff' : off.bytes = ptr.addr - ba := by simpa [ThinPointer.widen] using hoff
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E Ms Ms
    (triggerMem (.load ptr size atomicAlign .Atomic)))
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_load_slice (T := T) (H := langH T SpawnOblig NoErrPost) E Ms
    ptr size atomicAlign .Atomic (fun h => by cases h) id kind ba asz aal off dq bs
    hal hnz hprov' hoff' hlen') $$ Hinfo Hsl
  iintro Hsl'
  imod Hclose $$ [Hsl'] with ⟨HD, Hrest⟩
  · unfold place_pts place_pts_raw
    iexists bs
    isplitr; · ipureintro; exact hdec
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, hlen⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · iexact Hv
  imodintro
  have hdec' : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _)) ty bs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = Pure.pure (some v) := by
    refine liftM_panic_ret _ _ ?_
    have hdec_inst : @LawfulBEq (BasicProvenance Unit)
        (@instBEqOfDecidableEq (BasicProvenance Unit) (@Memory.provDecEq (BasicMem T) _)) :=
      inferInstance
    have hbeq := congrArg OptionT.run (ty_decode_beq_irrel T
      (@instBEqOfDecidableEq _ (@Memory.provDecEq (BasicMem T) _))
      (inferInstance : BEq (BasicProvenance Unit))
      hdec_inst instLawfulBEqBasicProvLocal ty bs)
    exact hbeq.trans hdec
  have hchk' : (liftM (env.checkValue v ty) : LangStepM (BasicMem T) Unit) = pure () :=
    liftM_resultPanic_ret () _ hchk
  simp only [hdec', hchk', pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (env.checkValueDerefLang v ty))
  ihave Hdf := hDeref v $$ [HD]
  · isplitl [HD]; · iexact HD
    iexact Hv
  iapply wpi_wand $$ Hdf
  iintro %u HD'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hrest
  iexact HD'

/-- Convenience `AtomicLoad` WP rule for any sized `ty` with `ty.hasNoSafePtrs = true`
(requiring no dereferenceability side condition). -/
theorem iwp_evalIntrinsic_atomicLoad_place_noSafePtrs {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq v,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ={E, Ms}=∗ Φ (v, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place_gen SpawnOblig TermPost tid self env ptr ptrTy ty
    size tyAlign atomicAlign (fun _ => iprop(emp)) hlay hab hmax hal
    (fun v => by
      iintro ⟨_, Hv⟩
      iapply (iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid env v ty hno) $$ Hv) Φ)
  iexists E
  imod Hopen with ⟨%dq, %v, Hpts, Hclose⟩
  imodintro
  iexists dq, v
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  imod Hclose $$ Hpts' with Hφ
  imodintro
  isplitr; · ipureintro; trivial
  iintro _; iexact Hφ

end AtomicLoadGen

/-! ## Section 2: Atomic `Bool` WP Rules & `u8` CAS Bridge -/

section AtomicBoolWP

/-- The unsigned 8-bit integer type (`u8`) used by Rust/MiniRust to back `AtomicBool` CAS. -/
def boolU8Ty : IntType := ⟨.Unsigned, Size.fromBytesConst 1⟩

private theorem bool_encode_eq (T : Type) [Target T] (b : Bool) :
    Ty.encode T (Prov := BasicProvenance Unit) .Bool (.Bool b) =
      .ret [.Init (if b then 1 else 0) none] := by
  unfold Ty.encode; rfl

private theorem bool_decode_encode_ret (T : Type) [Target T] (b : Bool) :
    OptionT.run (Ty.decode T (Prov := BasicProvenance Unit) .Bool
      [.Init (if b then 1 else 0) none]) = .ret (some (.Bool b)) := by
  unfold Ty.decode
  cases b <;> rfl

private theorem bool_checkValue_ret {T : Type} [Target T] (env : GlobalEnv (BasicMem T)) (b : Bool) :
    (env.checkValue (.Bool b) .Bool).run = .ret (.ok ()) := by
  unfold GlobalEnv.checkValue; rfl

private theorem boolU8Ty_layout (T : Type) [Target T] :
    (Ty.Int boolU8Ty).layout T = .ret (.Sized (Size.fromBytesConst 1) Align.ONE) := by
  unfold Ty.layout IntType.align boolU8Ty
  have hab : Align.fromBytes (Size.fromBytesConst 1).bytes = some Align.ONE := align_fromBytes_one
  simp only [hab, Option.unwrapM, Pure.pure, Specr.ITree.pure]
  change ITree.ret (LayoutStrategy.Sized (Size.fromBytesConst 1) (min Align.ONE (Target.intMaxAlign T))) = _
  rw [align_one_min]

private theorem boolU8Ty_layout? (T : Type) [Target T] :
    (Ty.Int boolU8Ty).layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by
  unfold Ty.layout? IntType.align? boolU8Ty
  simp [align_fromBytes_one, align_one_min]

private theorem boolU8Ty_canRepresent (b : Bool) :
    boolU8Ty.canRepresent (if b then 1 else 0) = true := by
  cases b <;> decide

private theorem boolU8Ty_encode (T : Type) [Target T] (b : Bool) :
    Ty.encode T (Prov := BasicProvenance Unit) (.Int boolU8Ty) (.Int (if b then 1 else 0)) =
      .ret [.Init (if b then 1 else 0) none] := by
  unfold Ty.encode encodeIntBytes
  have henc : (Target.endianness T).encode boolU8Ty.signed boolU8Ty.size (if b then 1 else 0) =
      some [if b then 1 else 0] := by
    cases Target.endianness T <;> cases b <;> rfl
  dsimp only
  rw [henc]
  rfl

private theorem decode_bool_iff_init_byte (T : Type) [Target T]
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (b : Bool)
    (hdec : OptionT.run (Ty.decode T .Bool bs) = .ret (some (.Bool b))) :
    ∃ p0, bs = [.Init (if b then 1 else 0) p0] := by
  unfold Ty.decode at hdec
  by_cases hlen : (bs.len != 1) = true
  · simp [hlen, specPanic, OptionT.run, bind] at hdec
    cases hdec
  · have hlen1 : bs.length = 1 := by
      have hbeq : (bs.len == 1) = true := by cases h : (bs.len == 1) <;> simp_all [bne]
      exact Int.ofNat.inj (by simpa [SpecList.len] using beq_iff_eq.mp hbeq)
    rcases List.length_eq_one_iff.mp hlen1 with ⟨byte0, rfl⟩
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
    cases byte0 with
    | Uninit => cases hdec
    | Init x p0 =>
      by_cases hx0 : x = 0
      · subst hx0
        cases b
        · exact ⟨p0, rfl⟩
        · cases hdec
      · by_cases hx1 : x = 1
        · subst hx1
          cases b
          · cases hdec
          · exact ⟨p0, rfl⟩
        · have hidx : (SpecList.indexAtM [AbstractByte.Init x p0] 0 :
              PanicM (AbstractByte (BasicProvenance Unit))) = .ret (.Init x p0) := rfl
          have hlift : (liftM (SpecList.indexAtM [AbstractByte.Init x p0] 0) :
              OptionM PanicSig (AbstractByte (BasicProvenance Unit))) = Pure.pure (.Init x p0) := by
            rw [hidx]; rfl
          rw [hlift, pure_bind] at hdec
          split at hdec
          · next heq => cases heq; exact absurd rfl hx0
          · next heq => cases heq; exact absurd rfl hx1
          · cases hdec

private theorem decode_boolU8_of_byte (T : Type) [Target T] (b : Bool)
    (p0 : Option (ProvenanceFrag (BasicProvenance Unit))) :
    OptionT.run (Ty.decode T (.Int boolU8Ty) [.Init (if b then 1 else 0) p0]) =
      .ret (some (.Int (if b then 1 else 0))) := by
  have hdec_end : (Target.endianness T).decode .Unsigned [if b then (1 : UInt8) else 0] =
      .ret (if b then 1 else 0) := by
    cases Target.endianness T <;> cases b <;> rfl
  have hmap : List.mapM AbstractByte.data [AbstractByte.Init (if b then 1 else 0) p0] =
      some [if b then (1 : UInt8) else 0] := rfl
  have hinner : OptionT.run (decodeIntBytes T boolU8Ty [.Init (if b then 1 else 0) p0]) =
      .ret (some (if b then 1 else 0)) := by
    unfold decodeIntBytes boolU8Ty
    simp only [SpecList.len, List.length_singleton, Size.bytes, Size.fromBytesConst,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change OptionT.run (OptionT.mk (Pure.pure (List.mapM AbstractByte.data [AbstractByte.Init (if b then 1 else 0) p0])) >>=
      fun bd => OptionT.lift ((Target.endianness T).decode .Unsigned bd)) = _
    rw [hmap, OptionT.run_bind]
    change OptionT.run (OptionT.lift ((Target.endianness T).decode .Unsigned [if b then (1 : UInt8) else 0])) = _
    simp only [OptionT.run_lift]
    rw [hdec_end]; rfl
  unfold Ty.decode
  rw [OptionT.run_bind, hinner]
  simp only [Option.elimM]
  rfl

/-- Representation bridge from a `Bool` `place_pts` to an unsigned 8-bit integer (`boolU8Ty`) `place_pts`. -/
theorem place_pts_bool_to_u8 {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (b : Bool) :
    place_pts T env p dq (.Bool b) .Bool ⊢@{IProp GF}
      place_pts T env p dq (.Int (if b then 1 else 0)) (.Int boolU8Ty) := by
  unfold place_pts place_pts_raw val_valid
  iintro ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hinfo, Hsl⟩, _⟩
  obtain ⟨p0, rfl⟩ := decode_bool_iff_init_byte T bs b hdec
  have hlay_bool : Ty.Bool.layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  rw [hlay_bool] at hp
  obtain ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, hlen⟩ := hp
  cases hlay_opt
  iexists [.Init (if b then 1 else 0) p0]
  isplitr; · ipureintro; exact decode_boolU8_of_byte T b p0
  isplitl [Hsl]
  · iexists id, kind, ba, asz, aal, off, Size.fromBytesConst 1, Align.ONE
    isplitr
    · ipureintro
      exact ⟨hpa, hprov, hoff, boolU8Ty_layout? T, boolU8Ty_layout T, align_one_isAligned _, hlen⟩
    isplitr; · iexact Hinfo
    · iexact Hsl
  · ipureintro; exact boolU8Ty_canRepresent b

private theorem decode_boolU8_iff_init_byte (T : Type) [Target T]
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (i : Int)
    (hi : i = 0 ∨ i = 1)
    (hdec : OptionT.run (Ty.decode T (.Int ⟨.Unsigned, ⟨1⟩⟩) bs) = .ret (some (.Int i))) :
    ∃ p0, bs = [.Init (if decide (i ≠ 0) then 1 else 0) p0] := by
  unfold Ty.decode at hdec
  rw [OptionT.run_bind] at hdec
  cases hd : OptionT.run (decodeIntBytes T ⟨.Unsigned, ⟨1⟩⟩ bs) with
  | vis e k => rw [hd] at hdec; cases hdec
  | ret oi =>
    rw [hd] at hdec
    cases oi with
    | none => simp [Option.elimM] at hdec; cases hdec
    | some j =>
      change ITree.ret (some (Value.Int j)) = ITree.ret (some (Value.Int i)) at hdec
      injection hdec with hdec
      injection hdec with hdec
      injection hdec with hdec
      subst hdec
      unfold decodeIntBytes at hd
      by_cases hlen : (bs.len != (⟨1⟩ : Size).bytes) = true
      · simp [hlen, specPanic, OptionT.run, bind] at hd
        cases hd
      · have hlen1 : bs.length = 1 := by
          have hbeq : (bs.len == 1) = true := by
            cases h : (bs.len == 1) <;> simp_all [bne, Size.bytes]
          exact Int.ofNat.inj (by simpa [SpecList.len] using beq_iff_eq.mp hbeq)
        rcases List.length_eq_one_iff.mp hlen1 with ⟨byte0, rfl⟩
        simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hd
        cases byte0 with
        | Uninit =>
          change OptionT.run (OptionT.mk (Pure.pure (none : Option (List UInt8))) >>= _) = _ at hd
          simp [OptionT.run, bind] at hd
          cases hd
        | Init x p0 =>
          have hmap : List.mapM AbstractByte.data [AbstractByte.Init x p0] = some [x] := rfl
          change OptionT.run (OptionT.mk (Pure.pure (List.mapM AbstractByte.data [AbstractByte.Init x p0])) >>=
            fun bd => OptionT.lift ((Target.endianness T).decode .Unsigned bd)) = _ at hd
          rw [hmap, OptionT.run_bind] at hd
          change OptionT.run (OptionT.lift ((Target.endianness T).decode .Unsigned [x])) = _ at hd
          have hdec_end : (Target.endianness T).decode .Unsigned [x] = .ret (Int.ofNat x.toNat) := by
            cases Target.endianness T <;> rfl
          simp only [OptionT.run_lift, hdec_end] at hd
          change ITree.ret (some (Int.ofNat x.toNat)) = ITree.ret (some j) at hd
          injection hd with hd
          injection hd with hd
          rcases x with ⟨⟨xn, hxn⟩⟩
          rcases hi with rfl | rfl
          · have hx0 : xn = 0 := Int.ofNat.inj hd
            subst hx0
            exact ⟨p0, rfl⟩
          · have hx1 : xn = 1 := Int.ofNat.inj hd
            subst hx1
            exact ⟨p0, rfl⟩

/-- Representation bridge from an unsigned 8-bit integer (`u8`) `place_pts` with value `0` or `1`
to a `Bool` `place_pts`. -/
theorem place_pts_u8_to_bool {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (i : Int) (hi : i = 0 ∨ i = 1) :
    place_pts T env p dq (.Int i) (.Int ⟨.Unsigned, ⟨1⟩⟩) ⊢@{IProp GF}
      place_pts T env p dq (.Bool (decide (i ≠ 0))) .Bool := by
  unfold place_pts place_pts_raw val_valid
  iintro ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hinfo, Hsl⟩, _⟩
  obtain ⟨p0, rfl⟩ := decode_boolU8_iff_init_byte T bs i hi hdec
  have hlay_u8 : (Ty.Int ⟨.Unsigned, ⟨1⟩⟩).layout? T =
      some (.Sized (Size.fromBytesConst 1) Align.ONE) := boolU8Ty_layout? T
  rw [hlay_u8] at hp
  obtain ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, hlen⟩ := hp
  cases hlay_opt
  iexists [.Init (if decide (i ≠ 0) then 1 else 0) p0]
  isplitr; · ipureintro; unfold Ty.decode; cases decide (i ≠ 0) <;> rfl
  isplitl [Hsl]
  · iexists id, kind, ba, asz, aal, off, Size.fromBytesConst 1, Align.ONE
    isplitr
    · ipureintro
      exact ⟨hpa, hprov, hoff, rfl, rfl, align_one_isAligned _, hlen⟩
    isplitr; · iexact Hinfo
    · iexact Hsl
  · ipureintro; trivial

/-- Mask-polymorphic `AtomicLoad` WP rule for `.Bool`. -/
theorem iwp_evalIntrinsic_atomicLoad_bool_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq b,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool
          ={E, Ms}=∗ Φ (.Bool b, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] .Bool).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place_noSafePtrs SpawnOblig TermPost tid self env
    ptr ptrTy .Bool (Size.fromBytesConst 1) Align.ONE Align.ONE
    rfl align_fromBytes_one hmax (align_one_isAligned ptr.addr)
    (by unfold Ty.hasNoSafePtrs; rfl) Φ)
  iexists E
  imod Hopen with ⟨%dq, %b, Hpts, Hclose⟩
  imodintro
  iexists dq, (.Bool b)
  isplitl [Hpts]; · iexact Hpts
  iexact Hclose

/-- Mask-polymorphic `AtomicStore` WP rule for `.Bool` lifted to `place_pts_uninit`
(without requiring `Target.WidePtrWf` or `Ty.Wf`). -/
theorem iwp_evalIntrinsic_atomicStore_bool_place_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (b : Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) .Bool ∗
      (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
        ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Bool b, .Bool)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  let new_bs : SpecList (AbstractByte (BasicProvenance Unit)) := [.Init (if b then 1 else 0) none]
  have hne : new_bs ≠ [] := by simp [new_bs]
  iapply (iwp_evalIntrinsic_atomicStore SpawnOblig TermPost tid self env ptr ptrTy (.Bool b) .Bool
    (Size.fromBytesConst 1) Align.ONE Align.ONE new_bs
    rfl align_fromBytes_one hmax (bool_checkValue_ret env b) (bool_encode_eq T b)
    (align_one_isAligned ptr.addr) hne Φ)
  iexists E
  imod Hopen with ⟨Huninit, Hclose⟩
  imodintro
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) .Bool ⊢@{IProp GF}
      iprop(∃ obs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) obs .Bool) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%obs, Hraw⟩
  unfold place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hlay_bool : Ty.Bool.layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  rw [hlay_bool] at hlay_opt
  cases hlay_opt
  iexists id, kind, ba, asz, aal, off, obs
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
    · simpa [new_bs, Size.bytesNat, Size.fromBytesConst] using hlen
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  unfold place_pts place_pts_raw val_valid
  iexists new_bs
  isplitr; · ipureintro; exact bool_decode_encode_ret T b
  isplitl [Hsl']
  · iexists id, kind, ba, asz, aal, off, Size.fromBytesConst 1, Align.ONE
    isplitr
    · ipureintro
      exact ⟨hpa, hprov, hoff, hlay_bool, hlay_ret, hal_ty, by rfl⟩
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · ipureintro; trivial

/-- Mask-polymorphic `AtomicStore` WP rule for `.Bool` lifted to `place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_bool_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (b : Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Bool b, .Bool)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_bool_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy b hmax Φ)
  iexists E
  imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro
  isplitl [Hpts]
  · iapply (place_pts_to_uninit T env _ (.own 1) oldVal .Bool) $$ Hpts
  · iexact Hclose

/-- Mask-polymorphic `u8` (`boolU8Ty`) `AtomicCompareExchange` WP rule operating directly
against a `.Bool` `place_pts`.

Note: `Thread.evalIntrinsicLang ... .AtomicCompareExchange` in `LangStep.lean` restricts `ret_ty`
to `.Int _` (throwing UB on `.Bool`). Rust/MIR encodes `AtomicBool` CAS via `u8` (`0`/`1`),
which this lemma bridges directly back to `place_pts ... .Bool`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_u8_bool_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (currB nextB : Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldB,
        ⌜currB = oldB → dq = .own 1⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool oldB) .Bool ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Bool (if currB = oldB then nextB else oldB)) .Bool
          ={E, Ms}=∗ Φ (.Int (if oldB then 1 else 0), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy),
           (.Int (if currB then 1 else 0), .Int boolU8Ty),
           (.Int (if nextB then 1 else 0), .Int boolU8Ty)]
          (.Int boolU8Ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  let next_bs : SpecList (AbstractByte (BasicProvenance Unit)) := [.Init (if nextB then 1 else 0) none]
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange SpawnOblig TermPost tid self env
    ptr ptrTy boolU8Ty (if currB then 1 else 0) (if nextB then 1 else 0)
    (Size.fromBytesConst 1) Align.ONE Align.ONE next_bs
    (boolU8Ty_layout T) align_fromBytes_one hmax rfl (align_one_isAligned ptr.addr)
    (boolU8Ty_canRepresent nextB) (boolU8Ty_encode T nextB) rfl Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldB, %hdq, Hpts, Hclose⟩
  imodintro
  unfold place_pts place_pts_raw val_valid
  icases Hpts with ⟨%obs, %hold_dec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩, _⟩
  obtain ⟨p0, rfl⟩ := decode_bool_iff_init_byte T obs oldB hold_dec
  have hlay_bool : Ty.Bool.layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  rw [hlay_bool] at hlay_opt
  cases hlay_opt
  have hbool_eq : ((if currB then (1 : Int) else 0) = (if oldB then (1 : Int) else 0)) ↔ (currB = oldB) := by
    cases currB <;> cases oldB <;> simp
  iexists id, kind, ba, asz, aal, off, dq, [.Init (if oldB then 1 else 0) p0], (if oldB then 1 else 0)
  isplitr
  · ipureintro
    refine ⟨?_, ?_, hlen, decode_boolU8_of_byte T oldB p0, boolU8Ty_canRepresent oldB, fun h => hdq (hbool_eq.mp h)⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  by_cases h : currB = oldB
  · simp only [h, ↓reduceIte]
    iexists next_bs
    isplitr; · ipureintro; exact bool_decode_encode_ret T nextB
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, Size.fromBytesConst 1, Align.ONE
      isplitr; · ipureintro; exact ⟨trivial, hprov, hoff, hlay_bool, hlay_ret, hal_ty, rfl⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · ipureintro; trivial
  · have h' : (if currB = true then (1 : Int) else 0) ≠ (if oldB = true then (1 : Int) else 0) :=
      fun heq => h (hbool_eq.mp heq)
    simp only [h, h', ↓reduceIte]
    iexists [.Init (if oldB then 1 else 0) p0]
    isplitr; · ipureintro; exact hold_dec
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, Size.fromBytesConst 1, Align.ONE
      isplitr; · ipureintro; exact ⟨trivial, hprov, hoff, hlay_bool, hlay_ret, hal_ty, hlen⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · ipureintro; trivial

end AtomicBoolWP

/-! ## Section 3: Atomic Thin Pointer WP Rules & `usize` CAS Bridge -/

section AtomicPtrWP

private theorem thin_ptr_layout (T : Type) [Target T] (pt : PtrType) (hmeta : pt.metaKind = .None) :
    (Ty.Ptr pt).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
  have hmk : (pt.metaKind == .None) = true := by rw [hmeta]; rfl
  unfold Ty.layout
  simp only [hmk, ↓reduceIte]
  rfl

private theorem thin_ptr_layout? (T : Type) [Target T] (pt : PtrType) (hmeta : pt.metaKind = .None) :
    (Ty.Ptr pt).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
  have hmk : (pt.metaKind == .None) = true := by rw [hmeta]; rfl
  unfold Ty.layout?
  simp [hmk]

private theorem thin_ptr_asWidePair_none (T : Type) [Target T] (pt : PtrType) (hmeta : pt.metaKind = .None) :
    pt.asWidePair T = .ret none := by
  have hmk : (pt.metaKind == .None) = true := by rw [hmeta]; rfl
  unfold PtrType.asWidePair
  simp only [hmk, ↓reduceIte]
  rfl

private theorem ty_decode_thin_ptr_eq (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (pt : PtrType) (hmeta : pt.metaKind = .None) (bs : SpecList (AbstractByte Prov)) :
    Ty.decode T (.Ptr pt) bs = (do
      let ptr ← decodePtr T bs
      return Value.Ptr (ptr.widen none)) := by
  have hasWide : pt.asWidePair T = .ret none := thin_ptr_asWidePair_none T pt hmeta
  unfold Ty.decode
  change (OptionT.lift (pt.asWidePair T) >>= _) = _
  rw [hasWide]
  rfl

private theorem thin_ptr_encode_eq (T : Type) [Target T] (pt : PtrType) (hmeta : pt.metaKind = .None)
    (valPtr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds valPtr.addr .Unsigned (Target.ptrSize T) = true) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      Ty.encode T (.Ptr pt) (.Ptr (valPtr.widen none)) = .ret bs ∧
      bs.length = (Target.ptrSize T).bytesNat ∧
      OptionT.run (Ty.decode T (.Ptr pt) bs) = .ret (some (.Ptr (valPtr.widen none))) := by
  obtain ⟨bs_u8, _, henc_ptr, _⟩ := encodePtr_eq_ret T valPtr hinb
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b =>
      AbstractByte.Init b (valPtr.provenance.map (fun provenance => ⟨provenance, i⟩))
  have hasWide : pt.asWidePair T = .ret none := thin_ptr_asWidePair_none T pt hmeta
  have henc_ty : Ty.encode T (.Ptr pt) (.Ptr (valPtr.widen none)) = .ret bs := by
    unfold Ty.encode
    simp only [hasWide, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte,
      pure_bind]
    exact henc_ptr
  have hlen : bs.length = (Target.ptrSize T).bytesNat :=
    encodePtr_length T valPtr bs ((runPanic_eq_ok_iff _ _).mpr henc_ptr)
  have hdec_ptr : OptionT.run (decodePtr T bs) = .ret (some valPtr) :=
    decodePtr_encodePtr_ret T valPtr bs ((runPanic_eq_ok_iff _ _).mpr henc_ptr)
  have hdec_ty : OptionT.run (Ty.decode T (.Ptr pt) bs) = .ret (some (.Ptr (valPtr.widen none))) := by
    rw [ty_decode_thin_ptr_eq T pt hmeta bs, OptionT.run_bind, hdec_ptr]
    simp only [Option.elimM]
    rfl
  exact ⟨bs, henc_ty, hlen, hdec_ty⟩

private theorem decodePtr_decodeIntBytes_local (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (sub : SpecList (AbstractByte Prov)) (ptr : ThinPointer Prov)
    (hdec : OptionT.run (decodePtr T sub) = ITree.ret (some ptr)) :
    sub.length = (Target.ptrSize T).bytesNat ∧
    OptionT.run (decodeIntBytes T ⟨.Unsigned, Target.ptrSize T⟩ sub) = ITree.ret (some ptr.addr) := by
  unfold decodePtr at hdec
  by_cases hlen : (sub.len != (Target.ptrSize T).bytes) = true
  · simp only [hlen, ↓reduceIte, specPanic, bind] at hdec
    cases hdec
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
    have hblen : sub.length = (Target.ptrSize T).bytesNat := by
      have hbeq : (sub.len == (Target.ptrSize T).bytes) = true := by
        cases h : (sub.len == (Target.ptrSize T).bytes) <;> simp_all [bne]
      exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes, Size.bytesNat] using beq_iff_eq.mp hbeq)
    obtain ⟨bytes_data, hmap_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hmap : sub.mapM AbstractByte.data = some bytes_data := by
      have hm := optionT_run_mk_eq_ret _ _ hmap_opt
      simp only [Pure.pure, ITree.pure, ITree.ret.injEq] at hm
      exact hm
    obtain ⟨addr, haddr_opt, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    have haddr := optionT_run_lift_eq_ret ((Target.endianness T).decode .Unsigned bytes_data) addr haddr_opt
    obtain ⟨byte0, _, h3⟩ := optionT_run_bind_eq_ret _ _ _ h2
    simp only [OptionT.run, Pure.pure] at h3
    have haddr_eq : addr = ptr.addr := by cases h3; rfl
    rw [haddr_eq] at haddr
    refine ⟨hblen, ?_⟩
    unfold decodeIntBytes
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    change OptionT.run ((OptionT.mk (Pure.pure (sub.mapM AbstractByte.data))) >>=
      (fun bd => OptionT.lift ((Target.endianness T).decode .Unsigned bd))) = _
    rw [hmap]
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift, Option.elim]
    rw [haddr]; rfl

/-- General mask-polymorphic `AtomicLoad` WP rule for any thin pointer type `Ty.Ptr pt`
(`pt.metaKind = .None`), threading dereferenceability witness `D`. -/
theorem iwp_evalIntrinsic_atomicLoad_ptr_place_gen {T : Type} [Target T]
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
    (hDeref : ∀ (vp : ThinPointer (BasicProvenance Unit)),
      D vp ∗ ptr_valid T env (vp.widen none) pt ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr (vp.widen none)) (.Ptr pt)).run) @>
          langH T SpawnOblig NoErrPost; Ms {{ fun () => D vp }})
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq valPtr,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt)
          ={E, Ms}=∗ D valPtr ∗ (D valPtr -∗ Φ (.Ptr (ThinPointer.widen valPtr none), self)))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Ptr pt)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  let Dval : Value (BasicProvenance Unit) → IProp GF := fun v =>
    match v with
    | .Ptr p => D p.thin_pointer
    | _ => iprop(⌜False⌝)
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place_gen SpawnOblig TermPost tid self env
    ptr ptrTy (.Ptr pt) (Target.ptrSize T) (Target.ptrAlign T) atomicAlign Dval
    (thin_ptr_layout T pt hmeta) hab hmax hal
    (fun v => by
      cases v with
      | Ptr vp =>
        rcases vp with ⟨tp, m⟩
        dsimp only [Dval]
        unfold val_valid
        iintro ⟨HD, Hpv⟩
        have hmn : ∀ p : Pointer (BasicProvenance Unit),
            ptr_valid T env p pt ⊢@{IProp GF} ⌜p.metadata = none⌝ ∗ ptr_valid T env p pt := by
          intro p
          unfold ptr_valid
          iintro ⟨%h1, %h2, Hsp⟩
          have hm : p.metadata = none := by
            rw [hmeta] at h2
            cases hp : p.metadata <;> simp_all
          isplitr; · ipureintro; exact hm
          isplitr; · ipureintro; exact h1
          isplitr; · ipureintro; exact h2
          iexact Hsp
        icases (hmn ⟨tp, m⟩) $$ Hpv with ⟨%hvp_none, Hpv'⟩
        dsimp only at hvp_none
        subst hvp_none
        have hD' := hDeref tp
        dsimp only [ThinPointer.widen] at hD'
        iapply hD' $$ [HD Hpv']
        isplitl [HD]; · iexact HD
        iexact Hpv'
      | _ =>
        dsimp only [Dval]; iintro ⟨%hf, _⟩; cases hf) Φ)
  iexists E
  imod Hopen with ⟨%dq, %valPtr, Hpts, Hclose⟩
  imodintro
  iexists dq, (.Ptr (valPtr.widen none))
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  imod Hclose $$ Hpts' with ⟨HD, Hrest⟩
  imodintro
  have hd_eq : Dval (Value.Ptr (valPtr.widen none)) = D valPtr := rfl
  isplitl [HD]
  · rw [hd_eq]; iexact HD
  · iintro HD'
    iapply Hrest
    rw [← hd_eq]; iexact HD'

/-- Mask-polymorphic `AtomicLoad` WP rule for any thin non-safe pointer type `Ty.Ptr pt`
(`pt.metaKind = .None`, `pt.safePointee = none` — in particular `Ty.Ptr (.Raw .None)`,
matching `AtomicPtr<T>`). -/
theorem iwp_evalIntrinsic_atomicLoad_ptr_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq valPtr,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt)
          ={E, Ms}=∗ Φ (.Ptr (ThinPointer.widen valPtr none), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Ptr pt)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hno : (Ty.Ptr pt).hasNoSafePtrs = true := by
    unfold Ty.hasNoSafePtrs; simp [hsafe]
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_ptr_place_gen SpawnOblig TermPost tid self env
    ptr ptrTy pt atomicAlign (fun _ => iprop(emp)) hmeta hab hmax hal
    (fun vp => by
      iintro ⟨_, Hpv⟩
      iapply (iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid env
        (.Ptr (vp.widen none)) (.Ptr pt) hno)
      unfold val_valid; iexact Hpv) Φ)
  iexists E
  imod Hopen with ⟨%dq, %valPtr, Hpts, Hclose⟩
  imodintro
  iexists dq, valPtr
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  imod Hclose $$ Hpts' with Hφ
  imodintro
  isplitr; · ipureintro; trivial
  iintro _; iexact Hφ

/-- Convenience `AtomicLoad` WP rule specialized to raw thin pointers `Ty.Ptr (.Raw .None)`. -/
theorem iwp_evalIntrinsic_atomicLoad_rawPtr_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (atomicAlign : Align)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq valPtr,
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr (.Raw .None)) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen valPtr none)) (.Ptr (.Raw .None))
          ={E, Ms}=∗ Φ (.Ptr (ThinPointer.widen valPtr none), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] (.Ptr (.Raw .None))).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} :=
  iwp_evalIntrinsic_atomicLoad_ptr_place SpawnOblig TermPost tid self env
    ptr ptrTy (.Raw .None) atomicAlign rfl rfl hab hmax hal Φ

/-- Mask-polymorphic `AtomicStore` WP rule for any thin pointer type `Ty.Ptr pt`
(`pt.metaKind = .None`) lifted to `place_pts_uninit` (without `Target.WidePtrWf` or `Ty.Wf`). -/
theorem iwp_evalIntrinsic_atomicStore_ptr_place_uninit {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(ptr_valid T env (valPtr.widen none) pt ∗
      ∃ (E : CoPset), |={Ms, E}=>
        place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr pt) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr pt)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨#Hpv, %E, Hopen⟩
  ihave %hchk := ptr_valid_checkPtr env (valPtr.widen none) pt $$ Hpv
  have hchk_val : (env.checkValue (.Ptr (valPtr.widen none)) (.Ptr pt)).run = .ret (.ok ()) := by
    unfold GlobalEnv.checkValue; exact hchk
  icases (show ptr_valid T env (valPtr.widen none) pt ⊢@{IProp GF}
      ⌜SpecInt.inBounds valPtr.addr .Unsigned (Target.ptrSize T) = true⌝ from by
      unfold ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h) $$ Hpv with %hinb
  obtain ⟨new_bs, henc, hnew_len, hnew_dec⟩ := thin_ptr_encode_eq T pt hmeta valPtr hinb
  have hnz : (Target.ptrSize T).isZero = false := size_isZero_false_of_alignFromBytes hab
  have hne : new_bs ≠ [] := by
    intro h
    rw [h, List.length_nil] at hnew_len
    simp only [Size.isZero] at hnz
    cases hsraw : (Target.ptrSize T).raw with
    | zero => simp [hsraw] at hnz
    | succ _ => simp [Size.bytesNat, hsraw] at hnew_len
  iapply (iwp_evalIntrinsic_atomicStore SpawnOblig TermPost tid self env ptr ptrTy
    (.Ptr (valPtr.widen none)) (.Ptr pt) (Target.ptrSize T) (Target.ptrAlign T) atomicAlign new_bs
    (thin_ptr_layout T pt hmeta) hab hmax hchk_val henc hal hne Φ)
  iexists E
  imod Hopen with ⟨Huninit, Hclose⟩
  imodintro
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr pt) ⊢@{IProp GF}
      iprop(∃ obs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) obs (.Ptr pt)) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%obs, Hraw⟩
  unfold place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩
  have hsz' : sz' = Target.ptrSize T := by
    rw [thin_ptr_layout T pt hmeta] at hlay_ret
    injection hlay_ret with hs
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
  unfold place_pts place_pts_raw val_valid
  iexists new_bs
  isplitr; · ipureintro; exact hnew_dec
  isplitl [Hsl']
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, hal_ty, by rw [hsz']; exact hnew_len⟩
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · iexact Hpv

/-- Mask-polymorphic `AtomicStore` WP rule for any thin pointer type `Ty.Ptr pt`
(`pt.metaKind = .None`) lifted to `place_pts`. -/
theorem iwp_evalIntrinsic_atomicStore_ptr_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(ptr_valid T env (valPtr.widen none) pt ∗
      ∃ (E : CoPset), |={Ms, E}=>
        ∃ oldVal,
          place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
          (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
            ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr pt)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro ⟨Hpv, %E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_ptr_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy valPtr pt atomicAlign hmeta hab hmax hal Φ)
  isplitl [Hpv]; · iexact Hpv
  iexists E
  imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro
  isplitl [Hpts]
  · iapply (place_pts_to_uninit T env _ (.own 1) oldVal (.Ptr pt)) $$ Hpts
  · iexact Hclose

/-- Convenience `AtomicStore` WP rule specialized to raw thin pointers `Ty.Ptr (.Raw .None)`
lifted to `place_pts_uninit`, requiring only `SpecInt.inBounds valPtr.addr .Unsigned (Target.ptrSize T) = true`. -/
theorem iwp_evalIntrinsic_atomicStore_rawPtr_place_uninit {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr (.Raw .None))
        ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr (.Raw .None))] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro Hopen
  iapply (iwp_evalIntrinsic_atomicStore_ptr_place_uninit SpawnOblig TermPost tid self env
    ptr ptrTy valPtr (.Raw .None) atomicAlign rfl hab hmax hal Φ)
  isplitr
  · unfold ptr_valid; simp only [PtrType.safePointee]
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; trivial
    itrivial
  · iexact Hopen

/-- Convenience `AtomicStore` WP rule specialized to raw thin pointers `Ty.Ptr (.Raw .None)`,
requiring only `SpecInt.inBounds valPtr.addr .Unsigned (Target.ptrSize T) = true`. -/
theorem iwp_evalIntrinsic_atomicStore_rawPtr_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ oldVal,
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr (.Raw .None)) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr (.Raw .None))
          ={E, Ms}=∗ Φ (unitValue, self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr (.Raw .None))] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro Hopen
  iapply (iwp_evalIntrinsic_atomicStore_ptr_place SpawnOblig TermPost tid self env
    ptr ptrTy valPtr (.Raw .None) atomicAlign rfl hab hmax hal Φ)
  isplitr
  · unfold ptr_valid; simp only [PtrType.safePointee]
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; trivial
    itrivial
  · iexact Hopen

private theorem usizeTy_layout (T : Type) [Target T] (atomicAlign : Align)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign) :
    (Ty.Int (IntType.usizeTy T)).layout T =
      .ret (.Sized (Target.ptrSize T) (min atomicAlign (Target.intMaxAlign T))) := by
  unfold Ty.layout IntType.align IntType.usizeTy
  simp only [hab, Option.unwrapM, Pure.pure, Specr.ITree.pure]
  rfl

private theorem usizeTy_layout? (T : Type) [Target T] (atomicAlign : Align)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign) :
    (Ty.Int (IntType.usizeTy T)).layout? T =
      some (.Sized (Target.ptrSize T) (min atomicAlign (Target.intMaxAlign T))) := by
  unfold Ty.layout? IntType.align? IntType.usizeTy
  simp [hab]

private theorem thin_ptr_decode_to_usize (T : Type) [Target T] (pt : PtrType) (hmeta : pt.metaKind = .None)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (valPtr : ThinPointer (BasicProvenance Unit))
    (hdec : OptionT.run (Ty.decode T (.Ptr pt) bs) = .ret (some (.Ptr (valPtr.widen none)))) :
    bs.length = (Target.ptrSize T).bytesNat ∧
    OptionT.run (Ty.decode T (.Int (IntType.usizeTy T)) bs) = .ret (some (.Int valPtr.addr)) := by
  have hdec_ptr : OptionT.run (decodePtr T bs) = .ret (some valPtr) := by
    rw [ty_decode_thin_ptr_eq T pt hmeta bs] at hdec
    obtain ⟨p', hp', hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    change ITree.ret (some (Value.Ptr (p'.widen none))) =
      ITree.ret (some (Value.Ptr (valPtr.widen none))) at hret
    cases hret; exact hp'
  obtain ⟨hlen, hdec_int⟩ := decodePtr_decodeIntBytes_local T bs valPtr hdec_ptr
  refine ⟨hlen, ?_⟩
  unfold Ty.decode IntType.usizeTy
  rw [OptionT.run_bind, hdec_int]
  simp only [Option.elimM]
  rfl

/-- Representation bridge from a thin-pointer `place_pts` to an unsigned `usize` (`IntType.usizeTy T`) `place_pts`. -/
theorem place_pts_ptr_to_usize {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (valPtr : ThinPointer (BasicProvenance Unit)) (pt : PtrType) (atomicAlign : Align)
    (hmeta : pt.metaKind = .None)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hal : atomicAlign.isAligned p.ptr.thin_pointer.addr = true) :
    place_pts T env p dq (.Ptr (valPtr.widen none)) (.Ptr pt) ⊢@{IProp GF}
      place_pts T env p dq (.Int valPtr.addr) (.Int (IntType.usizeTy T)) := by
  unfold place_pts place_pts_raw val_valid ptr_valid
  iintro ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩, ⟨%hinb, _, _⟩⟩
  obtain ⟨hlen_ptr, hdec_u⟩ := thin_ptr_decode_to_usize T pt hmeta bs valPtr hdec
  have hal_u : (min atomicAlign (Target.intMaxAlign T)).isAligned p.ptr.thin_pointer.addr = true :=
    Align.isAligned_of_le (align_min_le_left atomicAlign (Target.intMaxAlign T)) hal
  iexists bs
  isplitr; · ipureintro; exact hdec_u
  isplitl [Hsl]
  · iexists id, kind, ba, asz, aal, off, Target.ptrSize T, (min atomicAlign (Target.intMaxAlign T))
    isplitr
    · ipureintro
      exact ⟨hpa, hprov, hoff, usizeTy_layout? T atomicAlign hab,
        usizeTy_layout T atomicAlign hab, hal_u, hlen_ptr⟩
    isplitr; · iexact Hinfo
    · iexact Hsl
  · ipureintro; exact hinb

/-- Mask-polymorphic `usize` (`IntType.usizeTy T`) `AtomicCompareExchange` WP rule operating
directly against a thin-pointer `place_pts`.

Note: `Thread.evalIntrinsicLang ... .AtomicCompareExchange` in `LangStep.lean` restricts `ret_ty`
to `.Int _` (throwing UB on `.Ptr _`). Rust's `AtomicPtr` CAS lowers to integer CAS on `usize`,
leaving the original `place_pts` (with provenance) untouched on failure and writing provenance-free
bytes (valid at `.Ptr (.Raw .None)`) on success. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldPtr,
        ⌜currAddr = ThinPointer.addr oldPtr → dq = .own 1⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt) ∗
        ((if currAddr = ThinPointer.addr oldPtr
          then place_pts T env { ptr := ptr.widen none, aligned := true } dq
            (.Ptr (({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit)).widen none))
            (.Ptr (.Raw .None))
          else place_pts T env { ptr := ptr.widen none, aligned := true } dq
            (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt))
          ={E, Ms}=∗ Φ (.Int (ThinPointer.addr oldPtr), self))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (ptr.widen none), ptrTy),
           (.Int currAddr, .Int (IntType.usizeTy T)),
           (.Int nextAddr, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnext_rep : (IntType.usizeTy T).canRepresent nextAddr = true := hnext_inb
  obtain ⟨bs_u8, henc_u8, hlen_u8⟩ := encodeIntBytes_eq_ret T (IntType.usizeTy T) nextAddr hnext_rep
    (Prov := BasicProvenance Unit)
  let next_bs : SpecList (AbstractByte (BasicProvenance Unit)) := bs_u8.map (fun b => .Init b none)
  have hnext_enc : Ty.encode T (.Int (IntType.usizeTy T)) (.Int nextAddr) = .ret next_bs := by
    unfold Ty.encode encodeIntBytes
    dsimp only
    rw [henc_u8]
    rfl
  have hnext_len : next_bs.length = (Target.ptrSize T).bytesNat := by
    simp [next_bs, hlen_u8, IntType.usizeTy, Size.bytesNat]
  have hnz : (Target.ptrSize T).isZero = false := size_isZero_false_of_alignFromBytes hab
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange SpawnOblig TermPost tid self env ptr ptrTy
    (IntType.usizeTy T) currAddr nextAddr (Target.ptrSize T)
    (min atomicAlign (Target.intMaxAlign T)) atomicAlign next_bs
    (usizeTy_layout T atomicAlign hab) hab hmax hnz hal hnext_rep hnext_enc hnext_len Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldPtr, %hdq, Hpts, Hclose⟩
  imodintro
  unfold place_pts place_pts_raw val_valid
  icases Hpts with ⟨%obs, %hold_dec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al',
    ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %hal_ty, %hlen⟩, #Hinfo, Hsl⟩, #Hpv⟩
  icases (show ptr_valid T env (oldPtr.widen none) pt ⊢@{IProp GF}
      ⌜SpecInt.inBounds oldPtr.addr .Unsigned (Target.ptrSize T) = true⌝ from by
      unfold ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h) $$ Hpv with %hold_inb
  obtain ⟨hlen_obs, hold_dec_u⟩ := thin_ptr_decode_to_usize T pt hmeta obs oldPtr hold_dec
  iexists id, kind, ba, asz, aal, off, dq, obs, oldPtr.addr
  isplitr
  · ipureintro
    refine ⟨?_, ?_, hlen_obs, hold_dec_u, hold_inb, hdq⟩
    · simpa [ThinPointer.widen] using hprov
    · simpa [ThinPointer.widen] using hoff
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  iapply Hclose
  by_cases h : currAddr = oldPtr.addr
  · simp only [h, ↓reduceIte]
    let nextPtr : ThinPointer (BasicProvenance Unit) := { addr := nextAddr, provenance := none }
    have hnext_ptr_eq : next_bs =
        SpecList.mapWithIdx bs_u8 (fun i b =>
          AbstractByte.Init b (nextPtr.provenance.map (fun provenance => ⟨provenance, i⟩))) := by
      simp only [next_bs, nextPtr, Option.map_none, SpecList.mapWithIdx]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp
    have hnext_ptr_enc : runPanic (encodePtr T nextPtr) = .ok next_bs := by
      rw [runPanic_eq_ok_iff]
      unfold encodePtr
      have henc_u8' : (Target.endianness T).encode Signedness.Unsigned (Target.ptrSize T) nextAddr =
          some bs_u8 := henc_u8
      rw [henc_u8']
      simp [Option.unwrapM, hnext_ptr_eq]; rfl
    have hnext_ptr_dec : OptionT.run (Ty.decode T (.Ptr (.Raw .None)) next_bs) =
        .ret (some (.Ptr (nextPtr.widen none))) := by
      have hd := decodePtr_encodePtr_ret T nextPtr next_bs hnext_ptr_enc
      rw [ty_decode_thin_ptr_eq T (.Raw .None) rfl next_bs, OptionT.run_bind, hd]
      simp only [Option.elimM]
      rfl
    iexists next_bs
    isplitr; · ipureintro; exact hnext_ptr_dec
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, Target.ptrSize T, Target.ptrAlign T
      have hlay_raw? : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
        thin_ptr_layout? T (.Raw .None) rfl
      have hlay_raw : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
        thin_ptr_layout T (.Raw .None) rfl
      have hal_raw : (Target.ptrAlign T).isAligned ({ ptr := ptr.widen none, aligned := true } :
          Place (BasicProvenance Unit)).ptr.thin_pointer.addr = true := by
        rw [thin_ptr_layout? T pt hmeta] at hlay_opt
        cases hlay_opt
        exact hal_ty
      isplitr
      · ipureintro
        exact ⟨trivial, hprov, hoff, hlay_raw?, hlay_raw, hal_raw, hnext_len⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · unfold ptr_valid; simp only [PtrType.safePointee]
      isplitr; · ipureintro; exact hnext_inb
      isplitr; · ipureintro; trivial
      itrivial
  · simp only [h, ↓reduceIte]
    iexists obs
    isplitr; · ipureintro; exact hold_dec
    isplitl [Hsl']
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr; · ipureintro; exact ⟨trivial, hprov, hoff, hlay_opt, hlay_ret, hal_ty, hlen⟩
      isplitr; · iexact Hinfo
      · iexact Hsl'
    · iexact Hpv

/-- Specialization of `iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_place` to raw thin
pointers `Ty.Ptr (.Raw .None)`. -/
theorem iwp_evalIntrinsic_atomicCompareExchange_usize_rawPtr_place {T : Type} [Target T]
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
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(∃ (E : CoPset), |={Ms, E}=>
      ∃ dq oldPtr,
        ⌜currAddr = ThinPointer.addr oldPtr → dq = .own 1⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr (.Raw .None)) ∗
        (place_pts T env { ptr := ptr.widen none, aligned := true } dq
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
  iapply (iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_place SpawnOblig TermPost tid self env
    ptr ptrTy (.Raw .None) currAddr nextAddr atomicAlign rfl hab hmax hal hnext_inb Φ)
  iexists E
  imod Hopen with ⟨%dq, %oldPtr, %hdq, Hpts, Hclose⟩
  imodintro
  iexists dq, oldPtr
  isplitr; · ipureintro; exact hdq
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'
  iapply Hclose
  by_cases h : currAddr = oldPtr.addr
  · icases (show (if currAddr = oldPtr.addr
        then place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr (({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit)).widen none))
          (.Ptr (.Raw .None))
        else place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr (oldPtr.widen none)) (.Ptr (.Raw .None))) ⊢@{IProp GF}
        place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr ((if currAddr = oldPtr.addr
            then ({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit))
            else oldPtr).widen none))
          (.Ptr (.Raw .None)) from by
        simp only [h, ↓reduceIte]; exact .rfl) $$ Hpts' with Hpts''
    iexact Hpts''
  · icases (show (if currAddr = oldPtr.addr
        then place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr (({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit)).widen none))
          (.Ptr (.Raw .None))
        else place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr (oldPtr.widen none)) (.Ptr (.Raw .None))) ⊢@{IProp GF}
        place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Ptr ((if currAddr = oldPtr.addr
            then ({ addr := nextAddr, provenance := none } : ThinPointer (BasicProvenance Unit))
            else oldPtr).widen none))
          (.Ptr (.Raw .None)) from by
        simp only [h, ↓reduceIte]; exact .rfl) $$ Hpts' with Hpts''
    iexact Hpts''

end AtomicPtrWP

/-! ## Section 4: Persistent Read-Only Global Memory (`global_ro_pts`, `global_ro_pts_raw`) -/

section GlobalReadOnly

/-- Persistent read-only byte-level ownership of a named global allocation. -/
def global_ro_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) : IProp GF :=
  iprop(⌜env.global_ptrs.get gname = some p.ptr.thin_pointer ∧ p.ptr.metadata = none⌝ ∗
    place_pts_raw T env p .discard bs ty)

/-- Persistent read-only typed ownership of a named global allocation. -/
def global_ro_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) : IProp GF :=
  iprop(⌜env.global_ptrs.get gname = some p.ptr.thin_pointer ∧ p.ptr.metadata = none⌝ ∗
    place_pts T env p .discard v ty)

instance global_ro_pts_raw_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    Persistent (PROP := IProp GF) (global_ro_pts_raw T env gname p bs ty) := by
  unfold global_ro_pts_raw; infer_instance

instance global_ro_pts_raw_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    Timeless (PROP := IProp GF) (global_ro_pts_raw T env gname p bs ty) := by
  unfold global_ro_pts_raw; infer_instance

instance global_ro_pts_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Persistent (PROP := IProp GF) (global_ro_pts T env gname p v ty) := by
  unfold global_ro_pts; infer_instance

instance global_ro_pts_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Timeless (PROP := IProp GF) (global_ro_pts T env gname p v ty) := by
  unfold global_ro_pts; infer_instance

/-- Freeze fractional/mutable `place_pts_raw` of a global into persistent `global_ro_pts_raw`. -/
theorem global_ro_pts_raw_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty)
    (hget : env.global_ptrs.get gname = some p.ptr.thin_pointer)
    (hmeta : p.ptr.metadata = none) :
    ⊢@{IProp GF} place_pts_raw T env p dq bs ty ==∗ global_ro_pts_raw T env gname p bs ty := by
  iintro Hraw
  imod place_pts_raw_persist T env p dq bs ty $$ Hraw with Hraw'
  imodintro
  unfold global_ro_pts_raw
  isplitr; · ipureintro; exact ⟨hget, hmeta⟩
  iexact Hraw'

/-- Freeze fractional/mutable `place_pts` of a global into persistent `global_ro_pts`. -/
theorem global_ro_pts_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hget : env.global_ptrs.get gname = some p.ptr.thin_pointer)
    (hmeta : p.ptr.metadata = none) :
    ⊢@{IProp GF} place_pts T env p dq v ty ==∗ global_ro_pts T env gname p v ty := by
  iintro Hpts
  imod place_pts_persist T env p dq v ty $$ Hpts with Hpts'
  imodintro
  unfold global_ro_pts
  isplitr; · ipureintro; exact ⟨hget, hmeta⟩
  iexact Hpts'

/-- Construct `global_ro_pts` from `global_ro_pts_raw`, a decode proof, and `val_valid`. -/
theorem global_ro_pts_of_raw_decode (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hdec : OptionT.run (ty.decode T bs) = ITree.ret (some v)) :
    ⊢@{IProp GF} global_ro_pts_raw T env gname p bs ty -∗
      val_valid T env v ty -∗ global_ro_pts T env gname p v ty := by
  unfold global_ro_pts_raw global_ro_pts
  iintro ⟨%hg, Hraw⟩ Hv
  isplitr; · ipureintro; exact hg
  iapply place_pts_of_decode T env p .discard v bs ty hdec $$ Hraw Hv

private theorem initGlobalBytes_forIn_length (T : Type) [Target T]
    (global_ptrs : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (rels : List (Offset × Relocation))
    (init_bs bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hloop : (forIn (m := PanicM) rels init_bs fun (p : Offset × Relocation) bytes => do
        let base ← global_ptrs.indexAtM p.2.name
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← encodePtr T ptr
        let bytes ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
        Pure.pure (ForInStep.yield bytes)) = .ret bs) :
    bs.length = init_bs.length := by
  induction rels generalizing init_bs with
  | nil =>
    cases hloop; rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, relocation⟩
    simp only [List.forIn_cons, bind_assoc] at hloop
    cases hb : global_ptrs.indexAtM relocation.name with
    | vis e k =>
      change ITree.bind (global_ptrs.indexAtM relocation.name) _ = _ at hloop
      rw [hb] at hloop; cases hloop
    | ret base =>
      change ITree.bind (global_ptrs.indexAtM relocation.name) _ = _ at hloop
      rw [hb] at hloop
      simp only [ITree.bind, Pure.pure, ITree.pure] at hloop
      cases he : encodePtr T (base.wrappingOffset T relocation.offset.bytes) with
      | vis e k =>
        change ITree.bind (encodePtr T _) _ = _ at hloop
        rw [he] at hloop; cases hloop
      | ret enc =>
        change ITree.bind (encodePtr T _) _ = _ at hloop
        rw [he] at hloop
        simp only [ITree.bind] at hloop
        cases hw : SpecList.writeSubsliceAtIndexM init_bs i.bytes enc with
        | vis e k =>
          change ITree.bind (SpecList.writeSubsliceAtIndexM init_bs i.bytes enc) _ = _ at hloop
          rw [hw] at hloop; cases hloop
        | ret next_bs =>
          change ITree.bind (SpecList.writeSubsliceAtIndexM init_bs i.bytes enc) _ = _ at hloop
          rw [hw] at hloop
          simp only [ITree.bind] at hloop
          have hlen1 := (_root_.MiniRust.writeSubsliceAtIndexM_spec init_bs enc next_bs i.bytes hw).2.2.2
          exact (ih next_bs hloop).trans hlen1

private theorem initGlobalBytes_length (T : Type) [Target T]
    (global_ptrs : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (g : Global) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hinit : initGlobalBytes T global_ptrs g = .ret bs) :
    bs.length = g.bytes.length := by
  unfold initGlobalBytes at hinit
  change ITree.bind (forIn (m := PanicM) g.relocations (g.bytes.map fun b => match b with
      | some x => AbstractByte.Init x none
      | none => AbstractByte.Uninit) _) _ = _ at hinit
  cases hf : forIn (m := PanicM) g.relocations (g.bytes.map fun b => match b with
      | some x => AbstractByte.Init x none
      | none => AbstractByte.Uninit)
      (fun (p : Offset × Relocation) bytes => do
        let base ← global_ptrs.indexAtM p.2.name
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← encodePtr T ptr
        let bytes ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
        Pure.pure (ForInStep.yield bytes)) with
  | vis e k => rw [hf] at hinit; cases hinit
  | ret bs' =>
    rw [hf] at hinit
    simp only [ITree.bind, Pure.pure, ITree.pure, ITree.ret.injEq] at hinit
    subst hinit
    exact (initGlobalBytes_forIn_length T global_ptrs g.relocations _ bs' hf).trans (by simp)

/-- Freeze an initialized global allocation `global_init_res` from `MachineInit` into
persistent `global_ro_pts_raw` (preserving `alloc_info`, all pure initialization facts, and
`alloc_alive`). -/
theorem global_ro_pts_raw_of_init_res (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (g : Global)
    (ty : Ty) (tyAlign : Align)
    (hlay : ty.layout? T = some (.Sized ⟨g.bytes.length⟩ tyAlign))
    (hal_le : tyAlign ≤ g.align) :
    ⊢@{IProp GF} global_init_res T env (gname, g) ==∗
      ∃ ptr id bs,
        ⌜env.global_ptrs.get gname = some ptr ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          g.align.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + (g.bytes.length : Int)) .Unsigned (Target.ptrSize T) = true ∧
          initGlobalBytes T env.global_ptrs g = .ret bs⌝ ∗
        alloc_info (T := T) id .Global ptr.addr ⟨g.bytes.length⟩ g.align ∗
        global_ro_pts_raw T env gname { ptr := ThinPointer.widen ptr none, aligned := true } bs ty ∗
        alloc_alive (T := T) id .Global ⟨g.bytes.length⟩ (.own 1) := by
  unfold global_init_res
  iintro ⟨%ptr, %id, %bs, ⟨%hget, %hprov, %hpos, %hal_g, %hinb, %hinit⟩, #Hinfo, Halive, Hsl⟩
  have hlen : bs.length = g.bytes.length := initGlobalBytes_length T env.global_ptrs g bs hinit
  have hal_ty : tyAlign.isAligned ptr.addr = true := Align.isAligned_of_le hal_le hal_g
  have hlay_ret := Ty.layout_eq_ret_of_layout? T ty (.Sized ⟨g.bytes.length⟩ tyAlign) hlay
  imod alloc_slice_pts_persist (T := T) id ⟨0⟩ (.own 1) bs $$ Hsl with Hsl'
  imodintro
  iexists ptr, id, bs
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal_g, hinb, hinit⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl']
  · unfold global_ro_pts_raw place_pts_raw
    isplitr; · ipureintro; exact ⟨hget, rfl⟩
    iexists id, AllocationKind.Global, ptr.addr, ⟨g.bytes.length⟩, g.align, ⟨0⟩, ⟨g.bytes.length⟩, tyAlign
    isplitr
    · ipureintro
      refine ⟨rfl, ?_, ?_, hlay, hlay_ret, ?_, ?_⟩
      · simpa [ThinPointer.widen] using hprov
      · simp [ThinPointer.widen, Size.bytes]
      · simpa [ThinPointer.widen] using hal_ty
      · simpa [Size.bytesNat] using hlen
    isplitr; · iexact Hinfo
    · iexact Hsl'
  · iexact Halive

/-- Freeze an initialized global allocation `global_init_res` from `MachineInit` into
persistent `global_ro_pts_raw` and persistent `alloc_alive ... .discard`. -/
theorem global_ro_pts_raw_of_init_res_persist_alive (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (g : Global)
    (ty : Ty) (tyAlign : Align)
    (hlay : ty.layout? T = some (.Sized ⟨g.bytes.length⟩ tyAlign))
    (hal_le : tyAlign ≤ g.align) :
    ⊢@{IProp GF} global_init_res T env (gname, g) ==∗
      ∃ ptr id bs,
        ⌜env.global_ptrs.get gname = some ptr ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          g.align.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + (g.bytes.length : Int)) .Unsigned (Target.ptrSize T) = true ∧
          initGlobalBytes T env.global_ptrs g = .ret bs⌝ ∗
        alloc_info (T := T) id .Global ptr.addr ⟨g.bytes.length⟩ g.align ∗
        global_ro_pts_raw T env gname { ptr := ThinPointer.widen ptr none, aligned := true } bs ty ∗
        alloc_alive (T := T) id .Global ⟨g.bytes.length⟩ .discard := by
  iintro Hinit
  imod global_ro_pts_raw_of_init_res T env gname g ty tyAlign hlay hal_le $$ Hinit with
    ⟨%ptr, %id, %bs, %hp, #Hinfo, #Hro, Halive⟩
  imod alloc_alive_persist (T := T) id .Global ⟨g.bytes.length⟩ (.own 1) $$ Halive with #Halive'
  imodintro
  iexists ptr, id, bs
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hinfo
  isplitr; · iexact Hro
  iexact Halive'

/-- Two `global_ro_pts` assertions at the same `gname` agree on both `p` and `v`. -/
theorem global_ro_pts_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName)
    (p1 p2 : Place (BasicProvenance Unit)) (v1 v2 : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} global_ro_pts T env gname p1 v1 ty -∗
      global_ro_pts T env gname p2 v2 ty -∗
      ⌜p1 = p2 ∧ v1 = v2⌝ := by
  rcases p1 with ⟨⟨tp1, m1⟩, al1⟩
  rcases p2 with ⟨⟨tp2, m2⟩, al2⟩
  unfold global_ro_pts
  iintro ⟨⟨%hg1, %hm1⟩, Hp1⟩ ⟨⟨%hg2, %hm2⟩, Hp2⟩
  dsimp only at hg1 hg2 hm1 hm2
  have htp : tp1 = tp2 := by
    rw [hg1] at hg2; exact Option.some.inj hg2
  subst htp; subst hm1; subst hm2
  have haligned : ∀ p v, place_pts T env p .discard v ty ⊢@{IProp GF}
      ⌜p.aligned = true⌝ ∗ place_pts T env p .discard v ty := by
    intro p v
    unfold place_pts place_pts_raw
    iintro ⟨%bs, %hdec, ⟨%id, %k, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩, Hv⟩
    isplitr; · ipureintro; exact hp.1
    iexists bs; isplitr; · ipureintro; exact hdec
    isplitl [Hsl]
    · iexists id, k, ba, asz, aal, off, sz, al
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hi
      · iexact Hsl
    · iexact Hv
  icases (haligned ⟨⟨tp1, none⟩, al1⟩ v1) $$ Hp1 with ⟨%hal1, Hp1'⟩
  icases (haligned ⟨⟨tp1, none⟩, al2⟩ v2) $$ Hp2 with ⟨%hal2, Hp2'⟩
  dsimp only at hal1 hal2
  subst hal1; subst hal2
  ihave %hv := place_pts_agree T env ⟨⟨tp1, none⟩, true⟩ .discard .discard v1 v2 ty $$ Hp1' Hp2'
  ipureintro; exact ⟨rfl, hv⟩

/-- Persistent read-only `iwp_placeLoad` from `global_ro_pts` (zero ownership consumed),
threading a dereferenceability witness `D`. -/
theorem global_ro_pts_load {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName)
    (p : Place (BasicProvenance Unit)) (v : Value (BasicProvenance Unit)) (ty : Ty)
    (D : IProp GF)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    global_ro_pts T env gname p v ty ∗ D ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ D }} := by
  unfold global_ro_pts
  iintro ⟨⟨_, Hp⟩, HD⟩
  ihave Hwp := iwp_placeLoad SpawnOblig TermPost tid env p .discard v ty D hwf hDeref $$ [Hp HD]
  · isplitl [Hp]; · iexact Hp
    iexact HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, _, HD'⟩
  isplitr; · ipureintro; exact hres
  iexact HD'

/-- Persistent read-only `iwp_placeLoad` from `global_ro_pts` when `ty.hasNoSafePtrs = true`
(requiring no dereferenceability side condition and consuming zero ownership). -/
theorem global_ro_pts_load_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName)
    (p : Place (BasicProvenance Unit)) (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    global_ro_pts T env gname p v ty ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ }} := by
  unfold global_ro_pts
  iintro ⟨_, Hp⟩
  ihave Hwp := iwp_placeLoad_noSafePtrs SpawnOblig TermPost tid env p .discard v ty hwf hno $$ Hp
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, _⟩
  ipureintro; exact hres

/-- Persistent mask-polymorphic `AtomicLoad` from `global_ro_pts` when `ty.hasNoSafePtrs = true`. -/
theorem global_ro_pts_atomicLoad_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (gname : GlobalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : ty.layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true)
    (hno : ty.hasNoSafePtrs = true) :
    global_ro_pts T env gname { ptr := ThinPointer.widen ptr none, aligned := true } v ty ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (ptr.widen none), ptrTy)] ty).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (v, self)⌝ }} := by
  unfold global_ro_pts
  iintro ⟨_, #Hp⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place_noSafePtrs SpawnOblig TermPost tid self env
    ptr ptrTy ty size tyAlign atomicAlign hlay hab hmax hal hno)
  iexists Ms
  imodintro
  iexists .discard, v
  isplitr; · iexact Hp
  iintro _; imodintro; ipureintro; rfl

end GlobalReadOnly

end LLBC.IrisExt
