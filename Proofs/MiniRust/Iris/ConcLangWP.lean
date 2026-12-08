import Proofs.MiniRust.Iris.LangWP

/-!
# Concurrency Intrinsic `WPi` Rules (`MiniRust.Iris.ConcLangWP`)

`IrisITree` `LangWP`-level reasoning rules over `langH T SpawnOblig TermPost` for all 5
concurrency intrinsics in `Thread.evalIntrinsicLang` (`Lock.Create`, `Lock.Acquire`,
`Lock.Release`, `Join`, and `Spawn`), together with `iwp_typedStoreUnwrapLang_uninit`,
`iwp_createFrameLang_spawn`, `iwp_teardownLocalsLang_two`, and
`iwp_evalTerminator_return_bottom_unit`.

For each concurrency operation we provide both:
- a low-level `*_raw` rule parameterized by a `WPi` premise for `triggerConcLang ...`, and
- a high-level rule directly backed by `wpi_lang_{lockCreate,lockAcquire,lockRelease,join,spawn,finishBottomFrame}`
  from `MiniRust.Iris.LangStepITree`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

section SimpleConcurrencyIntrinsics

private theorem ty_bne_unitTy_self : (unitTy != unitTy) = false := by
  change (!(Ty.beq unitTy unitTy)) = false
  unfold unitTy Ty.beq Ty.beqFields Ty.beqOpt
  simp [BEq.beq]
  rfl

private theorem liftM_indexAtM_two_0 {M : Type} [inst : Memory M] {α : Type} (x : α) (xs : List α) :
    (liftM (SpecList.indexAtM (x :: xs) 0) : LangStepM M α) = pure x := by
  simp only [SpecList.indexAtM, assertM, Option.unwrapM, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, Bind.bind, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.liftPanic]
  rfl

private theorem liftM_indexAtM_two_1 {M : Type} [inst : Memory M] {α : Type} (x y : α) :
    (liftM (SpecList.indexAtM [x, y] 1) : LangStepM M α) = pure y := by
  simp only [SpecList.indexAtM, assertM, Option.unwrapM, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, Bind.bind, ExceptT.mk,
    Pure.pure, ExceptT.pure, Specr.ITree.pure, Specr.ITree.liftPanic]
  rfl

theorem iwp_evalIntrinsic_lockCreate_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms Me : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (int_ty : IntType) (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) .lockCreate).run) @>
      langH T SpawnOblig TermPost; Ms, Me {{ lid, Φ (.Int lid, self) }} ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env (.Lock .Create) [] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env (.Lock .Create) [] (.Int int_ty)) =
      (triggerConcLang .lockCreate >>= fun lid => pure (.Int lid, self)) := rfl
  rw [heq, embedLangStep_bind]
  iapply (wpi_bind_strong Me)
  iapply wpi_wand $$ Hh
  iintro %lid HΦ
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalIntrinsic_lockCreate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) {Ms Me : CoPset} (n : Nat) (R : IProp GF)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (int_ty : IntType) (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    par_lock_count n ∗
      ▷ R ∗
      (par_lock_count (n + 1) -∗ is_par_lock N n R ={Ms, Me}=∗ Φ (.Int (n : Int), self)) ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env (.Lock .Create) [] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro ⟨Hcnt, HR, Hk⟩
  iapply (iwp_evalIntrinsic_lockCreate_raw SpawnOblig TermPost tid self env int_ty Φ)
  iapply (wpi_lang_lockCreate SpawnOblig TermPost Ms Me N tid n R (fun lid => Φ (.Int lid, self)))
    $$ Hcnt HR Hk

theorem iwp_evalIntrinsic_lockAcquire_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms Me : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (lock_id : Int) (arg_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) (.lockAcquire lock_id)).run) @>
      langH T SpawnOblig TermPost; Ms, Me
        {{ acq, Φ (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id }) }} ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.Lock .Acquire) [(.Int lock_id, arg_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env (.Lock .Acquire) [(.Int lock_id, arg_ty)] unitTy) =
      (triggerConcLang (.lockAcquire lock_id) >>= fun (acq : Bool) =>
        pure (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id })) := by
    have hlen : (SpecList.len [((.Int lock_id : Value (BasicProvenance Unit)), arg_ty)] != 1) = false := rfl
    have hret : (unitTy != unitTy) = false := ty_bne_unitTy_self
    unfold Thread.evalIntrinsicLang
    simp only [hlen, hret, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, pure_bind]
  rw [heq, embedLangStep_bind]
  iapply (wpi_bind_strong Me)
  iapply wpi_wand $$ Hh
  iintro %acq HΦ
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalIntrinsic_lockAcquire {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (lock_id : Int) (arg_ty : Ty) (R : IProp GF)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    ⌜0 ≤ lock_id⌝ ∗
      is_par_lock N lock_id.toNat R ∗
      (∀ acq : Bool,
        (match acq with
         | true => par_lock_owner lock_id.toNat tid ∗ ▷ R
         | false => emp) -∗
        Φ (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id })) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.Lock .Acquire) [(.Int lock_id, arg_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨%h0, #Hlock, Hk⟩
  iapply (iwp_evalIntrinsic_lockAcquire_raw SpawnOblig TermPost tid self env lock_id arg_ty Φ)
  iapply (wpi_lang_lockAcquire SpawnOblig TermPost N tid lock_id R
    (fun acq => Φ (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id })))
    $$ %h0 Hlock Hk

theorem iwp_evalIntrinsic_lockRelease_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms Me : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (lock_id : Int) (arg_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) (.lockRelease lock_id)).run) @>
      langH T SpawnOblig TermPost; Ms, Me {{ fun () => Φ (unitValue, self) }} ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.Lock .Release) [(.Int lock_id, arg_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env (.Lock .Release) [(.Int lock_id, arg_ty)] unitTy) =
      (triggerConcLang (.lockRelease lock_id) >>= fun () => pure (unitValue, self)) := by
    have hlen : (SpecList.len [((.Int lock_id : Value (BasicProvenance Unit)), arg_ty)] != 1) = false := rfl
    have hret : (unitTy != unitTy) = false := ty_bne_unitTy_self
    unfold Thread.evalIntrinsicLang
    simp only [hlen, hret, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, pure_bind]
  rw [heq, embedLangStep_bind]
  iapply (wpi_bind_strong Me)
  iapply wpi_wand $$ Hh
  iintro %u HΦ; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalIntrinsic_lockRelease {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (lock_id : Int) (arg_ty : Ty) (R : IProp GF)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    ⌜0 ≤ lock_id⌝ ∗
      is_par_lock N lock_id.toNat R ∗
      par_lock_owner lock_id.toNat tid ∗
      ▷ R ∗
      Φ (unitValue, self) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.Lock .Release) [(.Int lock_id, arg_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨%h0, #Hlock, Hown, HR, HΦ⟩
  iapply (iwp_evalIntrinsic_lockRelease_raw SpawnOblig TermPost tid self env lock_id arg_ty Φ)
  iapply (wpi_lang_lockRelease SpawnOblig TermPost N tid lock_id R (fun () => Φ (unitValue, self)))
    $$ %h0 Hlock Hown HR HΦ

theorem iwp_evalIntrinsic_join_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms Me : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (thread_id : Int) (arg_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) (.join thread_id)).run) @>
      langH T SpawnOblig TermPost; Ms, Me
        {{ done, Φ (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id }) }} ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Join [(.Int thread_id, arg_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env .Join [(.Int thread_id, arg_ty)] unitTy) =
      (triggerConcLang (.join thread_id) >>= fun (done : Bool) =>
        pure (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id })) := by
    have hlen : (SpecList.len [((.Int thread_id : Value (BasicProvenance Unit)), arg_ty)] != 1) = false := rfl
    have hret : (unitTy != unitTy) = false := ty_bne_unitTy_self
    unfold Thread.evalIntrinsicLang
    simp only [hlen, hret, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, pure_bind]
  rw [heq, embedLangStep_bind]
  iapply (wpi_bind_strong Me)
  iapply wpi_wand $$ Hh
  iintro %done HΦ
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalIntrinsic_join {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (thread_id : Int) (arg_ty : Ty) (Q : IProp GF)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    join_handle N γ thread_id Q ∗
      (∀ done : Bool,
        (match done with | true => ▷ Q | false => join_handle N γ thread_id Q) -∗
        Φ (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id })) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Join [(.Int thread_id, arg_ty)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hjh, Hk⟩
  iapply (iwp_evalIntrinsic_join_raw SpawnOblig TermPost tid self env thread_id arg_ty Φ)
  iapply (wpi_lang_join SpawnOblig TermPost N γ tid thread_id Q
    (fun done => Φ (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id })))
    $$ Hjh Hk

end SimpleConcurrencyIntrinsics

section SpawnHelpers

private theorem typedStoreUnwrapLang_eq_bind_enc_al {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (val : Value (BasicProvenance Unit)) (ty : Ty) (al : Align)
    (new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (henc : Ty.encode T ty val = .ret new_bs) :
    env.typedStoreUnwrapLang ptr val ty al .None =
      (liftM (ResultPanicM.isOk (env.checkValue val ty)) >>= fun ok =>
        (liftM (assertM ok "trying to store ill-formed value for type") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        triggerMem (.storeUnwrap ptr new_bs al .None)) := by
  unfold GlobalEnv.typedStoreUnwrapLang
  congr 1; funext ok; congr 1; funext _
  have h1 : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T)) ty val) :
      LangStepM (BasicMem T) (SpecList (AbstractByte (BasicProvenance Unit)))) = pure new_bs := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.encode T ty val)) = _; rw [henc]; rfl
  rw [h1, pure_bind]

theorem iwp_typedStoreUnwrapLang_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (env.typedStoreUnwrapLang ptr v ty al .None).run) @>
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
  rw [typedStoreUnwrapLang_eq_bind_enc_al env ptr v ty al new_bs henc, hisok_lift, pure_bind, hassert, pure_bind,
    embedLangStep_triggerMem]
  iapply (wpi_mem_storeUnwrap_na (T := T) (H := langH T SpawnOblig TermPost) ⊤ ptr new_bs al)
  unfold basicMem_store_spec
  isplitr; · ipureintro; exact hal
  by_cases hnil : new_bs = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [← hnew_len, hnil]; rfl))
    ileft; isplitr; · ipureintro; exact hnil
    subst hnil hold_nil
    imodintro
    iapply place_pts_of_encode T env { ptr := ptr.widen none, aligned := true } (.own 1) v [] ty hwf henc $$ [Hslice] Hv
    · unfold place_pts_raw
      iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr; · iexact Hinfo
      iexact Hslice
  · iright; isplitr; · ipureintro; exact hnil
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen.trans hnew_len.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    imodintro
    iapply place_pts_of_encode T env { ptr := ptr.widen none, aligned := true } (.own 1) v new_bs ty hwf henc $$ [Hslice'] Hv
    · unfold place_pts_raw
      iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hnew_len⟩
      isplitr; · iexact Hinfo
      iexact Hslice'

private theorem ptr_abiCompat_layout {T : Type} [Target T] (p : PtrType) :
    ∀ (ty : Ty), checkAbiCompatibility (Ty.Ptr p) ty = .ret true →
      ty.layout T = (Ty.Ptr p).layout T ∧ ty.layout? T = (Ty.Ptr p).layout? T
  | .PatternedPrim ty' _, h => by
    unfold checkAbiCompatibility at h
    have ih := ptr_abiCompat_layout (T := T) p ty' h
    exact ⟨ih.1, ih.2⟩
  | .Ptr q, h => by
    unfold checkAbiCompatibility at h
    cases hpm : p.metaKind <;> cases hqm : q.metaKind <;>
      simp [hpm, hqm, Pure.pure, Specr.ITree.pure, Ty.layout, Ty.layout?] at h ⊢
    all_goals first | (cases h) | (constructor <;> rfl)
  | .Int _, h | .Bool, h | .Tuple _ _ _, h | .Array _ _, h
  | .Union _ _ _ _, h | .Enum _ _ _ _ _, h | .Slice _, h | .TraitObject _, h => by
    unfold checkAbiCompatibility at h; simp [Pure.pure, Specr.ITree.pure] at h

end SpawnHelpers

section SpecMapLocalHelpers

private theorem ord_then_eq_self (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private theorem name_compare_eq {a b : Name} : compare a b = .eq ↔ a = b := by
  cases a with | mk ar => cases b with | mk br =>
  change (compare ar br).then .eq = .eq ↔ _
  rw [ord_then_eq_self]
  exact ⟨fun h => congrArg Name.mk (Std.LawfulEqOrd.eq_of_compare h),
         fun h => by cases h; exact Std.ReflOrd.compare_self⟩

private theorem localName_compare_eq {a b : LocalName} : compare a b = .eq ↔ a = b := by
  cases a with | mk ar => cases b with | mk br =>
  change (compare ar br).then .eq = .eq ↔ _
  rw [ord_then_eq_self]
  exact ⟨fun h => (name_compare_eq.mp h) ▸ rfl,
         fun h => by cases h; exact name_compare_eq.mpr rfl⟩

private theorem specMap_insertOnly_nil {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v) = ⟨[(k, v)]⟩ := rfl

private theorem specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_singleton {K V : Type} [Ord K] (k ek : K) (ev : V) :
    (SpecMap.mk [(ek, ev)]).remove k =
      match compare k ek with
      | .lt => (none, ⟨[(ek, ev)]⟩)
      | .eq => (some ev, ⟨[]⟩)
      | .gt => (none, ⟨[(ek, ev)]⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_insertOnly_ne {V : Type} (k1 k2 : LocalName) (v1 : V) (hne : k1 ≠ k2) :
    (SpecMap.empty.insertOnly k1 v1).remove k2 = (none, SpecMap.empty.insertOnly k1 v1) := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  rw [he, specMap_remove_singleton]
  cases h : compare k2 k1 with
  | lt => rfl
  | gt => rfl
  | eq => exact absurd (localName_compare_eq.mp h).symm hne

private theorem specMap_get_insertOnly_two_right {V : Type} (k1 k2 : LocalName) (v1 v2 : V) (hne : k1 ≠ k2) :
    ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2).get k2 = some v2 := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  rw [he]
  unfold SpecMap.get
  rw [specMap_insertOnly_cons]
  have heq2 : (compare k2 k2 == .eq) = true := by simp [localName_compare_eq.mpr rfl]
  have hne12 : (compare k1 k2 == .eq) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hne (localName_compare_eq.mp h)
  cases h : compare k2 k1 with
  | lt => simp [List.find?, heq2]
  | gt => simp [specMap_insertOnly_nil, List.find?, hne12, heq2]
  | eq => exact absurd (localName_compare_eq.mp h).symm hne

private theorem specMap_get_insertOnly_two_left {V : Type} (k1 k2 : LocalName) (v1 v2 : V) (hne : k1 ≠ k2) :
    ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2).get k1 = some v1 := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  rw [he]
  unfold SpecMap.get
  rw [specMap_insertOnly_cons]
  have heq1 : (compare k1 k1 == .eq) = true := by simp [localName_compare_eq.mpr rfl]
  have hne21 : (compare k2 k1 == .eq) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hne (localName_compare_eq.mp h).symm
  cases h : compare k2 k1 with
  | lt => simp [List.find?, hne21, heq1]
  | gt => simp [List.find?, heq1]
  | eq => exact absurd (localName_compare_eq.mp h).symm hne

private theorem specMap_keys_insertOnly_two_lt {V : Type} (k1 k2 : LocalName) (v1 v2 : V)
    (hlt : compare k2 k1 = .lt) :
    ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2).keys = [k2, k1] := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  rw [he]
  unfold SpecMap.keys
  rw [specMap_insertOnly_cons, hlt]
  rfl

private theorem specMap_keys_insertOnly_two_gt {V : Type} (k1 k2 : LocalName) (v1 v2 : V)
    (hgt : compare k2 k1 = .gt) :
    ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2).keys = [k1, k2] := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  rw [he]
  unfold SpecMap.keys
  rw [specMap_insertOnly_cons, hgt, specMap_insertOnly_nil]
  rfl

private theorem specMap_remove_two_first_lt {V : Type} (k1 k2 : LocalName) (v1 v2 : V)
    (hlt : compare k2 k1 = .lt) :
    ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2).remove k2 =
      (some v2, SpecMap.empty.insertOnly k1 v1) := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  have hens : ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2) = ⟨[(k2, v2), (k1, v1)]⟩ :=
    congrArg SpecMap.mk (by rw [hlt])
  rw [hens, he]
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  simp [localName_compare_eq.mpr rfl]

private theorem specMap_remove_two_first_gt {V : Type} (k1 k2 : LocalName) (v1 v2 : V)
    (hgt : compare k2 k1 = .gt) :
    ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2).remove k1 =
      (some v1, SpecMap.empty.insertOnly k2 v2) := by
  have he : (SpecMap.empty.insertOnly k1 v1) = ⟨[(k1, v1)]⟩ := rfl
  have hens : ((SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2) = ⟨[(k1, v1), (k2, v2)]⟩ :=
    congrArg SpecMap.mk (by rw [hgt]; rfl)
  have he2 : (SpecMap.empty.insertOnly k2 v2) = ⟨[(k2, v2)]⟩ := rfl
  rw [hens, he2]
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  simp [localName_compare_eq.mpr rfl]

private theorem specMap_remove_singleton_eq {V : Type} (k : LocalName) (v : V) :
    (SpecMap.empty.insertOnly k v).remove k = (some v, SpecMap.empty) := by
  have he : (SpecMap.empty.insertOnly k v) = ⟨[(k, v)]⟩ := rfl
  rw [he, specMap_remove_singleton, localName_compare_eq.mpr rfl]
  rfl

end SpecMapLocalHelpers

section SpawnWP

private theorem abiCompat_unitTy_self : checkAbiCompatibility unitTy unitTy = .ret true := by
  unfold checkAbiCompatibility checkFieldsAbi unitTy
  rfl

private theorem liftM_panic_ret {M : Type} [inst : Memory M] {α : Type} (x : α) (t : Specr.ITree PanicSig α)
    (ht : t = .ret x) : (liftM t : LangStepM M α) = pure x := by
  change Specr.ITree.liftPanic (Functor.map Except.ok t) = _
  rw [ht]; rfl

private theorem list_forIn_singleton {m : Type → Type} [Monad m]
    {α β : Type} (x : α) (b : β) (g : α → β → m (ForInStep β)) :
    forIn [x] b g = g x b >>= fun
      | .done r => Pure.pure r
      | .yield r => Pure.pure r := by
  simp only [forIn, ForIn'.forIn', List.forIn']
  unfold List.forIn'.loop
  rfl

private theorem createFrameLang_spawn_eq {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (func : Function) (argLoc : LocalName) (arg_ty : Ty)
    (data_ptr : Value (BasicProvenance Unit)) (data_ptr_ty : PtrType)
    (ptr_sz : Size) (ptr_al : Align)
    (hconv : func.calling_convention = .C) (hargs : func.args = [argLoc])
    (hret : func.locals.get func.ret = some unitTy) (harg : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = .ret true)
    (hptr_lay : (Ty.Ptr data_ptr_ty).layout T = .ret (.Sized ptr_sz ptr_al)) :
    let frame0 : StackFrame (BasicMem T) := {
      func := func, locals := SpecMap.empty, stack_pop_action := .BottomOfStack,
      next_block := func.start, next_stmt := 0, extra := ()
    }
    env.createFrameLang func .BottomOfStack .C unitTy [(data_ptr, .Ptr data_ptr_ty)] = do
      let frame1 ← frame0.storageLiveLang func.ret
      let frame2 ← frame1.storageLiveLang argLoc
      let local_ptr ← liftM (frame2.locals.indexAtM argLoc)
      env.typedStoreUnwrapLang local_ptr data_ptr (.Ptr data_ptr_ty) ptr_al .None
      return frame2 := by
  unfold GlobalEnv.createFrameLang
  dsimp only [instMemoryBasicMemOfTarget]
  rw [hargs]
  congr 1; funext frame1
  rw [list_forIn_singleton]
  simp only [bind_assoc, pure_bind, bind_pure]
  congr 1; funext frame2
  have hconv_bne : (CallingConvention.C != func.calling_convention) = false := by
    rw [hconv]; decide
  have hret_idx : (liftM (func.locals.indexAtM func.ret) : LangStepM (BasicMem T) Ty) = Pure.pure unitTy :=
    liftM_panic_ret unitTy _ (by unfold SpecMap.indexAtM; rw [hret]; rfl)
  have hret_ab : (liftM (checkAbiCompatibility unitTy unitTy) : LangStepM (BasicMem T) Bool) = Pure.pure true :=
    liftM_panic_ret true _ abiCompat_unitTy_self
  have hlen_args : (SpecList.len [argLoc] != SpecList.len [(data_ptr, Ty.Ptr data_ptr_ty)]) = false := rfl
  have harg_idx : (liftM (func.locals.indexAtM argLoc) : LangStepM (BasicMem T) Ty) = Pure.pure arg_ty :=
    liftM_panic_ret arg_ty _ (by unfold SpecMap.indexAtM; rw [harg]; rfl)
  have harg_ab : (liftM (checkAbiCompatibility (Ty.Ptr data_ptr_ty) arg_ty) : LangStepM (BasicMem T) Bool) =
      Pure.pure true :=
    liftM_panic_ret true _ hcompat
  have hlay_m : (liftM ((Ty.Ptr data_ptr_ty).layout (Memory.T (BasicMem T))) :
      LangStepM (BasicMem T) LayoutStrategy) = Pure.pure (LayoutStrategy.Sized ptr_sz ptr_al) :=
    liftM_panic_ret (LayoutStrategy.Sized ptr_sz ptr_al) _ hptr_lay
  have hal_m : (liftM (LayoutStrategy.expectAlign (.Sized ptr_sz ptr_al)
      "WF ensures function arguments are sized") : LangStepM (BasicMem T) Align) = Pure.pure ptr_al := rfl
  simp only [hconv_bne, Bool.false_eq_true, ↓reduceIte, hret_idx, pure_bind, hret_ab, Bool.not_true,
    hlen_args, List.zip_cons_cons, List.zip_nil_right]
  rw [list_forIn_singleton]
  simp only [bind_assoc, harg_idx, pure_bind, harg_ab, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hlay_m, hal_m]

theorem iwp_createFrameLang_spawn {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (func : Function) (argLoc : LocalName) (arg_ty : Ty)
    (data_ptr : Value (BasicProvenance Unit)) (data_ptr_ty : PtrType)
    (ptr_sz : Size) (ptr_al : Align)
    (hconv : func.calling_convention = .C) (hargs : func.args = [argLoc])
    (hne : func.ret ≠ argLoc)
    (hret : func.locals.get func.ret = some unitTy) (harg : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = .ret true)
    (hptr_lay : (Ty.Ptr data_ptr_ty).layout? T = some (.Sized ptr_sz ptr_al))
    (hwf : (Ty.Ptr data_ptr_ty).Wf T env.prog)
    (hsz0 : Target.validSize T Size.ZERO = true)
    (hsz_ptr : Target.validSize T ptr_sz = true) :
    val_valid T env data_ptr (.Ptr data_ptr_ty) ⊢
      WPi (embedLangStep tid
        (env.createFrameLang func .BottomOfStack .C unitTy [(data_ptr, .Ptr data_ptr_ty)]).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ init_frame, ∃ retId retPtr argId argPtr,
          ⌜retPtr.provenance = some (retId, ()) ∧ argPtr.provenance = some (argId, ()) ∧
            0 < retPtr.addr ∧ Align.ONE.isAligned retPtr.addr = true ∧
            0 < argPtr.addr ∧ ptr_al.isAligned argPtr.addr = true ∧
            init_frame = {
              func := func
              locals := (SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr
              stack_pop_action := .BottomOfStack
              next_block := func.start
              next_stmt := 0
              extra := ()
            }⌝ ∗
          alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
          place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
          alloc_info (T := T) argId .Stack argPtr.addr ptr_sz ptr_al ∗
          alloc_alive (T := T) argId .Stack ptr_sz (.own 1) ∗
          place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty) }} := by
  have hptr_lay_ret : (Ty.Ptr data_ptr_ty).layout T = .ret (.Sized ptr_sz ptr_al) :=
    Ty.layout_eq_ret_of_layout? T (.Ptr data_ptr_ty) (.Sized ptr_sz ptr_al) hptr_lay
  have harg_lay := ptr_abiCompat_layout (T := T) data_ptr_ty arg_ty hcompat
  have harg_lay_ret : arg_ty.layout T = .ret (.Sized ptr_sz ptr_al) := harg_lay.1.trans hptr_lay_ret
  have hunit_lay_ret : unitTy.layout T = .ret (.Sized Size.ZERO Align.ONE) := rfl
  have hunit_lay_opt : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  let frame0 : StackFrame (BasicMem T) := {
    func := func, locals := SpecMap.empty, stack_pop_action := .BottomOfStack,
    next_block := func.start, next_stmt := 0, extra := ()
  }
  rw [createFrameLang_spawn_eq env func argLoc arg_ty data_ptr data_ptr_ty ptr_sz ptr_al
    hconv hargs hret harg hcompat hptr_lay_ret]
  iintro #Hv
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := iwp_stackFrame_storageLiveLang SpawnOblig NoErrPost tid (Ms := ⊤) frame0 func.ret
    unitTy Size.ZERO Align.ONE SpecMap.empty
    (by unfold SpecMap.indexAtM; rw [hret]; rfl) hunit_lay_ret rfl hsz0 $$ []
  · itrivial
  iapply wpi_wand $$ H1
  iintro %frame1 ⟨%retId, %retAddr, ⟨%hr_pos, %hr_al, %hr_inb, %hf1⟩, #HretInfo, HretAlive, HretSlice⟩
  subst hf1
  let retPtr : ThinPointer (BasicProvenance Unit) := { addr := retAddr, provenance := some (retId, ()) }
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H2 := iwp_stackFrame_storageLiveLang SpawnOblig NoErrPost tid (Ms := ⊤)
    { frame0 with locals := SpecMap.empty.insertOnly func.ret retPtr } argLoc
    arg_ty ptr_sz ptr_al (SpecMap.empty.insertOnly func.ret retPtr)
    (by unfold SpecMap.indexAtM; rw [harg]; rfl) harg_lay_ret
    (specMap_remove_insertOnly_ne func.ret argLoc retPtr hne) hsz_ptr $$ []
  · itrivial
  iapply wpi_wand $$ H2
  iintro %frame2 ⟨%argId, %argAddr, ⟨%ha_pos, %ha_al, %ha_inb, %hf2⟩, #HargInfo, HargAlive, HargSlice⟩
  subst hf2
  let argPtr : ThinPointer (BasicProvenance Unit) := { addr := argAddr, provenance := some (argId, ()) }
  have hloc_idx : (liftM (((SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr).indexAtM argLoc) :
      LangStepM (BasicMem T) (ThinPointer (BasicProvenance Unit))) = pure argPtr :=
    liftM_panic_ret argPtr _ (by unfold SpecMap.indexAtM; rw [specMap_get_insertOnly_two_right func.ret argLoc retPtr argPtr hne]; rfl)
  rw [hloc_idx, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  have HargUninit : (alloc_info (T := T) argId .Stack argAddr ptr_sz ptr_al ∗
      alloc_slice_pts (T := T) (GF := GF) argId ⟨0⟩ (.own 1) (List.replicate ptr_sz.bytesNat .Uninit)) ⊢
      place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr data_ptr_ty) := by
    unfold place_pts_uninit place_pts_raw
    iintro ⟨#Hi, Hs⟩
    iexists (List.replicate ptr_sz.bytesNat .Uninit), argId, .Stack, argAddr, ptr_sz, ptr_al, ⟨0⟩, ptr_sz, ptr_al
    isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, argPtr], hptr_lay, hptr_lay_ret, ha_al, List.length_replicate⟩
    isplitr; · iexact Hi
    iexact Hs
  ihave HargU := HargUninit $$ [HargSlice]
  · isplitr; · iexact HargInfo
    iexact HargSlice
  ihave Hst := iwp_typedStoreUnwrapLang_uninit hwide SpawnOblig NoErrPost tid env argPtr ptr_al data_ptr (.Ptr data_ptr_ty)
    ha_al hwf $$ [HargU]
  · isplitr; · iexact Hv
    iexact HargU
  iapply wpi_wand $$ Hst
  iintro %u HargPts; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexists retId, retPtr, argId, argPtr
  isplitr; · ipureintro; exact ⟨rfl, rfl, hr_pos, hr_al, ha_pos, ha_al, rfl⟩
  isplitr; · iexact HretInfo
  isplitl [HretAlive]; · iexact HretAlive
  isplitl [HretSlice]
  · unfold place_pts_uninit place_pts_raw
    iexists (List.replicate Size.ZERO.bytesNat .Uninit), retId, .Stack, retAddr, Size.ZERO, Align.ONE, ⟨0⟩, Size.ZERO, Align.ONE
    isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, retPtr], hunit_lay_opt, hunit_lay_ret, hr_al, List.length_replicate⟩
    isplitr; · iexact HretInfo
    iexact HretSlice
  isplitr; · iexact HargInfo
  isplitl [HargAlive]; · iexact HargAlive
  iexact HargPts

theorem iwp_evalIntrinsic_spawn_raw {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (fn_ptr : Value (BasicProvenance Unit)) (fn_ty : Ty)
    (func : Function) (argLoc : LocalName) (arg_ty : Ty)
    (data_ptr : Value (BasicProvenance Unit)) (data_ptr_ty : PtrType)
    (int_ty : IntType) (ptr_sz : Size) (ptr_al : Align)
    (hfn : env.fnFromPtr fn_ptr = .ret (.ok func))
    (hconv : func.calling_convention = .C) (hargs : func.args = [argLoc])
    (hne : func.ret ≠ argLoc)
    (hret : func.locals.get func.ret = some unitTy) (harg : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = .ret true)
    (hptr_lay : (Ty.Ptr data_ptr_ty).layout? T = some (.Sized ptr_sz ptr_al))
    (hwf : (Ty.Ptr data_ptr_ty).Wf T env.prog)
    (hsz0 : Target.validSize T Size.ZERO = true)
    (hsz_ptr : Target.validSize T ptr_sz = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    val_valid T env data_ptr (.Ptr data_ptr_ty) ∗
    (∀ (init_frame : StackFrame (BasicMem T)),
      (∃ retId retPtr argId argPtr,
        ⌜retPtr.provenance = some (retId, ()) ∧ argPtr.provenance = some (argId, ()) ∧
          0 < retPtr.addr ∧ Align.ONE.isAligned retPtr.addr = true ∧
          0 < argPtr.addr ∧ ptr_al.isAligned argPtr.addr = true ∧
          init_frame = {
            func := func
            locals := (SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr
            stack_pop_action := .BottomOfStack
            next_block := func.start
            next_stmt := 0
            extra := ()
          }⌝ ∗
        alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
        place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        alloc_info (T := T) argId .Stack argPtr.addr ptr_sz ptr_al ∗
        alloc_alive (T := T) argId .Stack ptr_sz (.own 1) ∗
        place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty)) -∗
      WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) (.spawn init_frame)).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ ctid, Φ (.Int ctid, self) }}) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Spawn [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hv, Hk⟩
  have hfn_m : (liftM (env.fnFromPtr fn_ptr) : LangStepM (BasicMem T) Function) = Pure.pure func := by
    change Specr.ITree.liftPanic (env.fnFromPtr fn_ptr) = _
    rw [hfn]; rfl
  have heq : (self.evalIntrinsicLang env .Spawn [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)] (.Int int_ty)) =
      (do
        let init_frame ← env.createFrameLang func .BottomOfStack .C unitTy [(data_ptr, .Ptr data_ptr_ty)]
        let thread_id ← triggerConcLang (.spawn init_frame)
        Pure.pure (.Int thread_id, self)) := by
    have hlen : (SpecList.len [(fn_ptr, fn_ty), (data_ptr, Ty.Ptr data_ptr_ty)] != 2) = false := rfl
    unfold Thread.evalIntrinsicLang
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, liftM_indexAtM_two_1,
      hfn_m, pure_bind]
  rw [heq]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hcf := iwp_createFrameLang_spawn hwide SpawnOblig NoErrPost tid
    env func argLoc arg_ty data_ptr data_ptr_ty ptr_sz ptr_al
    hconv hargs hne hret harg hcompat hptr_lay hwf hsz0 hsz_ptr $$ Hv
  iapply wpi_wand $$ Hcf
  iintro %init_frame Hpre
  rw [embedLangStep_bind]
  iapply (wpi_bind (A := ThreadId))
  ihave Hsp := Hk $$ %init_frame Hpre
  iapply wpi_wand $$ Hsp
  iintro %ctid HΦ
  rw [embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

theorem iwp_evalIntrinsic_spawn {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (n : Nat) (Q : ThreadId → IProp GF)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (fn_ptr : Value (BasicProvenance Unit)) (fn_ty : Ty)
    (func : Function) (argLoc : LocalName) (arg_ty : Ty)
    (data_ptr : Value (BasicProvenance Unit)) (data_ptr_ty : PtrType)
    (int_ty : IntType) (ptr_sz : Size) (ptr_al : Align)
    (hfn : env.fnFromPtr fn_ptr = .ret (.ok func))
    (hconv : func.calling_convention = .C) (hargs : func.args = [argLoc])
    (hne : func.ret ≠ argLoc)
    (hret : func.locals.get func.ret = some unitTy) (harg : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = .ret true)
    (hptr_lay : (Ty.Ptr data_ptr_ty).layout? T = some (.Sized ptr_sz ptr_al))
    (hwf : (Ty.Ptr data_ptr_ty).Wf T env.prog)
    (hsz0 : Target.validSize T Size.ZERO = true)
    (hsz_ptr : Target.validSize T ptr_sz = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    val_valid T env data_ptr (.Ptr data_ptr_ty) ∗
    thread_count n ∗
    (∀ (init_frame : StackFrame (BasicMem T)),
      (∃ retId retPtr argId argPtr,
        ⌜retPtr.provenance = some (retId, ()) ∧ argPtr.provenance = some (argId, ()) ∧
          0 < retPtr.addr ∧ Align.ONE.isAligned retPtr.addr = true ∧
          0 < argPtr.addr ∧ ptr_al.isAligned argPtr.addr = true ∧
          init_frame = {
            func := func
            locals := (SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr
            stack_pop_action := .BottomOfStack
            next_block := func.start
            next_stmt := 0
            extra := ()
          }⌝ ∗
        alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
        place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        alloc_info (T := T) argId .Stack argPtr.addr ptr_sz ptr_al ∗
        alloc_alive (T := T) argId .Stack ptr_sz (.own 1) ∗
        place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty)) -∗
      ∀ γ, ⌜0 < n⌝ -∗ finish_oblig N γ (n : Int) (Q (n : Int)) -∗
        SpawnOblig (n : Int) { stack := [init_frame], state := .Enabled, unwind_payloads := [] }) ∗
    (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) ={⊤}=∗
      Φ (.Int (n : Int), self)) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .Spawn [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)] (.Int int_ty)).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hv, Hcnt, Hspawn, Hk⟩
  iapply (iwp_evalIntrinsic_spawn_raw hwide SpawnOblig TermPost tid
    self env fn_ptr fn_ty func argLoc arg_ty data_ptr data_ptr_ty int_ty ptr_sz ptr_al
    hfn hconv hargs hne hret harg hcompat hptr_lay hwf hsz0 hsz_ptr Φ)
  isplitl [Hv]; · iexact Hv
  iintro %init_frame Hpre
  ihave Hchild := Hspawn $$ %init_frame Hpre
  iapply (wpi_lang_spawn SpawnOblig TermPost ⊤ ⊤ N tid n init_frame Q (fun ctid => Φ (.Int ctid, self)))
    $$ Hcnt Hchild Hk

end SpawnWP

section ReturnBottomUnitWP

private theorem list_forIn_two {m : Type → Type} [Monad m]
    {α β : Type} (x y : α) (b : β) (g : α → β → m (ForInStep β)) :
    forIn [x, y] b g = (g x b >>= fun
      | .done r => Pure.pure r
      | .yield r1 => g y r1 >>= fun
        | .done r2 => Pure.pure r2
        | .yield r2 => Pure.pure r2) := by
  simp only [forIn, ForIn'.forIn', List.forIn']
  unfold List.forIn'.loop
  rfl

private theorem teardownLocalsLang_two_eq_lt {T : Type} [Target T]
    (fr : StackFrame (BasicMem T))
    (k1 k2 : LocalName) (v1 v2 : ThinPointer (BasicProvenance Unit))
    (hloc : fr.locals = (SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2)
    (hlt : compare k2 k1 = .lt) :
    fr.teardownLocalsLang = (do
      let fr1 ← fr.storageDeadLang k2
      let fr2 ← fr1.storageDeadLang k1
      triggerMem (MemReq.endCall fr2.extra)) := by
  unfold StackFrame.teardownLocalsLang
  rw [hloc, specMap_keys_insertOnly_two_lt k1 k2 v1 v2 hlt]
  dsimp only
  rw [list_forIn_two]
  simp only [bind_assoc, pure_bind]

private theorem teardownLocalsLang_two_eq_gt {T : Type} [Target T]
    (fr : StackFrame (BasicMem T))
    (k1 k2 : LocalName) (v1 v2 : ThinPointer (BasicProvenance Unit))
    (hloc : fr.locals = (SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2)
    (hgt : compare k2 k1 = .gt) :
    fr.teardownLocalsLang = (do
      let fr1 ← fr.storageDeadLang k1
      let fr2 ← fr1.storageDeadLang k2
      triggerMem (MemReq.endCall fr2.extra)) := by
  unfold StackFrame.teardownLocalsLang
  rw [hloc, specMap_keys_insertOnly_two_gt k1 k2 v1 v2 hgt]
  dsimp only
  rw [list_forIn_two]
  simp only [bind_assoc, pure_bind]

private theorem place_pts_uninit_unpack {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (aid : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hprov : ptr.provenance = some (aid, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    alloc_info (T := T) aid .Stack ptr.addr sz al ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      ∃ bs, ⌜bs.length = sz.bytesNat⌝ ∗ alloc_slice_pts (T := T) aid ⟨0⟩ (.own 1) bs := by
  iintro ⟨#Hinfo, Huninit⟩
  ieval (unfold place_pts_uninit place_pts_raw) at Huninit
  icases Huninit with
    ⟨%bs, %id', %kind', %base_addr', %alloc_sz', %alloc_al', %off', %size', %align',
      ⟨%_, %hp', %hoff', %hl', %_, %_, %hlen'⟩, #Hinfo', Hslice⟩
  have hid : id' = aid := by
    have : (some (id', ()) : Option (AllocId × Unit)) = some (aid, ()) := by
      simpa [ThinPointer.widen] using hp'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  cases hid
  ihave %⟨hk, hb, hsz_eq, hal_eq⟩ := alloc_info_agree aid .Stack kind' ptr.addr base_addr'
    sz alloc_sz' al alloc_al' $$ Hinfo Hinfo'
  have hsz' : size' = sz := by
    have : some (LayoutStrategy.Sized size' align') = some (LayoutStrategy.Sized sz al) := hl'.symm.trans hlay
    exact (LayoutStrategy.Sized.inj (Option.some.inj this)).1
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1
    simpa [Size.bytes, ThinPointer.widen, hb] using hoff'
  subst hoff0 hsz'
  iexists bs
  isplitr; · ipureintro; exact hlen'
  iexact Hslice

private theorem iwp_storageDead_local {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (fr : StackFrame (BasicMem T)) (k : LocalName)
    (ptr : ThinPointer (BasicProvenance Unit)) (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (aid : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hidx : fr.func.locals.indexAtM k = .ret ty)
    (hrem : fr.locals.remove k = (some ptr, locals'))
    (hprov : ptr.provenance = some (aid, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    alloc_info (T := T) aid .Stack ptr.addr sz al ∗
      alloc_alive (T := T) aid .Stack sz (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (fr.storageDeadLang k).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fr', ⌜fr' = { fr with locals := locals' }⌝ }} := by
  iintro ⟨#Hinfo, Halive, Huninit⟩
  ihave ⟨%bs, %hbs_len, Hslice⟩ := place_pts_uninit_unpack env ptr aid sz al ty hprov hlay $$ [Huninit]
  · isplitr; · iexact Hinfo
    iexact Huninit
  have hlay_ret : ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay
  iapply (iwp_stackFrame_storageDeadLang SpawnOblig TermPost tid (Ms := Ms)
    fr k ty sz al ptr locals' aid bs hidx hlay_ret hrem hprov hbs_len) $$ [Halive Hslice]
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

private theorem iwp_teardown_two_ordered {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T))
    (k1 k2 : LocalName) (v1 v2 : ThinPointer (BasicProvenance Unit))
    (id1 id2 : AllocId) (sz1 sz2 : Size) (al1 al2 : Align) (ty1 ty2 : Ty)
    (hidx1 : fr.func.locals.indexAtM k1 = .ret ty1)
    (hidx2 : fr.func.locals.indexAtM k2 = .ret ty2)
    (hrem1 : fr.locals.remove k1 = (some v1, SpecMap.empty.insertOnly k2 v2))
    (hprov1 : v1.provenance = some (id1, ()))
    (hprov2 : v2.provenance = some (id2, ()))
    (hlay1 : ty1.layout? T = some (.Sized sz1 al1))
    (hlay2 : ty2.layout? T = some (.Sized sz2 al2)) :
    alloc_info (T := T) id1 .Stack v1.addr sz1 al1 ∗
      alloc_alive (T := T) id1 .Stack sz1 (.own 1) ∗
      place_pts_uninit T env { ptr := v1.widen none, aligned := true } (.own 1) ty1 ∗
      alloc_info (T := T) id2 .Stack v2.addr sz2 al2 ∗
      alloc_alive (T := T) id2 .Stack sz2 (.own 1) ∗
      place_pts_uninit T env { ptr := v2.widen none, aligned := true } (.own 1) ty2 ⊢
      WPi (embedLangStep tid
        (do let fr1 ← fr.storageDeadLang k1; let fr2 ← fr1.storageDeadLang k2; triggerMem (MemReq.endCall fr2.extra)).run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
  iintro ⟨Hinfo1, Halive1, Hu1, Hinfo2, Halive2, Hu2⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := iwp_storageDead_local SpawnOblig NoErrPost tid (Ms := Ms)
    env fr k1 v1 (SpecMap.empty.insertOnly k2 v2) id1 sz1 al1 ty1 hidx1 hrem1 hprov1 hlay1 $$ [Hinfo1 Halive1 Hu1]
  · isplitl [Hinfo1]; · iexact Hinfo1
    isplitl [Halive1]; · iexact Halive1
    iexact Hu1
  iapply wpi_wand $$ H1
  iintro %fr1 %hfr1; subst hfr1
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H2 := iwp_storageDead_local SpawnOblig NoErrPost tid (Ms := Ms)
    env { fr with locals := SpecMap.empty.insertOnly k2 v2 } k2 v2 SpecMap.empty id2 sz2 al2 ty2
    hidx2 (specMap_remove_singleton_eq k2 v2) hprov2 hlay2 $$ [Hinfo2 Halive2 Hu2]
  · isplitl [Hinfo2]; · iexact Hinfo2
    isplitl [Halive2]; · iexact Halive2
    iexact Hu2
  iapply wpi_wand $$ H2
  iintro %fr2 %hfr2; subst hfr2
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_endCall (T := T) (H := langH T SpawnOblig TermPost) Ms Ms ())
  imodintro; itrivial

theorem iwp_teardownLocalsLang_two {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T))
    (k1 k2 : LocalName) (v1 v2 : ThinPointer (BasicProvenance Unit))
    (id1 id2 : AllocId) (sz1 sz2 : Size) (al1 al2 : Align) (ty1 ty2 : Ty)
    (hne : k1 ≠ k2)
    (hloc : fr.locals = (SpecMap.empty.insertOnly k1 v1).insertOnly k2 v2)
    (hidx1 : fr.func.locals.indexAtM k1 = .ret ty1)
    (hidx2 : fr.func.locals.indexAtM k2 = .ret ty2)
    (hprov1 : v1.provenance = some (id1, ()))
    (hprov2 : v2.provenance = some (id2, ()))
    (hlay1 : ty1.layout? T = some (.Sized sz1 al1))
    (hlay2 : ty2.layout? T = some (.Sized sz2 al2)) :
    alloc_info (T := T) id1 .Stack v1.addr sz1 al1 ∗
      alloc_alive (T := T) id1 .Stack sz1 (.own 1) ∗
      place_pts_uninit T env { ptr := v1.widen none, aligned := true } (.own 1) ty1 ∗
      alloc_info (T := T) id2 .Stack v2.addr sz2 al2 ∗
      alloc_alive (T := T) id2 .Stack sz2 (.own 1) ∗
      place_pts_uninit T env { ptr := v2.widen none, aligned := true } (.own 1) ty2 ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} := by
  iintro ⟨Hinfo1, Halive1, Hu1, Hinfo2, Halive2, Hu2⟩
  cases hcmp : compare k2 k1 with
  | eq => exact absurd (localName_compare_eq.mp hcmp).symm hne
  | lt =>
    rw [teardownLocalsLang_two_eq_lt fr k1 k2 v1 v2 hloc hcmp]
    have hrem1 : fr.locals.remove k2 = (some v2, SpecMap.empty.insertOnly k1 v1) := by
      rw [hloc]; exact specMap_remove_two_first_lt k1 k2 v1 v2 hcmp
    iapply (iwp_teardown_two_ordered SpawnOblig TermPost tid (Ms := Ms) env fr k2 k1 v2 v1 id2 id1 sz2 sz1 al2 al1 ty2 ty1
      hidx2 hidx1 hrem1 hprov2 hprov1 hlay2 hlay1) $$ [Hinfo2 Halive2 Hu2 Hinfo1 Halive1 Hu1]
    isplitl [Hinfo2]; · iexact Hinfo2
    isplitl [Halive2]; · iexact Halive2
    isplitl [Hu2]; · iexact Hu2
    isplitl [Hinfo1]; · iexact Hinfo1
    isplitl [Halive1]; · iexact Halive1
    iexact Hu1
  | gt =>
    rw [teardownLocalsLang_two_eq_gt fr k1 k2 v1 v2 hloc hcmp]
    have hrem1 : fr.locals.remove k1 = (some v1, SpecMap.empty.insertOnly k2 v2) := by
      rw [hloc]; exact specMap_remove_two_first_gt k1 k2 v1 v2 hcmp
    iapply (iwp_teardown_two_ordered SpawnOblig TermPost tid (Ms := Ms) env fr k1 k2 v1 v2 id1 id2 sz1 sz2 al1 al2 ty1 ty2
      hidx1 hidx2 hrem1 hprov1 hprov2 hlay1 hlay2) $$ [Hinfo1 Halive1 Hu1 Hinfo2 Halive2 Hu2]
    isplitl [Hinfo1]; · iexact Hinfo1
    isplitl [Halive1]; · iexact Halive1
    isplitl [Hu1]; · iexact Hu1
    isplitl [Hinfo2]; · iexact Hinfo2
    isplitl [Halive2]; · iexact Halive2
    iexact Hu2

private theorem checkValueDerefLang_unit_eq {T : Type} [Target T] (env : GlobalEnv (BasicMem T)) :
    env.checkValueDerefLang unitValue unitTy = Pure.pure () := by
  unfold GlobalEnv.checkValueDerefLang unitValue unitTy
  dsimp only
  simp [GlobalEnv.checkTupleFieldsDerefLang, Pure.pure]

theorem iwp_evalTerminator_return_bottom_unit_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (argLoc : LocalName) (arg_ty : Ty)
    (retPtr argPtr : ThinPointer (BasicProvenance Unit))
    (retId argId : AllocId) (arg_sz : Size) (arg_al : Align)
    (P : IProp GF)
    (hne : fr.func.ret ≠ argLoc)
    (hbot : fr.stack_pop_action = .BottomOfStack)
    (hloc : fr.locals = (SpecMap.empty.insertOnly fr.func.ret retPtr).insertOnly argLoc argPtr)
    (hret_ty : fr.func.locals.get fr.func.ret = some unitTy)
    (harg_ty : fr.func.locals.get argLoc = some arg_ty)
    (hr_prov : retPtr.provenance = some (retId, ()))
    (ha_prov : argPtr.provenance = some (argId, ()))
    (harg_lay : arg_ty.layout? T = some (.Sized arg_sz arg_al))
    (hunit_wf : unitTy.Wf T env.prog) :
    let th : Thread (BasicMem T) := { stack := [fr], state := .Enabled, unwind_payloads := up }
    alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
      place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      alloc_info (T := T) argId .Stack argPtr.addr arg_sz arg_al ∗
      alloc_alive (T := T) argId .Stack arg_sz (.own 1) ∗
      place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty ∗
      WPi (embedLangStep tid (triggerConcLang (M := BasicMem T) .finishBottomFrame).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ fun () => P }} ⊢
      WPi (embedLangStep tid (th.evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ th', ⌜th' = { stack := [], state := .Terminated, unwind_payloads := up }⌝ ∗ P }} := by
  let R : IProp GF := iprop(
    alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
    alloc_info (T := T) argId .Stack argPtr.addr arg_sz arg_al ∗
    alloc_alive (T := T) argId .Stack arg_sz (.own 1) ∗
    place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty)
  have hal1 : Align.ONE.isAligned retPtr.addr = true := by
    simp [Align.isAligned, Align.ONE, Align.bytes]
    exact Int.emod_one retPtr.addr
  have hret_loc : fr.locals.get fr.func.ret = some retPtr := by
    rw [hloc]; exact specMap_get_insertOnly_two_left fr.func.ret argLoc retPtr argPtr hne
  have htear : R ∗ place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro ⟨⟨Hri, Hra, Hai, Haa, Hau⟩, Hrp⟩
    ihave Hru := place_pts_to_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy $$ Hrp
    iapply (iwp_teardownLocalsLang_two SpawnOblig NoErrPost tid (Ms := ⊤) env fr
      fr.func.ret argLoc retPtr argPtr retId argId Size.ZERO arg_sz Align.ONE arg_al unitTy arg_ty
      hne hloc (by unfold SpecMap.indexAtM; rw [hret_ty]; rfl) (by unfold SpecMap.indexAtM; rw [harg_ty]; rfl)
      hr_prov ha_prov rfl harg_lay) $$ [Hri Hra Hru Hai Haa Hau]
    isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hru]; · iexact Hru
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    iexact Hau
  have hderef : R ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang unitValue unitTy).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => R }} := by
    rw [checkValueDerefLang_unit_eq, embedLangStep_pure]
    iintro HR; iapply wpi_pure; iexact HR
  iintro ⟨Hri, Hra, Hrp, Hai, Haa, Hau, Hfin⟩
  iapply (iwp_evalTerminator_return_bottom_post SpawnOblig TermPost tid
    fr .Enabled up env unitTy (.Sized Size.ZERO Align.ONE) Align.ONE retPtr (.own 1) unitValue R iprop(emp) P
    hbot hret_ty rfl rfl hret_loc hal1 hunit_wf htear hderef) $$ [Hri Hra Hai Haa Hau Hrp Hfin]
  isplitl [Hri Hra Hai Haa Hau]
  · isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    iexact Hau
  isplitl [Hrp]; · iexact Hrp
  iintro _; iexact Hfin

theorem iwp_evalTerminator_return_bottom_unit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (argLoc : LocalName) (arg_ty : Ty)
    (retPtr argPtr : ThinPointer (BasicProvenance Unit))
    (retId argId : AllocId) (arg_sz : Size) (arg_al : Align)
    (Q_fin : IProp GF) (Φ : Thread (BasicMem T) → IProp GF)
    (hne : fr.func.ret ≠ argLoc)
    (hbot : fr.stack_pop_action = .BottomOfStack)
    (hloc : fr.locals = (SpecMap.empty.insertOnly fr.func.ret retPtr).insertOnly argLoc argPtr)
    (hret_ty : fr.func.locals.get fr.func.ret = some unitTy)
    (harg_ty : fr.func.locals.get argLoc = some arg_ty)
    (hr_prov : retPtr.provenance = some (retId, ()))
    (ha_prov : argPtr.provenance = some (argId, ()))
    (harg_lay : arg_ty.layout? T = some (.Sized arg_sz arg_al))
    (hunit_wf : unitTy.Wf T env.prog) :
    let th : Thread (BasicMem T) := { stack := [fr], state := .Enabled, unwind_payloads := up }
    alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
      place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      alloc_info (T := T) argId .Stack argPtr.addr arg_sz arg_al ∗
      alloc_alive (T := T) argId .Stack arg_sz (.own 1) ∗
      place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty ∗
      finish_oblig N γ tid Q_fin ∗
      ▷ Q_fin ∗
      ▷ TermPost .Deadlock ⊢
      WPi (embedLangStep tid (th.evalTerminatorLang env .Return).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  let R : IProp GF := iprop(
    alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
    alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
    alloc_info (T := T) argId .Stack argPtr.addr arg_sz arg_al ∗
    alloc_alive (T := T) argId .Stack arg_sz (.own 1) ∗
    place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty)
  have hal1 : Align.ONE.isAligned retPtr.addr = true := by
    simp [Align.isAligned, Align.ONE, Align.bytes]
    exact Int.emod_one retPtr.addr
  have hret_loc : fr.locals.get fr.func.ret = some retPtr := by
    rw [hloc]; exact specMap_get_insertOnly_two_left fr.func.ret argLoc retPtr argPtr hne
  have htear : R ∗ place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ⊢
      WPi (embedLangStep tid fr.teardownLocalsLang.run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro ⟨⟨Hri, Hra, Hai, Haa, Hau⟩, Hrp⟩
    ihave Hru := place_pts_to_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy $$ Hrp
    iapply (iwp_teardownLocalsLang_two SpawnOblig NoErrPost tid (Ms := ⊤) env fr
      fr.func.ret argLoc retPtr argPtr retId argId Size.ZERO arg_sz Align.ONE arg_al unitTy arg_ty
      hne hloc (by unfold SpecMap.indexAtM; rw [hret_ty]; rfl) (by unfold SpecMap.indexAtM; rw [harg_ty]; rfl)
      hr_prov ha_prov rfl harg_lay) $$ [Hri Hra Hru Hai Haa Hau]
    isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hru]; · iexact Hru
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    iexact Hau
  have hderef : R ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang unitValue unitTy).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => R }} := by
    rw [checkValueDerefLang_unit_eq, embedLangStep_pure]
    iintro HR; iapply wpi_pure; iexact HR
  iintro ⟨Hri, Hra, Hrp, Hai, Haa, Hau, Hfob, HQfin, Hdead⟩
  iapply (iwp_evalTerminator_return_bottom SpawnOblig TermPost N γ tid
    fr .Enabled up env unitTy (.Sized Size.ZERO Align.ONE) Align.ONE retPtr (.own 1) unitValue R iprop(emp) Q_fin Φ
    hbot hret_ty rfl rfl hret_loc hal1 hunit_wf htear hderef) $$ [Hri Hra Hai Haa Hau Hrp Hfob HQfin Hdead]
  isplitl [Hri Hra Hai Haa Hau]
  · isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    iexact Hau
  isplitl [Hrp]; · iexact Hrp
  iintro _
  isplitl [Hfob]; · iexact Hfob
  isplitl [HQfin]; · iexact HQfin
  iexact Hdead

end ReturnBottomUnitWP

end MiniRust.Iris
