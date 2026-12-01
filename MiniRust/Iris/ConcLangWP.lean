import MiniRust.Iris.LangWP

/-!
# Concurrency Intrinsic WP Rules in Iris (`IProp GF`)

This file provides `LangWP`-level reasoning rules (generic over any
`H_conc : iHandler (ConcSig (BasicMem T)) GF`) for all 5 concurrency intrinsics
in `Thread.evalIntrinsicLang` (`Lock.Create`, `Lock.Acquire`, `Lock.Release`,
`Join`, and `Spawn`), together with `iwp_createFrameLang_spawn` and
`iwp_evalTerminator_return_bottom_unit`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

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
    Pure.pure, ExceptT.pure, ITree.pure, ITree.liftPanic]
  rfl

private theorem liftM_indexAtM_two_1 {M : Type} [inst : Memory M] {α : Type} (x y : α) :
    (liftM (SpecList.indexAtM [x, y] 1) : LangStepM M α) = pure y := by
  simp only [SpecList.indexAtM, assertM, Option.unwrapM, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, Bind.bind, ExceptT.mk,
    Pure.pure, ExceptT.pure, ITree.pure, ITree.liftPanic]
  rfl

theorem iwp_evalIntrinsic_lockCreate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (int_ty : IntType) (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    H_conc.handle .lockCreate (fun lid => Φ (.Int lid, self)) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env (.Lock .Create) [] (.Int int_ty)).run Φ := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env (.Lock .Create) [] (.Int int_ty)) =
      (triggerConcLang .lockCreate >>= fun lid => pure (.Int lid, self)) := rfl
  rw [heq]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerConc H_conc NoErrPost .lockCreate)
  istop
  refine H_conc.mono_ext .lockCreate fun lid => ?_
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro (P := Φ (.Int lid, self))

theorem iwp_evalIntrinsic_lockAcquire {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (lock_id : Int) (arg_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    H_conc.handle (.lockAcquire lock_id)
        (fun (acq : Bool) => Φ (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id })) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env (.Lock .Acquire) [(.Int lock_id, arg_ty)] unitTy).run Φ := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env (.Lock .Acquire) [(.Int lock_id, arg_ty)] unitTy) =
      (triggerConcLang (.lockAcquire lock_id) >>= fun (acq : Bool) =>
        pure (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id })) := by
    have hlen : (SpecList.len [((.Int lock_id : Value (BasicProvenance Unit)), arg_ty)] != 1) = false := rfl
    have hret : (unitTy != unitTy) = false := ty_bne_unitTy_self
    unfold Thread.evalIntrinsicLang
    simp only [hlen, hret, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, pure_bind]
  rw [heq]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerConc H_conc NoErrPost (.lockAcquire lock_id))
  istop
  refine H_conc.mono_ext (.lockAcquire lock_id) fun (acq : Bool) => ?_
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro (P := Φ (unitValue, if acq then self else { self with state := .BlockedOnLock lock_id }))

theorem iwp_evalIntrinsic_lockRelease {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (lock_id : Int) (arg_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    H_conc.handle (.lockRelease lock_id) (fun () => Φ (unitValue, self)) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env (.Lock .Release) [(.Int lock_id, arg_ty)] unitTy).run Φ := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env (.Lock .Release) [(.Int lock_id, arg_ty)] unitTy) =
      (triggerConcLang (.lockRelease lock_id) >>= fun () => pure (unitValue, self)) := by
    have hlen : (SpecList.len [((.Int lock_id : Value (BasicProvenance Unit)), arg_ty)] != 1) = false := rfl
    have hret : (unitTy != unitTy) = false := ty_bne_unitTy_self
    unfold Thread.evalIntrinsicLang
    simp only [hlen, hret, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, pure_bind]
  rw [heq]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerConc H_conc NoErrPost (.lockRelease lock_id))
  istop
  refine H_conc.mono_ext (.lockRelease lock_id) fun () => ?_
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro (P := Φ (unitValue, self))

theorem iwp_evalIntrinsic_join {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (thread_id : Int) (arg_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    H_conc.handle (.join thread_id)
        (fun (done : Bool) => Φ (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id })) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .Join [(.Int thread_id, arg_ty)] unitTy).run Φ := by
  iintro Hh
  have heq : (self.evalIntrinsicLang env .Join [(.Int thread_id, arg_ty)] unitTy) =
      (triggerConcLang (.join thread_id) >>= fun (done : Bool) =>
        pure (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id })) := by
    have hlen : (SpecList.len [((.Int thread_id : Value (BasicProvenance Unit)), arg_ty)] != 1) = false := rfl
    have hret : (unitTy != unitTy) = false := ty_bne_unitTy_self
    unfold Thread.evalIntrinsicLang
    simp only [hlen, hret, Bool.false_eq_true, ↓reduceIte, liftM_indexAtM_two_0, pure_bind]
  rw [heq]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerConc H_conc NoErrPost (.join thread_id))
  istop
  refine H_conc.mono_ext (.join thread_id) fun (done : Bool) => ?_
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro (P := Φ (unitValue, if done then self else { self with state := .BlockedOnJoin thread_id }))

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
    change ITree.liftPanic (Functor.map Except.ok (Ty.encode T ty val)) = _; rw [henc]; rfl
  rw [h1, pure_bind]

theorem iwp_typedStoreUnwrapLang_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.typedStoreUnwrapLang ptr v ty al .None).run
        (fun () => place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty) := by
  iintro ⟨#Hv, Huninit⟩
  ihave %hisok := val_valid_isOk env v ty $$ Hv
  icases (val_valid_imp_ValueValid T env v ty) $$ Hv with ⟨%hvv, _⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty v hwf hvv
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      iprop(∃ old_bs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) old_bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%old_bs, Hraw⟩
  icases (show place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) old_bs ty ⊢@{IProp GF}
      iprop(∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ size, ∃ align,
        ⌜({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).aligned = true ∧
          ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.provenance = some (id, ()) ∧
          off.bytes = ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.addr - base_addr ∧
          ty.layout? T = some (.Sized size align) ∧
          ty.layout T = .ret (.Sized size align) ∧
          align.isAligned ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.addr = true ∧
          old_bs.length = size.bytesNat⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off (.own 1) old_bs) from by
      unfold place_pts_raw; exact .rfl) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  have hnew_len : new_bs.length = size.bytesNat :=
    Ty.encode_length env.prog ty v new_bs size align hwf hlay_opt ((runPanic_eq_ok_iff _ _).mpr henc)
  have hisok_lift : (liftM (ResultPanicM.isOk (env.checkValue v ty)) : LangStepM (BasicMem T) Bool) =
      Pure.pure true := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hisok]; rfl
  have hassert : (liftM (assertM true "trying to store ill-formed value for type") :
      LangStepM (BasicMem T) Unit) = pure () := rfl
  rw [typedStoreUnwrapLang_eq_bind_enc_al env ptr v ty al new_bs henc, hisok_lift, pure_bind, hassert, pure_bind]
  iapply (iwp_lang_triggerMem H_conc TermPost (.storeUnwrap ptr new_bs al .None))
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr [Hslice]; · ipureintro; exact hal
  by_cases hnil : new_bs = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [← hnew_len, hnil]; rfl))
    ileft; isplitr [Hslice]; · ipureintro; exact hnil
    subst hnil hold_nil
    unfold place_pts place_pts_raw
    iexists []; isplitr [Hslice]; · ipureintro; exact henc
    isplitl [Hslice]
    · iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr [Hslice]; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr; · iexact Hinfo
      iexact Hslice
    · iexact Hv
  · iright; isplitr [Hslice]; · ipureintro; exact hnil
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, old_bs
    isplitr [Hslice]; · ipureintro; exact ⟨hprov, hoff, hlen.trans hnew_len.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    unfold place_pts place_pts_raw
    iexists new_bs; isplitr [Hslice']; · ipureintro; exact henc
    isplitl [Hslice']
    · iexists id, kind, base_addr, alloc_sz, alloc_al, off, size, align
      isplitr [Hslice']; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hnew_len⟩
      isplitr; · iexact Hinfo
      iexact Hslice'
    · iexact Hv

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
      simp [hpm, hqm, Pure.pure, ITree.pure, Ty.layout, Ty.layout?] at h ⊢
    all_goals first | (cases h) | (constructor <;> rfl)
  | .Int _, h | .Bool, h | .Tuple _ _ _, h | .Array _ _, h
  | .Union _ _ _ _, h | .Enum _ _ _ _ _, h | .Slice _, h | .TraitObject _, h => by
    unfold checkAbiCompatibility at h; simp [Pure.pure, ITree.pure] at h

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
  cases compare k ek <;> first | rfl | dsimp only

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

private theorem liftM_panic_ret {M : Type} [inst : Memory M] {α : Type} (x : α) (t : ITree PanicSig α)
    (ht : t = .ret x) : (liftM t : LangStepM M α) = pure x := by
  change ITree.liftPanic (Functor.map Except.ok t) = _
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

private theorem alloc_info_dup' {T : Type} {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (addr : Address) (size : Size) (align : Align) :
    alloc_info (T := T) id kind addr size align ⊢@{IProp GF}
      alloc_info (T := T) id kind addr size align ∗ alloc_info (T := T) id kind addr size align := by
  iintro #H; isplitl [] <;> iexact H

theorem iwp_createFrameLang_spawn {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (env.createFrameLang func .BottomOfStack .C unitTy [(data_ptr, .Ptr data_ptr_ty)]).run
        (fun init_frame => iprop(∃ retId retPtr argId argPtr,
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
          place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty))) := by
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
  iintro Hv
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := (iwp_stackFrame_storageLiveLang H_conc NoErrPost (LeakPost := LeakPost) frame0 func.ret
    unitTy Size.ZERO Align.ONE SpecMap.empty
    (by unfold SpecMap.indexAtM; rw [hret]; rfl) hunit_lay_ret rfl hsz0) $$ []
  · itrivial
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hv H1
  iapply iwp_itree_mono $$ Hw1
  intro frame1; iintro ⟨⟨%retId, %retAddr, ⟨%hr_pos, %hr_al, %hr_inb, %hf1⟩, HretInfo, HretAlive, HretSlice⟩, Hv⟩
  subst hf1
  let retPtr : ThinPointer (BasicProvenance Unit) := { addr := retAddr, provenance := some (retId, ()) }
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H2 := (iwp_stackFrame_storageLiveLang H_conc NoErrPost (LeakPost := LeakPost)
    { frame0 with locals := SpecMap.empty.insertOnly func.ret retPtr } argLoc
    arg_ty ptr_sz ptr_al (SpecMap.empty.insertOnly func.ret retPtr)
    (by unfold SpecMap.indexAtM; rw [harg]; rfl) harg_lay_ret
    (specMap_remove_insertOnly_ne func.ret argLoc retPtr hne) hsz_ptr) $$ []
  · itrivial
  ihave Hw2 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(val_valid T env data_ptr (.Ptr data_ptr_ty) ∗
      alloc_info (T := T) retId .Stack retAddr Size.ZERO Align.ONE ∗
      alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
      alloc_slice_pts (T := T) retId ⟨0⟩ (.own 1) (List.replicate Size.ZERO.bytesNat .Uninit))) $$
    [Hv HretInfo HretAlive HretSlice] H2
  · isplitl [Hv]; · iexact Hv
    isplitl [HretInfo]; · iexact HretInfo
    isplitl [HretAlive]; · iexact HretAlive
    iexact HretSlice
  iapply iwp_itree_mono $$ Hw2
  intro frame2; iintro ⟨⟨%argId, %argAddr, ⟨%ha_pos, %ha_al, %ha_inb, %hf2⟩, HargInfo, HargAlive, HargSlice⟩,
    Hv, HretInfo, HretAlive, HretSlice⟩
  subst hf2
  let argPtr : ThinPointer (BasicProvenance Unit) := { addr := argAddr, provenance := some (argId, ()) }
  have hloc_idx : (liftM (((SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr).indexAtM argLoc) :
      LangStepM (BasicMem T) (ThinPointer (BasicProvenance Unit))) = pure argPtr :=
    liftM_panic_ret argPtr _ (by unfold SpecMap.indexAtM; rw [specMap_get_insertOnly_two_right func.ret argLoc retPtr argPtr hne]; rfl)
  rw [hloc_idx, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  have HargUninit : (alloc_info (T := T) argId .Stack argAddr ptr_sz ptr_al ∗
      alloc_slice_pts (T := T) (GF := GF) argId ⟨0⟩ (.own 1) (List.replicate ptr_sz.bytesNat .Uninit)) ⊢
      place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr data_ptr_ty) := by
    unfold place_pts_uninit place_pts_raw
    iintro ⟨Hi, Hs⟩
    iexists (List.replicate ptr_sz.bytesNat .Uninit), argId, .Stack, argAddr, ptr_sz, ptr_al, ⟨0⟩, ptr_sz, ptr_al
    isplitr [Hi Hs]; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, argPtr], hptr_lay, hptr_lay_ret, ha_al, List.length_replicate⟩
    isplitl [Hi]; · iexact Hi
    iexact Hs
  ihave ⟨HargInfo, HargInfo'⟩ := (alloc_info_dup' argId .Stack argAddr ptr_sz ptr_al) $$ HargInfo
  ihave HargU := HargUninit $$ [HargInfo HargSlice]
  · isplitl [HargInfo]; · iexact HargInfo
    iexact HargSlice
  ihave Hst := iwp_typedStoreUnwrapLang_uninit hwide H_conc NoErrPost env argPtr ptr_al data_ptr (.Ptr data_ptr_ty)
    ha_al hwf $$ [Hv HargU]
  · isplitl [Hv]; · iexact Hv
    iexact HargU
  ihave Hw3 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(alloc_info (T := T) retId .Stack retAddr Size.ZERO Align.ONE ∗
      alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) ∗
      alloc_slice_pts (T := T) retId ⟨0⟩ (.own 1) (List.replicate Size.ZERO.bytesNat .Uninit) ∗
      alloc_info (T := T) argId .Stack argAddr ptr_sz ptr_al ∗
      alloc_alive (T := T) argId .Stack ptr_sz (.own 1))) $$
    [HretInfo HretAlive HretSlice HargInfo' HargAlive] Hst
  · isplitl [HretInfo]; · iexact HretInfo
    isplitl [HretAlive]; · iexact HretAlive
    isplitl [HretSlice]; · iexact HretSlice
    isplitl [HargInfo']; · iexact HargInfo'
    iexact HargAlive
  iapply iwp_itree_mono $$ Hw3
  intro (); iintro ⟨HargPts, HretInfo, HretAlive, HretSlice, HargInfo, HargAlive⟩
  ihave ⟨HretInfo, HretInfo'⟩ := (alloc_info_dup' retId .Stack retAddr Size.ZERO Align.ONE) $$ HretInfo
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro
  iexists retId, retPtr, argId, argPtr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hr_pos, hr_al, ha_pos, ha_al, rfl⟩
  isplitl [HretInfo]; · iexact HretInfo
  isplitl [HretAlive]; · iexact HretAlive
  isplitl [HretInfo' HretSlice]
  · unfold place_pts_uninit place_pts_raw
    iexists (List.replicate Size.ZERO.bytesNat .Uninit), retId, .Stack, retAddr, Size.ZERO, Align.ONE, ⟨0⟩, Size.ZERO, Align.ONE
    isplitr [HretInfo' HretSlice]; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, retPtr], hunit_lay_opt, hunit_lay_ret, hr_al, List.length_replicate⟩
    isplitl [HretInfo']; · iexact HretInfo'
    iexact HretSlice
  isplitl [HargInfo]; · iexact HargInfo
  isplitl [HargAlive]; · iexact HargAlive
  iexact HargPts

theorem iwp_evalIntrinsic_spawn {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      H_conc.handle (.spawn init_frame) (fun tid => Φ (.Int tid, self))) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .Spawn [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)] (.Int int_ty)).run Φ := by
  iintro ⟨Hv, Hk⟩
  have hfn_m : (liftM (env.fnFromPtr fn_ptr) : LangStepM (BasicMem T) Function) = Pure.pure func := by
    change ITree.liftPanic (env.fnFromPtr fn_ptr) = _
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
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hcf := iwp_createFrameLang_spawn hwide H_conc NoErrPost (LeakPost := LeakPost)
    env func argLoc arg_ty data_ptr data_ptr_ty ptr_sz ptr_al
    hconv hargs hne hret harg hcompat hptr_lay hwf hsz0 hsz_ptr $$ Hv
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ [Hk] Hcf
  · iexact Hk
  iapply iwp_itree_mono $$ Hw
  intro init_frame; iintro ⟨Hpre, Hk⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerConc H_conc NoErrPost (.spawn init_frame))
  ihave Hh := Hk $$ Hpre
  istop
  refine H_conc.mono_ext (.spawn init_frame) fun tid => ?_
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro (P := Φ (.Int tid, self))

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

private theorem place_pts_to_uninit' {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p (.own 1) v ty ⊢@{IProp GF} place_pts_uninit T env p (.own 1) ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, %_, Hraw, _⟩
  iexists bs
  iexact Hraw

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
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      iprop(∃ bs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%bs, Hraw⟩
  icases (show place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) bs ty ⊢@{IProp GF}
      iprop(∃ id', ∃ kind', ∃ base_addr', ∃ alloc_sz', ∃ alloc_al', ∃ off', ∃ size', ∃ align',
        ⌜({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).aligned = true ∧
          ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.provenance = some (id', ()) ∧
          off'.bytes = ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.addr - base_addr' ∧
          ty.layout? T = some (.Sized size' align') ∧
          ty.layout T = .ret (.Sized size' align') ∧
          align'.isAligned ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.addr = true ∧
          bs.length = size'.bytesNat⌝ ∗
        alloc_info (T := T) id' kind' base_addr' alloc_sz' alloc_al' ∗
        alloc_slice_pts (T := T) id' off' (.own 1) bs) from by
      unfold place_pts_raw; exact .rfl) $$ Hraw with
    ⟨%id', %kind', %base_addr', %alloc_sz', %alloc_al', %off', %size', %align',
      ⟨%_, %hp', %hoff', %hl', %_, %_, %hlen'⟩, #Hinfo', Hslice⟩
  have hid : id' = aid := by
    have : (some (id', ()) : Option (AllocId × Unit)) = some (aid, ()) := by
      simpa [ThinPointer.widen] using hp'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  cases hid
  ihave Hw := alloc_info_agree aid .Stack kind' ptr.addr base_addr'
    sz alloc_sz' al alloc_al' $$ Hinfo
  ihave ⟨%hk, %hb, %hsz_eq, %hal_eq⟩ := Hw $$ Hinfo'
  have hsz' : size' = sz := by
    have : some (LayoutStrategy.Sized size' align') = some (LayoutStrategy.Sized sz al) := hl'.symm.trans hlay
    exact (LayoutStrategy.Sized.inj (Option.some.inj this)).1
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1
    simpa [Size.bytes, ThinPointer.widen, hb] using hoff'
  subst hoff0 hsz'
  iexists bs
  isplitr [Hslice]; · ipureintro; exact hlen'
  iexact Hslice

private theorem iwp_storageDead_local {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (fr.storageDeadLang k).run
        (fun fr' => iprop(⌜fr' = { fr with locals := locals' }⌝)) := by
  iintro ⟨#Hinfo, Halive, Huninit⟩
  ihave ⟨%bs, %hbs_len, Hslice⟩ := place_pts_uninit_unpack env ptr aid sz al ty hprov hlay $$ [Hinfo Huninit]
  · isplitr; · iexact Hinfo
    iexact Huninit
  have hlay_ret : ty.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay
  iapply (iwp_stackFrame_storageDeadLang H_conc TermPost (LeakPost := LeakPost)
    fr k ty sz al ptr locals' aid bs hidx hlay_ret hrem hprov hbs_len) $$ [Hinfo Halive Hslice]
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

private theorem iwp_teardown_two_ordered {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (do let fr1 ← fr.storageDeadLang k1; let fr2 ← fr1.storageDeadLang k2; triggerMem (MemReq.endCall fr2.extra)).run
        (fun () => iprop(emp)) := by
  iintro ⟨Hinfo1, Halive1, Hu1, Hinfo2, Halive2, Hu2⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := iwp_storageDead_local H_conc NoErrPost (LeakPost := LeakPost)
    env fr k1 v1 (SpecMap.empty.insertOnly k2 v2) id1 sz1 al1 ty1 hidx1 hrem1 hprov1 hlay1 $$ [Hinfo1 Halive1 Hu1]
  · isplitl [Hinfo1]; · iexact Hinfo1
    isplitl [Halive1]; · iexact Halive1
    iexact Hu1
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(alloc_info (T := T) id2 .Stack v2.addr sz2 al2 ∗
      alloc_alive (T := T) id2 .Stack sz2 (.own 1) ∗
      place_pts_uninit T env { ptr := v2.widen none, aligned := true } (.own 1) ty2)) $$
    [Hinfo2 Halive2 Hu2] H1
  · isplitl [Hinfo2]; · iexact Hinfo2
    isplitl [Halive2]; · iexact Halive2
    iexact Hu2
  iapply iwp_itree_mono $$ Hw1
  intro fr1; iintro ⟨%hfr1, Hinfo2, Halive2, Hu2⟩
  subst hfr1
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H2 := iwp_storageDead_local H_conc NoErrPost (LeakPost := LeakPost)
    env { fr with locals := SpecMap.empty.insertOnly k2 v2 } k2 v2 SpecMap.empty id2 sz2 al2 ty2
    hidx2 (specMap_remove_singleton_eq k2 v2) hprov2 hlay2 $$ [Hinfo2 Halive2 Hu2]
  · isplitl [Hinfo2]; · iexact Hinfo2
    isplitl [Halive2]; · iexact Halive2
    iexact Hu2
  iapply iwp_itree_mono $$ H2
  intro fr2; iintro %hfr2
  subst hfr2
  iapply (iwp_lang_triggerMem H_conc TermPost (.endCall ()))
  dsimp only [basicMem_iHandler, basicMem_handle]
  itrivial

theorem iwp_teardownLocalsLang_two {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost fr.teardownLocalsLang.run (fun () => iprop(emp)) := by
  iintro ⟨Hinfo1, Halive1, Hu1, Hinfo2, Halive2, Hu2⟩
  cases hcmp : compare k2 k1 with
  | eq => exact absurd (localName_compare_eq.mp hcmp).symm hne
  | lt =>
    rw [teardownLocalsLang_two_eq_lt fr k1 k2 v1 v2 hloc hcmp]
    have hrem1 : fr.locals.remove k2 = (some v2, SpecMap.empty.insertOnly k1 v1) := by
      rw [hloc]; exact specMap_remove_two_first_lt k1 k2 v1 v2 hcmp
    iapply (iwp_teardown_two_ordered H_conc TermPost env fr k2 k1 v2 v1 id2 id1 sz2 sz1 al2 al1 ty2 ty1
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
    iapply (iwp_teardown_two_ordered H_conc TermPost env fr k1 k2 v1 v2 id1 id2 sz1 sz2 al1 al2 ty1 ty2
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

theorem iwp_evalTerminator_return_bottom_unit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      H_conc.handle .finishBottomFrame (fun () => P) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (th.evalTerminatorLang env .Return).run
        (fun th' => iprop(⌜th' = { stack := [], state := .Terminated, unwind_payloads := up }⌝ ∗ P)) := by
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
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost fr.teardownLocalsLang.run (fun () => iprop(emp)) := by
    iintro ⟨⟨Hri, Hra, Hai, Haa, Hau⟩, Hrp⟩
    ihave Hru := place_pts_to_uninit' env { ptr := retPtr.widen none, aligned := true } unitValue unitTy $$ Hrp
    iapply (iwp_teardownLocalsLang_two H_conc NoErrPost (LeakPost := LeakPost) env fr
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
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang unitValue unitTy).run
        (fun () => R) := by
    rw [checkValueDerefLang_unit_eq]
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    exact fupd_intro (P := R)
  iintro ⟨Hri, Hra, Hrp, Hai, Haa, Hau, Hfin⟩
  iapply (iwp_evalTerminator_return_bottom_post H_conc TermPost (LeakPost := LeakPost)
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

end ReturnBottomUnitWP

end MiniRust.Iris
