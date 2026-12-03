import MiniRust.Iris.BasicMemHeap
import MiniRust.Iris.ConcLogic
import MiniRust.Iris.StepLemmas

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

section HandlerAndLifting

/-- Empty termination postcondition (`False`), ruling out abnormal termination during pure sub-computations. -/
def NoErrPost {GF : BundledGFunctors} : TerminationInfo → IProp GF :=
  fun _ => iprop(False)

theorem iwp_itree_noErr_weaken {E : EffectSig} {α : Type}
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF) :
    iwp_itree H NoErrPost t Φ ⊢ iwp_itree H TermPost t Φ := by
  induction t with
  | ret res =>
    cases res with
    | ok a => exact .rfl
    | error _ =>
      dsimp only [iwp_itree, NoErrPost]
      iintro H
      imod H with %Hf
      exfalso; exact Hf
  | vis q k ih =>
    dsimp only [iwp_itree]
    exact BIFUpdate.mono (H.mono_ext q ih)

theorem iwp_itree_noErr_bind {E : EffectSig} {α β : Type}
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ExceptT TerminationInfo (ITree E) α)
    (f : α → ExceptT TerminationInfo (ITree E) β) (Φ : β → IProp GF) :
    iwp_itree H NoErrPost t.run (fun a => iwp_itree H TermPost (f a).run Φ) ⊢
      iwp_itree H TermPost (t >>= f).run Φ :=
  (iwp_itree_noErr_weaken H TermPost t.run _).trans (iwp_itree_bind H TermPost t f Φ)

theorem iwp_itree_isOk {E : EffectSig} {α : Type}
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ExceptT TerminationInfo (ITree E) α) (Φ : α → IProp GF) :
    iwp_itree H NoErrPost t.run Φ ⊢
      iwp_itree H TermPost (ExceptT.lift (ResultM.isOk t)).run
        (fun ok => iprop(⌜ok = true⌝ ∗ ∃ a, Φ a)) := by
  have aux : ∀ tr : ITree E (Except TerminationInfo α),
      iwp_itree H NoErrPost tr Φ ⊢
        iwp_itree H TermPost
          (ITree.bind (ITree.bind tr fun | .ok _ => .ret true | .error _ => .ret false)
            (ITree.pure ∘ Except.ok))
          (fun ok => iprop(⌜ok = true⌝ ∗ ∃ a, Φ a)) := by
    intro tr
    induction tr with
    | ret res =>
      cases res with
      | ok a =>
        dsimp only [ITree.bind, ITree.pure, Function.comp, iwp_itree]
        iintro Hφ
        imod Hφ
        imodintro
        isplit; · ipureintro; rfl
        iexists a; iexact Hφ
      | error _ =>
        dsimp only [ITree.bind, ITree.pure, Function.comp, iwp_itree, NoErrPost]
        iintro H
        imod H with %Hf
        exfalso; exact Hf
    | vis q k ih =>
      dsimp only [ITree.bind, iwp_itree]
      exact BIFUpdate.mono (H.mono_ext q ih)
  exact aux t.run

theorem iwp_lang_liftPanic {T α : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (m : PanicM α) {a : α} (hm : m = .ret a) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (liftM m : LangStepM (BasicMem T) α).run (fun r => iprop(⌜r = a⌝)) := by
  have hrun : (liftM m : LangStepM (BasicMem T) α).run = .ret (.ok a) := by
    simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
      Functor.map]
    rw [hm]; rfl
  rw [hrun]
  dsimp only [iwp_itree]
  iintro _
  imodintro
  ipureintro; rfl

theorem iwp_lang_liftResultPanic {T α : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (m : ResultPanicM α) {a : α} (hm : m.run = .ret (.ok a)) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (liftM m : LangStepM (BasicMem T) α).run (fun r => iprop(⌜r = a⌝)) := by
  have hrun : (liftM m : LangStepM (BasicMem T) α).run = .ret (.ok a) := by
    simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk]
    dsimp only [ExceptT.run] at hm
    rw [hm]; rfl
  rw [hrun]
  dsimp only [iwp_itree]
  iintro _
  imodintro
  ipureintro; rfl

theorem iwp_lang_triggerMem {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (q : MemReq (BasicProvenance Unit) Unit)
    (Φ : MemResp (BasicProvenance Unit) Unit q → IProp GF) :
    (basicMem_iHandler T LeakPost).handle (.inl q) Φ ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (triggerMem (M := BasicMem T) q).run Φ := by
  unfold triggerMem ExceptT.run
  dsimp only [ExceptT.lift, ExceptT.mk, Functor.map, ITree.trigger, ITree.bind, ITree.pure,
    Function.comp, iwp_itree, lang_iHandler, iHandler.sum]
  iintro Hh
  imodintro
  iapply ((basicMem_iHandler T LeakPost).mono_ext (.inl q) (fun r => fupd_intro (E := ⊤) (P := Φ r)))
  iexact Hh

theorem iwp_lang_triggerCast {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (q : CastReq (BasicProvenance Unit))
    (Φ : CastResp (BasicProvenance Unit) q → IProp GF) :
    (basicMem_iHandler T LeakPost).handle (.inr q) Φ ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (triggerCast (M := BasicMem T) q).run Φ := by
  unfold triggerCast ExceptT.run
  dsimp only [ExceptT.lift, ExceptT.mk, Functor.map, ITree.trigger, ITree.bind, ITree.pure,
    Function.comp, iwp_itree, lang_iHandler, iHandler.sum]
  iintro Hh
  imodintro
  iapply ((basicMem_iHandler T LeakPost).mono_ext (.inr q) (fun r => fupd_intro (E := ⊤) (P := Φ r)))
  iexact Hh

end HandlerAndLifting

section ValueValidityLemmas

private theorem checkPtrMetadata_ret {T : Type} [Target T] (env : GlobalEnv (BasicMem T))
    (metaOpt : Option (PointerMeta (BasicProvenance Unit))) (mk : PointerMetaKind)
    (h : match mk, metaOpt with
      | .None, none => True
      | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
      | .VTablePointer trait_name, some (.VTablePointer vptr) =>
        SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ∃ vt, (env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
      | _, _ => False) :
    (GlobalEnv.checkPtrMetadata env metaOpt mk).run = .ret (.ok ()) := by
  unfold GlobalEnv.checkPtrMetadata
  cases mk <;> cases metaOpt
  · rfl
  · exact False.elim h
  · exact False.elim h
  · rename_i pm; cases pm
    · simp only [ensureElseUb, Memory.T] at h ⊢
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · exact False.elim h
  · exact False.elim h
  · rename_i pm; cases pm
    · exact False.elim h
    · rcases h with ⟨hb, vt, hvt, htn⟩
      simp only [ensureElseUb, Memory.T, hb,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
      dsimp only [ExceptT.run] at hvt
      rw [hvt]
      have hbeq : ∀ t : TraitName, (t == t) = true := fun ⟨⟨u⟩⟩ =>
        show (u == u) = true from by simp
      simp only [ITree.bind, ExceptT.bindCont, htn, hbeq,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem ptr_valid_checkPtr {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    ptr_valid T env ptr ptr_ty ⊢@{IProp GF} ⌜(env.checkPtr ptr ptr_ty).run = .ret (.ok ())⌝ := by
  unfold ptr_valid
  iintro ⟨%h1, %h2, Hsp⟩
  have hmeta := checkPtrMetadata_ret env ptr.metadata ptr_ty.metaKind h2
  dsimp only [ExceptT.run] at hmeta
  cases hsp : ptr_ty.safePointee with
  | none =>
    cases ptr_ty with
    | Ref _ _ | Box _ => cases hsp
    | Raw _ =>
      ipureintro
      unfold GlobalEnv.checkPtr ensureElseUb
      simp only [Memory.T] at h1 ⊢
      simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
      erw [hmeta]; rfl
    | FnPtr =>
      icases Hsp with %hne0
      ipureintro
      unfold GlobalEnv.checkPtr ensureElseUb
      simp only [Memory.T] at h1 ⊢
      simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
      erw [hmeta]
      simp only [ITree.bind, ExceptT.bindCont, bne_iff_ne.mpr hne0,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | VTablePtr tn =>
      icases Hsp with %hvt_ex
      rcases hvt_ex with ⟨vt, hvt, htn⟩
      ipureintro
      unfold GlobalEnv.checkPtr ensureElseUb
      simp only [Memory.T] at h1 hvt ⊢
      simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
      erw [hmeta]
      dsimp only [ITree.bind, ExceptT.bindCont, ExceptT.run] at hvt ⊢
      rw [hvt]
      have hbeq : ∀ t : TraitName, (t == t) = true := fun ⟨⟨u⟩⟩ => show (u == u) = true from by simp
      simp only [ITree.bind, ExceptT.bindCont, htn, hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | some pointee =>
    icases Hsp with ⟨%size, %align, %⟨hsz, hal, hsb, hne0, halign, hinh⟩⟩
    ipureintro
    unfold GlobalEnv.checkPtr ensureElseUb
    simp only [Memory.T] at h1 hsb ⊢
    simp only [h1, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
      Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
    erw [hmeta]; dsimp only [ITree.bind, ExceptT.bindCont]
    rw [hsz]; dsimp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
    rw [hal]; dsimp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
    simp only [hsb, halign, hinh, bne_iff_ne.mpr hne0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
private theorem forIn_union_check_loop
    (l0 l : List (List (AbstractByte (BasicProvenance Unit)) × (Offset × Size)))
    (hl : ∃ bs, bs ++ l = l0)
    (h : ∀ p ∈ l, SpecList.len p.1 = p.2.2.bytes) :
    List.forIn'.loop (m := ResultPanicM) l0
      (fun (data, (_, csize)) _ _ => do
        ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
        pure (.yield PUnit.unit))
      l PUnit.unit hl = (Pure.pure PUnit.unit : ResultPanicM PUnit) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    have hp : SpecList.len p.1 = p.2.2.bytes := h p (by simp)
    have htl_mem : ∃ bs, bs ++ tl = l0 := by
      rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [p], by simp⟩
    have ih' := ih htl_mem (fun q hq => h q (by simp [hq]))
    rcases p with ⟨data, ⟨off, csize⟩⟩
    dsimp only at hp
    have hens : ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data" =
        (Pure.pure () : ResultPanicM Unit) := by
      simp [ensureElseUb, hp]
    unfold List.forIn'.loop; dsimp only; rw [hens]
    have hbind : (Pure.pure () >>= fun _ => Pure.pure (ForInStep.yield PUnit.unit) :
        ResultPanicM (ForInStep PUnit)) = Pure.pure (.yield PUnit.unit) := rfl
    rw [hbind]
    have hbind2 : ∀ k : ForInStep PUnit → ResultPanicM PUnit,
        (Pure.pure (ForInStep.yield PUnit.unit) >>= k) = k (.yield PUnit.unit) := fun _ => rfl
    rw [hbind2]
    exact ih'

private theorem forIn_union_check_ret
    (l : List (List (AbstractByte (BasicProvenance Unit)) × (Offset × Size)))
    (h : ∀ p ∈ l, SpecList.len p.1 = p.2.2.bytes) :
    (forIn l PUnit.unit (fun (data, (_, csize)) _ => do
      ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
      pure (.yield PUnit.unit)) : ResultPanicM PUnit).run = .ret (.ok PUnit.unit) := by
  have hloop := forIn_union_check_loop l l ⟨[], rfl⟩ h
  have heq : (forIn l PUnit.unit (fun (data, (_, csize)) _ => do
      ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
      pure (.yield PUnit.unit)) : ResultPanicM PUnit) =
      List.forIn'.loop (m := ResultPanicM) l
        (fun (data, (_, csize)) _ _ => do
          ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
          pure (.yield PUnit.unit))
        l PUnit.unit ⟨[], rfl⟩ := rfl
  rw [heq, hloop]; rfl

private theorem checkPattern_ret
    (val : Value (BasicProvenance Unit)) (pat : PrimPattern) :
    (match val, pat with
      | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
      | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
      | _, _ => False) →
    (match val, pat with
      | .Int i, .PatternedInt niches =>
        ensureElseUb (!(niches.any (fun (s, e) => s ≤ i && i < e))) "Value::Int: integer value in niche"
      | .Ptr ptr, .PatternedPtrNonNull =>
        ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null non-null raw pointer"
      | _, _ => liftM (specPanic "Value: value does not match pattern") :
      ResultPanicM Unit).run = .ret (.ok ()) := by
  intro hpat
  cases val <;> cases pat <;> simp only at hpat <;> try exact False.elim hpat
  · simp [ensureElseUb, hpat]; rfl
  · simp [ensureElseUb, bne_iff_ne.mpr hpat]; rfl

mutual
  theorem val_valid_checkValue {T : Type} [Target T]
      {GF : BundledGFunctors} [BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T))
      (val : Value (BasicProvenance Unit)) (ty : Ty) :
      val_valid T env val ty ⊢@{IProp GF} ⌜(env.checkValue val ty).run = .ret (.ok ())⌝ := by
    match ty with
    | .Int int_ty =>
      cases val <;> simp only [val_valid]
      case Int i =>
        iintro %h; ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        simp only [ensureElseUb, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      all_goals (iintro %hf; cases hf)
    | .Bool =>
      cases val <;> simp only [val_valid]
      case Bool b =>
        iintro _; ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        rfl
      all_goals (iintro %hf; cases hf)
    | .Ptr ptr_ty =>
      cases val <;> simp only [val_valid]
      case Ptr ptr =>
        iintro Hpv
        ihave %hcp := ptr_valid_checkPtr env ptr ptr_ty $$ Hpv
        ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        exact hcp
      all_goals (iintro %hf; cases hf)
    | .PatternedPrim innerTy pat =>
      conv => lhs; unfold val_valid
      iintro ⟨Hv, %hpat⟩
      ihave %hinner := val_valid_checkValue env val innerTy $$ Hv
      ipureintro
      have hbody := checkPattern_ret val pat hpat
      have hrun : (env.checkValue val (.PatternedPrim innerTy pat)).run =
          (env.checkValue val innerTy >>= fun () =>
            match val, pat with
            | .Int i, .PatternedInt niches =>
              ensureElseUb (!(niches.any (fun (s, e) => s ≤ i && i < e))) "Value::Int: integer value in niche"
            | .Ptr ptr, .PatternedPtrNonNull =>
              ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null non-null raw pointer"
            | _, _ => liftM (specPanic "Value: value does not match pattern")).run := by
        cases val <;> cases pat <;> (conv => lhs; arg 1; unfold GlobalEnv.checkValue) <;> rfl
      rw [hrun]
      change ITree.bind (env.checkValue val innerTy).run (ExceptT.bindCont fun () => _) = _
      rw [hinner]; exact hbody
    | .Tuple sized_fields layout unsized_field =>
      cases unsized_field
      · cases val <;> simp only [val_valid]
        case Tuple vals =>
          iintro ⟨%hlen, Hfs⟩
          ihave %htup := tuple_fields_valid_checkTupleFields env vals sized_fields $$ Hfs
          ipureintro
          conv => lhs; arg 1; unfold GlobalEnv.checkValue
          simp only [Option.isNone_none, assertM,
            ensureElseUb, hlen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, Function.comp,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
            Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
          exact htup
        all_goals (iintro %hf; cases hf)
      · simp only [val_valid]; iintro %hf; cases hf
    | .Array elem count =>
      cases val <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨%hlen, Hes⟩
        ihave %harr := array_elems_valid_checkArrayVals env elem vals $$ Hes
        ipureintro
        conv => lhs; arg 1; unfold GlobalEnv.checkValue
        simp only [ensureElseUb, hlen, beq_self_eq_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
          Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
        exact harr
      all_goals (iintro %hf; cases hf)
    | .Union flds chunks sz al =>
      cases val <;> simp only [val_valid]
      case Union chunk_data =>
        iintro %hu; rcases hu with ⟨hlen, hchunks⟩; ipureintro
        have hfor := forIn_union_check_ret (chunk_data.zip chunks) hchunks
        unfold GlobalEnv.checkValue
        have hck : ensureElseUb (SpecList.len chunk_data == SpecList.len chunks)
            "Value::Union: invalid chunk size" = (Pure.pure () : ResultPanicM Unit) := by
          simp [ensureElseUb, SpecList.len, hlen]
        rw [hck]
        change ITree.bind (ExceptT.run (forIn (chunk_data.zip chunks) PUnit.unit
          (fun (data, (_, csize)) _ => (do
            ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
            Pure.pure (ForInStep.yield PUnit.unit) : ResultPanicM (ForInStep PUnit))) :
            ResultPanicM PUnit))
          (ExceptT.bindCont fun _ => ITree.ret (Except.ok ())) = ITree.ret (Except.ok ())
        erw [hfor]; rfl
      all_goals (iintro %hf; cases hf)
    | .Enum variants dt disc sz al =>
      cases val <;> simp only [val_valid]
      case Variant d data =>
        cases hvar : variants.get d with
        | none => iintro %hf; cases hf
        | some v =>
          rcases v with ⟨vty, vtagger⟩
          have _hlt := SpecMap.get_sizeOf_lt variants d hvar
          have hrun : (env.checkValue (.Variant d data) (.Enum variants dt disc sz al)).run =
              (env.checkValue data vty).run := by
            conv => lhs; arg 1; unfold GlobalEnv.checkValue
            split
            · simp_all
            · next v' hvar' => rw [hvar] at hvar'; cases hvar'; rfl
          rw [hrun]; exact val_valid_checkValue env data vty
      all_goals (iintro %hf; cases hf)
    | .Slice _ | .TraitObject _ => simp only [val_valid]; iintro %hf; cases hf
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem tuple_fields_valid_checkTupleFields {T : Type} [Target T]
      {GF : BundledGFunctors} [BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T))
      (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)) :
      tuple_fields_valid T env vals fields ⊢@{IProp GF} ⌜(env.checkTupleFields vals fields).run = .ret (.ok ())⌝ := by
    match vals, fields with
    | [], [] => simp only [tuple_fields_valid]; iintro _; ipureintro; unfold GlobalEnv.checkTupleFields; rfl
    | [], _ :: _ | _ :: _, [] => simp only [tuple_fields_valid]; iintro %hf; cases hf
    | v :: vs, (_, fty) :: rest =>
      simp only [tuple_fields_valid]
      iintro ⟨Hv, Hrest⟩
      ihave %h1 := val_valid_checkValue env v fty $$ Hv
      ihave %h2 := tuple_fields_valid_checkTupleFields env vs rest $$ Hrest
      ipureintro
      unfold GlobalEnv.checkTupleFields
      change ITree.bind (env.checkValue v fty).run (ExceptT.bindCont fun () => _) = _
      rw [h1]; exact h2
  termination_by (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem array_elems_valid_checkArrayVals {T : Type} [Target T]
      {GF : BundledGFunctors} [BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T))
      (elem : Ty) (vals : List (Value (BasicProvenance Unit))) :
      array_elems_valid T env elem vals ⊢@{IProp GF} ⌜(env.checkArrayVals elem vals).run = .ret (.ok ())⌝ := by
    match vals with
    | [] => simp only [array_elems_valid]; iintro _; ipureintro; unfold GlobalEnv.checkArrayVals; rfl
    | v :: vs =>
      simp only [array_elems_valid]
      iintro ⟨Hv, Hrest⟩
      ihave %h1 := val_valid_checkValue env v elem $$ Hv
      ihave %h2 := array_elems_valid_checkArrayVals env elem vs $$ Hrest
      ipureintro
      unfold GlobalEnv.checkArrayVals
      change ITree.bind (env.checkValue v elem).run (ExceptT.bindCont fun () => _) = _
      rw [h1]; exact h2
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

theorem val_valid_isOk {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (val : Value (BasicProvenance Unit)) (ty : Ty) :
    val_valid T env val ty ⊢@{IProp GF}
      ⌜ResultPanicM.isOk (env.checkValue val ty) = .ret true⌝ := by
  iintro Hv
  ihave %hck := val_valid_checkValue env val ty $$ Hv
  ipureintro
  unfold ResultPanicM.isOk ResultM.isOk
  simp only [Bind.bind, ExceptT.run]
  change ITree.bind (env.checkValue val ty).run _ = _
  rw [hck]; rfl

end ValueValidityLemmas

section LayoutAndEncode

private theorem wfm_bind_isOk {α β : Type} (x : WfM α) (f : α → WfM β)
    (h : (x >>= f).isOk = true) : ∃ a, x = .ok a ∧ (f a).isOk = true := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem ty_layout?_sized_of_valid (T : Type) [Target T] (prog : Program) :
    ∀ (ty : Ty) {Prov : Type} (v : Value Prov),
      ty.Wf T prog → ValueValid T prog v ty →
      ∃ sz al, ty.layout? T = some (.Sized sz al) :=
  fun ty Prov v hwf hv => by
  match ty with
  | .Int int_ty =>
    simp only [Ty.Wf, Ty.checkWf] at hwf
    obtain ⟨_, hchk, _⟩ := wfm_bind_isOk _ _ hwf
    simp only [IntType.checkWf, ensureWfPure] at hchk
    cases hp2 : SpecInt.isPowerOfTwo int_ty.size.bytes with
    | false => rw [hp2] at hchk; simp at hchk
    | true => exact ⟨int_ty.size, min ⟨int_ty.size.bytes.toNat.log2⟩ (Target.intMaxAlign T), by
        simp [Ty.layout?, IntType.align?, Align.fromBytes, hp2]⟩
  | .Bool => exact ⟨_, _, rfl⟩
  | .Ptr _ => dsimp only [Ty.layout?]; split <;> exact ⟨_, _, rfl⟩
  | .PatternedPrim innerTy pat =>
    cases v <;> cases pat <;> simp [ValueValid] at hv
    · exact ty_layout?_sized_of_valid T prog innerTy (.Int _)
        (Ty.wf_patternedPrim T prog innerTy (.PatternedInt _) hwf) hv.1
    · exact ty_layout?_sized_of_valid T prog innerTy (.Ptr _)
        (Ty.wf_patternedPrim T prog innerTy .PatternedPtrNonNull hwf) hv.1
  | .Tuple _ _ unsized_field =>
    cases unsized_field with
    | some _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)
    | none => exact ⟨_, _, rfl⟩
  | .Array elem count =>
    obtain ⟨hcnt, _, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
    have hnn : 0 ≤ esz.bytes * count := Int.mul_nonneg (Int.natCast_nonneg _) hcnt
    have hsb : Size.fromBytes (esz.bytes * count) = some ⟨(esz.bytes * count).toNat⟩ := by
      simp [Size.fromBytes, hnn]
    exact ⟨⟨(esz.bytes * count).toNat⟩, eal, by
      have hn : ¬ (count < 0) := by omega
      simp [Ty.layout?, hn, helay, hsb]⟩
  | .Union _ _ size align => exact ⟨size, align, rfl⟩
  | .Enum _ _ _ size align => exact ⟨size, align, rfl⟩
  | .Slice _ | .TraitObject _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)
termination_by ty => sizeOf ty

theorem ty_layout_sized_of_valid (T : Type) [Target T] (prog : Program)
    (ty : Ty) {Prov : Type} (v : Value Prov)
    (hwf : ty.Wf T prog) (hv : ValueValid T prog v ty) :
    ∃ sz al, ty.layout? T = some (.Sized sz al) ∧ ty.layout T = .ret (.Sized sz al) := by
  obtain ⟨sz, al, hlay⟩ := ty_layout?_sized_of_valid T prog ty v hwf hv
  exact ⟨sz, al, hlay, Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay⟩

private theorem wf_tuple_head_size_le (head : TupleHeadLayout) :
    head.«end».raw ≤ head.headSizeAndAlign.1.raw :=
  Size.le_alignTo head.«end» head.align

def Target.WidePtrWf (T : Type) [Target T] : Prop :=
  (IntType.usizeTy T).align T = .ret (Target.ptrAlign T)

private theorem ptr_asWidePair_ret (T : Type) [Target T] (hwide : Target.WidePtrWf T)
    (ptr_ty : PtrType) (hk : ptr_ty.metaKind ≠ .None) :
    ∃ flds head, ptr_ty.asWidePair T = .ret (some (.Tuple flds head none)) ∧
      head.«end» = (Target.ptrSize T).mulNat 2 ∧ head.align = Target.ptrAlign T := by
  have hmul : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
    simp only [Size.mulM, Size.fromBytes, Size.bytes]
    have hnn : ¬ (_root_.Int.ofNat (Target.ptrSize T).raw * 2 < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]; congr 1
  have hwp_ex : ∃ res, ptr_ty.asWidePair T = .ret res := by
    have hsz_eq : (Target.ptrSize T == Target.ptrSize T) = true := by
      cases Target.ptrSize T with | mk n => exact beq_self_eq_true n
    have hal_eq : (Target.ptrAlign T == Target.ptrAlign T) = true := by
      cases Target.ptrAlign T with | mk n => exact beq_self_eq_true n
    unfold PtrType.asWidePair
    cases hmk : ptr_ty.metaKind
    · exact absurd hmk hk
    · simp only [PointerMetaKind.ty, Ty.layout, Bind.bind, Pure.pure, ITree.pure]
      change ∃ res, (ITree.bind (ITree.bind (IntType.align T (IntType.usizeTy T)) _) _) = ITree.ret res
      rw [hwide]
      simp only [LayoutStrategy.expectSize, LayoutStrategy.expectAlign, IntType.usizeTy,
        assertM, hmul, hsz_eq, hal_eq, ↓reduceIte, Pure.pure, ITree.pure, ITree.bind]
      exact ⟨_, rfl⟩
    · have hnone_eq : (PointerMetaKind.None == PointerMetaKind.None) = true := rfl
      simp only [PointerMetaKind.ty, Ty.layout, PtrType.metaKind, hnone_eq, ↓reduceIte,
        LayoutStrategy.expectSize, LayoutStrategy.expectAlign, assertM, hmul,
        hsz_eq, hal_eq, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
      exact ⟨_, rfl⟩
  rcases hwp_ex with ⟨res, hwp⟩
  rcases PtrType.asWidePair_spec T ptr_ty res hwp with ⟨_, h0⟩ | ⟨flds, head, rfl, _, hend, hal⟩
  · exact absurd h0 hk
  · exact ⟨flds, head, hwp, hend, hal⟩

private theorem encodePtr_ret_of_valid (T : Type) [Target T] (hwide : Target.WidePtrWf T)
    (prog : Program) {Prov : Type} (ptr : Pointer Prov) (ptr_ty : PtrType)
    (_hwf : (Ty.Ptr ptr_ty).Wf T prog) (hv : ValueValid T prog (.Ptr ptr) (.Ptr ptr_ty)) :
    ∃ bs, Ty.encode T (.Ptr ptr_ty) (.Ptr ptr) = .ret bs := by
  unfold ValueValid at hv
  rcases hv with ⟨hb, hmeta, _hsp⟩
  obtain ⟨bs0, _, henc0_ret, hlen0_u8⟩ := encodePtr_eq_ret T ptr.thin_pointer hb
  unfold Ty.encode
  cases hk : ptr_ty.metaKind with
  | None =>
    have hm_none : ptr.metadata.isNone = true := by
      rw [hk] at hmeta; cases hm : ptr.metadata <;> simp_all
    have hwp : ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hk]; rfl
    simp only [hwp, assertM, hm_none, ↓reduceIte, pure_bind]; rw [henc0_ret]; exact ⟨_, rfl⟩
  | ElementCount =>
    rw [hk] at hmeta
    cases hm : ptr.metadata with
    | none => rw [hm] at hmeta; exact False.elim hmeta
    | some pm =>
      cases pm with
      | VTablePointer _ => rw [hm] at hmeta; exact False.elim hmeta
      | ElementCount cnt =>
        rw [hm] at hmeta
        obtain ⟨bs1, _, henc1_ret, hlen1⟩ := encodeIntBytes_eq_ret T (IntType.usizeTy T) cnt hmeta
        obtain ⟨flds, head, hwp, hend, _⟩ := ptr_asWidePair_ret T hwide ptr_ty (by simp [hk])
        have hle_tot : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ head.headSizeAndAlign.1.raw := by
          have := wf_tuple_head_size_le head; rw [hend] at this; simp [Size.mulNat] at this; omega
        simp only [hwp, hm, PointerMetaKind.encodeAsValue, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
        change ∃ bs, ITree.bind (encodePtr T ptr.thin_pointer) _ = .ret bs
        rw [henc0_ret]; dsimp only [ITree.bind]
        have hle1 : Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 fun i b => AbstractByte.Init b
            (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).length := by
          simp [Size.ZERO, Size.bytes, SpecList.mapWithIdx, hlen0_u8, Size.bytesNat]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) hle1]
        rw [hk]; dsimp only; rw [henc1_ret]; dsimp only [Bind.bind, ITree.bind]
        have hle2 : (Target.ptrSize T).bytes.toNat +
            (bs1.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).length ≤
            ((List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).take
              Size.ZERO.bytes.toNat ++
              SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)) ++
              (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).drop
                (Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                  (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩))).length)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, SpecList.mapWithIdx, hlen0_u8, hlen1, IntType.usizeTy]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ (Target.ptrSize T).bytes (Int.natCast_nonneg _) hle2]
        exact ⟨_, rfl⟩
  | VTablePointer tn =>
    rw [hk] at hmeta
    cases hm : ptr.metadata with
    | none => rw [hm] at hmeta; exact False.elim hmeta
    | some pm =>
      cases pm with
      | ElementCount _ => rw [hm] at hmeta; exact False.elim hmeta
      | VTablePointer vptr =>
        rw [hm] at hmeta
        obtain ⟨bs1, _, henc1_ret, hlen1⟩ := encodePtr_eq_ret T vptr hmeta
        obtain ⟨flds, head, hwp, hend, _⟩ := ptr_asWidePair_ret T hwide ptr_ty (by simp [hk])
        have hle_tot : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ head.headSizeAndAlign.1.raw := by
          have := wf_tuple_head_size_le head; rw [hend] at this; simp [Size.mulNat] at this; omega
        simp only [hwp, hm, PointerMetaKind.encodeAsValue, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
        change ∃ bs, ITree.bind (encodePtr T ptr.thin_pointer) _ = .ret bs
        rw [henc0_ret]; dsimp only [ITree.bind]
        have hle1 : Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 fun i b => AbstractByte.Init b
            (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).length := by
          simp [Size.ZERO, Size.bytes, SpecList.mapWithIdx, hlen0_u8, Size.bytesNat]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) hle1]
        rw [hk]; dsimp only [ThinPointer.widen, assertM, Option.isNone_none, ↓reduceIte, Bind.bind, ITree.bind]
        rw [henc1_ret]; dsimp only [Bind.bind, ITree.bind]
        have hle2 : (Target.ptrSize T).bytes.toNat +
            (SpecList.mapWithIdx bs1 fun i b => AbstractByte.Init b
              (vptr.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            ((List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).take
              Size.ZERO.bytes.toNat ++
              SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)) ++
              (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).drop
                (Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                  (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩))).length)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, SpecList.mapWithIdx, hlen0_u8, hlen1]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ (Target.ptrSize T).bytes (Int.natCast_nonneg _) hle2]
        exact ⟨_, rfl⟩

private theorem forIn_union_encode_loop {Prov : Type} (size : Size)
    (l0 l : List ((Offset × Size) × List (AbstractByte Prov)))
    (hl : ∃ bs, bs ++ l = l0)
    (h : ∀ p ∈ l, p.1.2.bytes = SpecList.len p.2 ∧ p.1.1.bytes + p.1.2.bytes ≤ size.bytes)
    (bytes : SpecList (AbstractByte Prov)) (hlen : bytes.length = size.bytesNat) :
    ∃ res, List.forIn'.loop (m := PanicM) l0
      (fun ((offset, csize), data) _ __s => do
        assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
        let __x ← SpecList.writeSubsliceAtIndexM __s offset.bytes data
        Pure.pure (ForInStep.yield __x))
      l bytes hl = .ret res ∧ res.length = size.bytesNat := by
  induction l generalizing bytes with
  | nil => exact ⟨bytes, rfl, hlen⟩
  | cons p tl ih =>
    have hp := h p (by simp)
    have htl_mem : ∃ bs, bs ++ tl = l0 := by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [p], by simp⟩
    have ih_fn := fun b hb => ih htl_mem (fun q hq => h q (by simp [hq])) b hb
    rcases p with ⟨⟨off, csize⟩, data⟩; dsimp only at hp
    have hchk : (csize.bytes == SpecList.len data) = true := beq_iff_eq.mpr hp.1
    have hle : off.bytes.toNat + data.length ≤ bytes.length := by
      have hlen_d : data.length = csize.bytesNat := by
        have h1 := hp.1; simp only [SpecList.len, Size.bytes] at h1; exact Int.ofNat.inj h1.symm
      have hbd : off.raw + csize.raw ≤ size.raw := by
        have h2 := hp.2; simp only [Size.bytes, Int.ofNat_eq_natCast] at h2; omega
      simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast, hlen_d, hlen, Size.bytesNat]; omega
    have hw := writeSubsliceAtIndexM_eq_ret bytes data off.bytes (Int.natCast_nonneg _) hle
    have hlen_w : (bytes.take off.bytes.toNat ++ data ++ bytes.drop (off.bytes.toNat + data.length)).length =
        size.bytesNat := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    obtain ⟨res, hres, hres_len⟩ := ih_fn _ hlen_w
    refine ⟨res, ?_, hres_len⟩
    unfold List.forIn'.loop; dsimp only
    simp only [assertM, hchk, ↓reduceIte, Bind.bind, Pure.pure, ITree.pure, ITree.bind, hw]
    exact hres

private theorem tupleFieldsValid_length (T : Type) [Target T] (prog : Program)
    {Prov : Type} (vals : List (Value Prov)) (fields : List (Offset × Ty))
    (h : TupleFieldsValid T prog vals fields) : vals.length = fields.length := by
  induction fields generalizing vals with
  | nil => cases vals <;> simp_all [TupleFieldsValid]
  | cons f fs ih =>
    cases vals with
    | nil => simp [TupleFieldsValid] at h
    | cons v vs =>
      unfold TupleFieldsValid at h; simp only [List.length_cons]
      exact congrArg Nat.succ (ih vs h.2)

private theorem wf_bind_ok_local {α β : Type} (x : WfM α) (f : α → WfM β) (r : β)
    (h : (x >>= f) = Except.ok r) : ∃ a, x = Except.ok a ∧ f a = Except.ok r := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem ensureWfPure_ok_local (b : Bool) (msg : String)
    (h : ensureWfPure b msg = Except.ok ()) : b = true := by
  unfold ensureWfPure at h; cases b with | false => cases h | true => rfl

private theorem forIn_step_wfM_ok {α : Type} (step : α → WfM (ForInStep Unit))
    (hd : ∀ a u, step a ≠ .ok (.done u)) :
    ∀ (l0 l : List α) (hl : ∃ bs, bs ++ l = l0),
      List.forIn'.loop (m := WfM) l0 (fun x _ () => step x) l () hl = .ok () →
      ∀ x ∈ l, step x = .ok (.yield ())
  | _, [], _, _, _, hmem => by cases hmem
  | l0, y :: ys, hl, hrun, x, hmem => by
    unfold List.forIn'.loop at hrun; dsimp only at hrun
    cases hy : step y with
    | error _ => simp [hy, Bind.bind, Except.bind] at hrun
    | ok s =>
      cases s with
      | done u => exact False.elim (hd y u hy)
      | yield _ =>
        simp only [hy, Bind.bind, Except.bind] at hrun
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hy
        · have htl : ∃ bs, bs ++ ys = l0 := by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [y], by simp⟩
          exact forIn_step_wfM_ok step hd l0 ys htl hrun x hrest

private theorem checkEnumVariantsWf_tagger (T : Type) [Target T] (prog : Program)
    (entries : List (_root_.Int × Variant)) (dt : IntType) (size : Size) (align : Align)
    (hen : Ty.checkEnumVariantsWf T prog entries dt size align = .ok ()) :
    ∀ d0 v0, (d0, v0) ∈ entries →
      ∀ e ∈ v0.tagger.entries, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw := by
  induction entries with
  | nil => intro _ _ hm; cases hm
  | cons entry rest ih =>
    intro d0 v0 hm
    unfold Ty.checkEnumVariantsWf at hen
    obtain ⟨_, _, hr1⟩ := wf_bind_ok_local _ _ _ hen
    obtain ⟨_, hv0, hr2⟩ := wf_bind_ok_local _ _ _ hr1
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hrest
    · rcases v0 with ⟨vty0, ⟨vt_entries⟩⟩
      unfold Ty.checkVariantWf at hv0
      obtain ⟨_, _, hv1⟩ := wf_bind_ok_local _ _ _ hv0
      dsimp only at hv1
      cases hlay : vty0.layout? T with
      | none => rw [hlay] at hv1; cases hv1
      | some lay =>
        rw [hlay] at hv1
        cases lay with
        | Sized vsz val =>
          dsimp only at hv1
          obtain ⟨_, _, hv2⟩ := wf_bind_ok_local _ _ _ hv1
          obtain ⟨_, _, hv3⟩ := wf_bind_ok_local _ _ _ hv2
          let step : Offset × IntType × _root_.Int → WfM (ForInStep Unit) := fun x => do
            x.2.1.checkWf
            ensureWfPure (x.2.1.canRepresent x.2.2) "Type::Enum: invalid tagger value"
            ensureWfPure (decide (x.1 + x.2.1.size ≤ size)) "Type::Enum tagger type size too big for enum"
            Pure.pure (ForInStep.yield ())
          have hnd : ∀ a u, step a ≠ .ok (.done u) := by
            intro a u hs
            obtain ⟨_, _, h1⟩ := wf_bind_ok_local _ _ _ hs
            obtain ⟨_, _, h2⟩ := wf_bind_ok_local _ _ _ h1
            obtain ⟨_, _, h3⟩ := wf_bind_ok_local _ _ _ h2
            cases h3
          obtain ⟨_, hfor, _⟩ := wf_bind_ok_local _ _ _ hv3
          have hloop : List.forIn'.loop (m := WfM) vt_entries (fun x _ () => step x)
              vt_entries () ⟨[], rfl⟩ = .ok () := hfor
          intro e he
          have hbe := forIn_step_wfM_ok step hnd vt_entries vt_entries ⟨[], rfl⟩ hloop e he
          obtain ⟨_, _, hb1⟩ := wf_bind_ok_local _ _ _ hbe
          obtain ⟨_, hb2, hb3⟩ := wf_bind_ok_local _ _ _ hb1
          obtain ⟨_, hb4, _⟩ := wf_bind_ok_local _ _ _ hb3
          exact ⟨ensureWfPure_ok_local _ _ hb2, of_decide_eq_true (ensureWfPure_ok_local _ _ hb4)⟩
        | _ => cases hv1
    · exact ih hr2 d0 v0 hrest

private theorem wf_enum_tagger (T : Type) [Target T] (prog : Program)
    (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (d : _root_.Int) (vty : Ty) (vtagger : SpecMap Offset (IntType × _root_.Int))
    (hget : variants.get d = some ⟨vty, vtagger⟩) :
    ∀ e ∈ vtagger.entries, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw := by
  have hwf' : Ty.checkWf T prog (.Enum variants dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum variants dt disc size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, hrest1⟩ := wf_bind_ok_local _ _ _ hwf'
  obtain ⟨_, hen, _⟩ := wf_bind_ok_local _ _ _ hrest1
  unfold SpecMap.get at hget
  cases hf : variants.entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget
    have hmem_p := checkEnumVariantsWf_tagger T prog variants.entries dt size align hen p.1 p.2
      (List.mem_of_find?_eq_some hf)
    injection hget with hp; rw [hp] at hmem_p; exact hmem_p

private theorem list_mem_zip_swap {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (h : (a, b) ∈ xs.zip ys) : (b, a) ∈ ys.zip xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons _ _ ih =>
    cases ys with | nil => simp at h | cons _ _ =>
      simp only [List.zip_cons_cons, List.mem_cons] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | hrest; exact Or.inl rfl; exact Or.inr (ih hrest)

private theorem forIn_enum_encode_loop (T : Type) [Target T] {Prov : Type} (size : Size)
    (l0 l : List (Offset × IntType × _root_.Int)) (hl : ∃ bs, bs ++ l = l0)
    (h : ∀ e ∈ l, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw)
    (bytes : SpecList (AbstractByte Prov)) (hlen : bytes.length = size.bytesNat) :
    ∃ res, StateT.run
      (List.forIn'.loop (m := StateT (SpecList (AbstractByte Prov)) PanicM) l0
        (fun a _ () =>
          StateT.bind (StateT.lift (encodeIntBytes T a.2.1 (Prov := Prov) a.2.2)) fun bytes =>
            StateT.bind (StateT.bind (StateT.get : StateT (SpecList (AbstractByte Prov)) PanicM _) fun cur =>
                StateT.bind (StateT.lift (SpecList.writeSubsliceAtIndexM cur a.1.bytes bytes)) fun next =>
                  StateT.set next)
              fun _ => StateT.pure (ForInStep.yield ()))
        l () hl) bytes = .ret ((), res) ∧ res.length = size.bytesNat := by
  induction l generalizing bytes with
  | nil => exact ⟨bytes, rfl, hlen⟩
  | cons e tl ih =>
    have he := h e (by simp)
    have htl_mem : ∃ bs, bs ++ tl = l0 := by rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [e], by simp⟩
    rcases e with ⟨off, ity, val⟩; dsimp only at he
    obtain ⟨bs_u8, _, henc_int, hlen_u8⟩ := encodeIntBytes_eq_ret T ity val (Prov := Prov) he.1
    let value_bytes : SpecList (AbstractByte Prov) := bs_u8.map (fun b => .Init b none)
    have hlen_vb : value_bytes.length = ity.size.bytesNat := by simp only [value_bytes, List.length_map, hlen_u8]
    have hle : off.bytes.toNat + value_bytes.length ≤ bytes.length := by
      simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast, hlen_vb, hlen, Size.bytesNat]; exact he.2
    have hw := writeSubsliceAtIndexM_eq_ret bytes value_bytes off.bytes (Int.natCast_nonneg _) hle
    have hlen_w : (bytes.take off.bytes.toNat ++ value_bytes ++ bytes.drop (off.bytes.toNat + value_bytes.length)).length =
        size.bytesNat := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    obtain ⟨res, hres, hres_len⟩ := ih htl_mem (fun q hq => h q (by simp [hq])) _ hlen_w
    refine ⟨res, ?_, hres_len⟩
    unfold List.forIn'.loop
    simp only [StateT.run, StateT.bind, StateT.pure, StateT.lift, Bind.bind, Pure.pure]
    rw [henc_int]; dsimp only [ITree.bind, ITree.pure, Pure.pure, StateT.get, StateT.set]
    rw [hw]; dsimp only [ITree.bind, ITree.pure, Pure.pure]; exact hres

private theorem ty_encode_union_ret (T : Type) [Target T] (prog : Program)
    {Prov : Type} (flds : Fields) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (chunk_data : List (List (AbstractByte Prov)))
    (hwf : (Ty.Union flds chunks size align).Wf T prog)
    (hv : ValueValid T prog (.Union chunk_data) (.Union flds chunks size align)) :
    ∃ bs, Ty.encode T (.Union flds chunks size align) (.Union chunk_data) = .ret bs := by
  unfold ValueValid at hv
  rcases hv with ⟨hlen, hchunks⟩
  obtain ⟨hbounds, _⟩ := Ty.wf_union T prog flds chunks size align hwf
  have hzip : ∀ p ∈ chunks.zip chunk_data,
      p.1.2.bytes = SpecList.len p.2 ∧ p.1.1.bytes + p.1.2.bytes ≤ size.bytes := by
    intro ⟨c, d⟩ hp
    have hb := hbounds c (List.of_mem_zip hp).1
    exact ⟨(hchunks (d, c) (list_mem_zip_swap hp)).symm, by
      simp only [Size.bytes, Int.ofNat_eq_natCast] at hb ⊢; omega⟩
  obtain ⟨res, hloop, _⟩ := forIn_union_encode_loop (Prov := Prov) size (chunks.zip chunk_data)
    (chunks.zip chunk_data) ⟨[], rfl⟩ hzip (List.replicate size.bytesNat .Uninit) (by simp [Size.bytesNat])
  have hlen_b : (SpecList.len chunk_data == SpecList.len chunks) = true := by simp [SpecList.len, hlen]
  refine ⟨res, ?_⟩
  unfold Ty.encode; dsimp only
  have hck : assertM (SpecList.len chunk_data == SpecList.len chunks)
      "encode of Type::Union: chunk count mismatch" = (Pure.pure () : PanicM Unit) := by
    simp [assertM, hlen_b]
  rw [hck]
  change ITree.bind (ITree.ret ()) (fun _ => ITree.bind (forIn (chunks.zip chunk_data) _ _) _) = _
  dsimp only [ITree.bind]
  change ITree.bind (List.forIn'.loop (m := PanicM) (chunks.zip chunk_data) _ (chunks.zip chunk_data) _ ⟨[], rfl⟩) _ = _
  erw [hloop]; rfl

mutual
  theorem ty_encode_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T)
      (prog : Program) {Prov : Type} (ty : Ty) (v : Value Prov)
      (hwf : ty.Wf T prog) (hv : ValueValid T prog v ty) :
      ∃ bs, ty.encode T v = .ret bs := by
    match ty with
    | .Bool => cases v <;> unfold ValueValid at hv <;> first | (unfold Ty.encode; exact ⟨_, rfl⟩) | exact False.elim hv
    | .Int int_ty =>
      cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
      rename_i i; obtain ⟨_, _, henc, _⟩ := encodeIntBytes_eq_ret T int_ty i hv; unfold Ty.encode; exact ⟨_, henc⟩
    | .Ptr ptr_ty =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      exact encodePtr_ret_of_valid T hwide prog _ ptr_ty hwf hv
    | .PatternedPrim innerTy pat =>
      unfold Ty.encode; cases v <;> cases pat <;> simp [ValueValid] at hv
      · exact ty_encode_exists T hwide prog innerTy (.Int _) (Ty.wf_patternedPrim T prog innerTy (.PatternedInt _) hwf) hv.1
      · exact ty_encode_exists T hwide prog innerTy (.Ptr _) (Ty.wf_patternedPrim T prog innerTy .PatternedPtrNonNull hwf) hv.1
    | .Tuple sized_fields head unsized_field =>
      cases unsized_field
      · cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
        rename_i vals
        have hlen : (SpecList.len vals == SpecList.len sized_fields) = true :=
          beq_iff_eq.mpr (by simp [SpecList.len, tupleFieldsValid_length T prog vals sized_fields hv])
        obtain ⟨hf_all, _⟩ := Ty.wf_tuple_none T prog sized_fields head hwf
        obtain ⟨bs, hbs⟩ := encodeTupleFields_exists T hwide prog sized_fields vals
          (List.replicate head.headSizeAndAlign.1.bytesNat .Uninit)
          (fun f hf => (hf_all f hf).1) (fun f hf => let ⟨sz, al, hl, _⟩ := (hf_all f hf).2; ⟨sz, al, hl⟩)
          (fun f hf sz al hl => by
            rcases (hf_all f hf).2 with ⟨sz', al', hl', hbd⟩
            rw [hl] at hl'; cases hl'; simp only [List.length_replicate, Size.bytesNat]
            exact Nat.le_trans hbd (wf_tuple_head_size_le head)) hv
        unfold Ty.encode; simp only [Option.isNone_none, assertM, hlen, ↓reduceIte, pure_bind]; exact ⟨bs, hbs⟩
      · cases v <;> unfold ValueValid at hv <;> exact False.elim hv
    | .Array elem count =>
      cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
      rename_i vals; rcases hv with ⟨hlen, hvals⟩
      obtain ⟨hcnt, hwelem, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
      obtain ⟨bs, hbs⟩ := encodeArrayElems_exists T hwide prog elem esz eal vals hwelem helay hvals
      unfold Ty.encode; rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) helay]
      simp only [assertM, beq_iff_eq.mpr hlen, ↓reduceIte, LayoutStrategy.expectSize, Pure.pure, Bind.bind,
        ITree.pure, ITree.bind]
      exact ⟨bs, hbs⟩
    | .Union flds chunks size align =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      exact ty_encode_union_ret T prog flds chunks size align _ hwf hv
    | .Enum variants dt disc size align =>
      cases v <;> unfold ValueValid at hv <;> try exact False.elim hv
      rename_i discriminant data; dsimp only at hv
      cases hvar : variants.get discriminant with
      | none => rw [hvar] at hv; exact False.elim hv
      | some var =>
        rcases var with ⟨vty, vtagger⟩; rw [hvar] at hv
        have _hlt_ty : sizeOf vty < sizeOf (Ty.Enum variants dt disc size align) := by
          have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
          simp only [Variant.mk.sizeOf_spec, Ty.Enum.sizeOf_spec] at _hlt ⊢; omega
        obtain ⟨hvwf, val_al, hvlay⟩ := Ty.wf_enum T prog variants dt disc size align hwf discriminant ⟨vty, vtagger⟩ hvar
        obtain ⟨bytes0, hbytes0⟩ := ty_encode_exists T hwide prog vty data hvwf hv
        have hlen0 := Ty.encode_length prog vty data bytes0 size val_al hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr hbytes0)
        have htag := wf_enum_tagger T prog variants dt disc size align hwf discriminant vty vtagger hvar
        obtain ⟨res, hloop, _⟩ := forIn_enum_encode_loop T (Prov := Prov) size vtagger.entries vtagger.entries ⟨[], rfl⟩ htag bytes0 hlen0
        refine ⟨res, ?_⟩
        unfold Ty.encode
        split
        · rename_i heq_v; injection heq_v with hd hd2; subst hd hd2
          split
          · rename_i hnone; rw [hvar] at hnone; cases hnone
          · rename_i vty' vtagger' hvar'; rw [hvar] at hvar'; cases hvar'; rw [hbytes0]
            dsimp only [ITree.bind]; unfold encodeDiscriminant
            simp only [StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, forIn]
            change ITree.bind (ITree.bind (StateT.run (List.forIn'.loop (m := StateT (SpecList (AbstractByte Prov)) PanicM)
              vtagger.entries _ vtagger.entries () ⟨[], rfl⟩) bytes0) _) _ = _; erw [hloop]; rfl
        · rename_i habs; exact False.elim (habs _ _ rfl)
    | .Slice _ | .TraitObject _ => cases v <;> unfold ValueValid at hv <;> exact False.elim hv
  termination_by (sizeOf ty, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; first | exact _hlt_ty | (simp_wf; omega)) | (apply Prod.Lex.right; simp_wf; omega)

  theorem encodeTupleFields_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T)
      (prog : Program) {Prov : Type} (fields : List (Offset × Ty)) (vals : List (Value Prov))
      (bytes : SpecList (AbstractByte Prov))
      (hfwf : ∀ f ∈ fields, f.2.Wf T prog) (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
      (hbounds : ∀ f ∈ fields, ∀ sz al, f.2.layout? T = some (.Sized sz al) → f.1.raw + sz.raw ≤ bytes.length)
      (hval : TupleFieldsValid T prog vals fields) :
      ∃ res, Ty.encodeTupleFields T fields vals bytes = .ret res := by
    match fields, vals with
    | [], [] => unfold Ty.encodeTupleFields; exact ⟨bytes, rfl⟩
    | [], _ :: _ | _ :: _, [] => unfold TupleFieldsValid at hval; exact False.elim hval
    | (off, fty) :: fs, v :: vs =>
      unfold TupleFieldsValid at hval
      have hwf0 := hfwf (off, fty) (by simp); obtain ⟨fsz, fal, hlay0⟩ := hflay (off, fty) (by simp)
      obtain ⟨enc, henc⟩ := ty_encode_exists T hwide prog fty v hwf0 hval.1
      have helen := Ty.encode_length prog fty v enc fsz fal hwf0 hlay0 ((runPanic_eq_ok_iff _ _).mpr henc)
      have hbd0 := hbounds (off, fty) (by simp) fsz fal hlay0
      have hle : off.bytes.toNat + enc.length ≤ bytes.length := by
        simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast, helen] at hbd0 ⊢; omega
      have hw := writeSubsliceAtIndexM_eq_ret bytes enc off.bytes (Int.natCast_nonneg _) hle
      have hlen_w : (bytes.take off.bytes.toNat ++ enc ++ bytes.drop (off.bytes.toNat + enc.length)).length = bytes.length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      obtain ⟨res, hres⟩ := encodeTupleFields_exists T hwide prog fs vs _ (fun q hq => hfwf q (by simp [hq]))
        (fun q hq => hflay q (by simp [hq])) (fun q hq sz al hl => by rw [hlen_w]; exact hbounds q (by simp [hq]) sz al hl) hval.2
      refine ⟨res, ?_⟩; unfold Ty.encodeTupleFields; simp only [henc, hw, Bind.bind, ITree.bind]; exact hres
  termination_by (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem encodeArrayElems_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T)
      (prog : Program) {Prov : Type} (elem : Ty) (elem_size : Size) (elem_align : Align) (vals : List (Value Prov))
      (hwf : elem.Wf T prog) (helay : elem.layout? T = some (.Sized elem_size elem_align))
      (hval : ArrayElemsValid T prog elem vals) :
      ∃ res, Ty.encodeArrayElems T elem elem_size vals = .ret res := by
    match vals with
    | [] => unfold Ty.encodeArrayElems; exact ⟨[], rfl⟩
    | v :: vs =>
      unfold ArrayElemsValid at hval
      obtain ⟨enc, henc⟩ := ty_encode_exists T hwide prog elem v hwf hval.1
      have helen := Ty.encode_length prog elem v enc elem_size elem_align hwf helay ((runPanic_eq_ok_iff _ _).mpr henc)
      have hlen_b : (enc.len == elem_size.bytes) = true := by simp [SpecList.len, Size.bytes, helen]
      obtain ⟨rest, hrest⟩ := encodeArrayElems_exists T hwide prog elem elem_size elem_align vs hwf helay hval.2
      refine ⟨enc ++ rest, ?_⟩; unfold Ty.encodeArrayElems
      simp only [henc, assertM, hlen_b, ↓reduceIte, hrest, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

end LayoutAndEncode

end MiniRust.Iris

namespace MiniRust

mutual
  /-- Computable check that values of type `ty` contain no safe pointers (making `checkValueDerefLang` memory-free). -/
  def Ty.hasNoSafePtrs : Ty → _root_.Bool
    | .Int _ | .Bool | .Union _ _ _ _ => true
    | .Ptr ptr_ty => ptr_ty.safePointee.isNone
    | .PatternedPrim innerTy _ => innerTy.hasNoSafePtrs
    | .Tuple sized_fields _ none => Ty.hasNoSafePtrsFields sized_fields
    | .Tuple _ _ (some _) => false
    | .Array elem _ => elem.hasNoSafePtrs
    | .Enum ⟨entries⟩ _ _ _ _ => Ty.hasNoSafePtrsVariants entries
    | .Slice _ | .TraitObject _ => false
  termination_by ty => (sizeOf ty, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def Ty.hasNoSafePtrsFields : List (Offset × Ty) → _root_.Bool
    | [] => true
    | (_, fty) :: rest => fty.hasNoSafePtrs && Ty.hasNoSafePtrsFields rest
  termination_by fields => (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def Ty.hasNoSafePtrsVariants : List (_root_.Int × Variant) → _root_.Bool
    | [] => true
    | (_, ⟨vty, _⟩) :: rest => vty.hasNoSafePtrs && Ty.hasNoSafePtrsVariants rest
  termination_by vars => (sizeOf vars, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

end MiniRust

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

section DerefCheckWP

private theorem hasNoSafePtrsVariants_get {variants : SpecMap _root_.Int Variant} {d : _root_.Int}
    {v : Variant} (h : variants.get d = some v) (hall : Ty.hasNoSafePtrsVariants variants.entries = true) :
    v.ty.hasNoSafePtrs = true := by
  cases variants with | mk entries =>
  have hall_mem : ∀ p ∈ entries, p.2.ty.hasNoSafePtrs = true := by
    intro p hp
    clear h; revert hall
    induction entries with
    | nil => cases hp
    | cons hd tl ih =>
      rcases hd with ⟨k, ⟨vty, vtag⟩⟩
      intro hall
      simp only [Ty.hasNoSafePtrsVariants, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hall.1
      · exact ih htl hall.2
  simp only [SpecMap.get] at h
  cases hfind : entries.find? (fun x => compare x.1 d == Ordering.eq) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h; cases h
    exact hall_mem p (List.mem_of_find?_eq_some hfind)

/-- Fractional or persistent allocation liveness witnessing in-bounds pointer offset / dereferenceability (NO byte ownership needed). -/
def ptr_inbounds_alive (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (offset : Int) (dq : DFrac) : IProp GF :=
  if offset = 0 then iprop(emp)
  else
    let beginAddr := if offset > 0 then ptr.addr else ptr.addr + offset
    let lenBytes := offset.natAbs
    iprop(∃ id kind base_addr alloc_sz alloc_al,
      ⌜ptr.provenance = some (id, ()) ∧
        0 ≤ beginAddr - base_addr ∧
        (beginAddr - base_addr) + (lenBytes : Int) ≤ alloc_sz.bytes⌝ ∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_alive (T := T) id kind alloc_sz dq)

theorem iwp_checkPtrDerefLang_nonSafe {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType)
    (hsp : ptr_ty.safePointee = none) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkPtrDerefLang ptr ptr_ty).run
        (fun () => emp) := by
  unfold GlobalEnv.checkPtrDerefLang; rw [hsp]; exact fupd_intro

theorem iwp_checkPtrDerefLang_zst {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout ptr.metadata = .ret size)
    (hz : size.isZero = true) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkPtrDerefLang ptr ptr_ty).run
        (fun () => emp) := by
  iintro _
  unfold GlobalEnv.checkPtrDerefLang; rw [hsp]; dsimp only
  have h1 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure size := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz]; rfl
  rw [h1, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (triggerMem (.isDereferenceable ptr.thin_pointer size)))
  iapply (iwp_lang_triggerMem H_conc NoErrPost (.isDereferenceable ptr.thin_pointer size))
  dsimp only [basicMem_iHandler, basicMem_handle]
  ileft; isplit; · ipureintro; exact hz
  dsimp only [ensureElseUb]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro; itrivial

theorem iwp_checkPtrDerefLang_alive {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (dq : DFrac)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout ptr.metadata = .ret size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hge : 0 ≤ ptr.thin_pointer.addr - base_addr)
    (hle : (ptr.thin_pointer.addr - base_addr) + size.bytes ≤ alloc_sz.bytes) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_alive (T := T) id kind alloc_sz dq ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkPtrDerefLang ptr ptr_ty).run
        (fun () => alloc_alive (T := T) id kind alloc_sz dq) := by
  iintro ⟨Hinfo, Halive⟩
  unfold GlobalEnv.checkPtrDerefLang; rw [hsp]; dsimp only
  have h1 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure size := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz]; rfl
  rw [h1, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (triggerMem (.isDereferenceable ptr.thin_pointer size)))
  iapply (iwp_lang_triggerMem H_conc NoErrPost (.isDereferenceable ptr.thin_pointer size))
  dsimp only [basicMem_iHandler, basicMem_handle]
  by_cases hz : size.isZero = true
  · ileft; isplitr [Halive]; · ipureintro; exact hz
    dsimp only [ensureElseUb]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
    imodintro; iexact Halive
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    iright; iright; isplit; · ipureintro; exact hnz
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
    isplit; · ipureintro; exact hprov
    isplitl [Hinfo]; · iexact Hinfo
    ileft; iexists dq
    isplit; · ipureintro; exact ⟨hge, hle⟩
    isplitl [Halive]; · iexact Halive
    iintro Halive'
    dsimp only [ensureElseUb]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
    imodintro; iexact Halive'

theorem iwp_checkValueDerefLang_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (i : Int) (int_ty : IntType) (D : IProp GF) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Int i) (.Int int_ty)).run (fun () => D) := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro; iexact HD

theorem iwp_checkValueDerefLang_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (b : Bool) (D : IProp GF) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Bool b) .Bool).run (fun () => D) := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro; iexact HD

theorem iwp_checkValueDerefLang_union {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (data : SpecList (SpecList (AbstractByte (BasicProvenance Unit))))
    (flds : SpecList (Offset × Ty)) (chunks : SpecList (Offset × Size)) (sz : Size) (al : Align) (D : IProp GF) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Union data) (.Union flds chunks sz al)).run (fun () => D) := by
  iintro HD
  unfold GlobalEnv.checkValueDerefLang
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro; iexact HD

theorem iwp_checkValueDerefLang_ptr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkPtrDerefLang ptr ptr_ty).run Φ) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Ptr ptr) (.Ptr ptr_ty)).run Φ := by
  unfold GlobalEnv.checkValueDerefLang; exact h

theorem iwp_checkValueDerefLang_patterned {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) (innerTy : Ty) (pat : PrimPattern)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkValueDerefLang val innerTy).run Φ) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang val (.PatternedPrim innerTy pat)).run Φ := by
  have hrun : (env.checkValueDerefLang val (.PatternedPrim innerTy pat)).run =
      (env.checkValueDerefLang val innerTy).run := by
    cases val <;> (conv => lhs; arg 1; unfold GlobalEnv.checkValueDerefLang) <;> rfl
  rw [hrun]; exact h

theorem iwp_checkValueDerefLang_tuple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (vals : SpecList (Value (BasicProvenance Unit)))
    (sized_fields : SpecList (Offset × Ty)) (layout : TupleHeadLayout)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkTupleFieldsDerefLang vals sized_fields).run Φ) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Tuple vals) (.Tuple sized_fields layout none)).run Φ := by
  unfold GlobalEnv.checkValueDerefLang; exact h

theorem iwp_checkTupleFieldsDerefLang_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (D : IProp GF) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkTupleFieldsDerefLang [] []).run (fun () => D) := by
  iintro HD; unfold GlobalEnv.checkTupleFieldsDerefLang
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro; iexact HD

theorem iwp_checkTupleFieldsDerefLang_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit)) (vs : List (Value (BasicProvenance Unit)))
    (off : Offset) (fty : Ty) (rest : List (Offset × Ty)) (D D' D'' : IProp GF)
    (h1 : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v fty).run (fun () => D'))
    (h2 : D' ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkTupleFieldsDerefLang vs rest).run (fun () => D'')) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkTupleFieldsDerefLang (v :: vs) ((off, fty) :: rest)).run (fun () => D'') := by
  iintro HD; unfold GlobalEnv.checkTupleFieldsDerefLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := h1 $$ HD; iapply iwp_itree_mono $$ H1; intro (); exact h2

theorem iwp_checkValueDerefLang_array {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (vals : SpecList (Value (BasicProvenance Unit))) (elem : Ty) (count : Int)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkArrayValsDerefLang elem vals).run Φ) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Tuple vals) (.Array elem count)).run Φ := by
  unfold GlobalEnv.checkValueDerefLang; exact h

theorem iwp_checkArrayValsDerefLang_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (elem : Ty) (D : IProp GF) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkArrayValsDerefLang elem []).run (fun () => D) := by
  iintro HD; unfold GlobalEnv.checkArrayValsDerefLang
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro; iexact HD

theorem iwp_checkArrayValsDerefLang_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (elem : Ty) (v : Value (BasicProvenance Unit))
    (vs : List (Value (BasicProvenance Unit))) (D D' D'' : IProp GF)
    (h1 : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v elem).run (fun () => D'))
    (h2 : D' ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkArrayValsDerefLang elem vs).run (fun () => D'')) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkArrayValsDerefLang elem (v :: vs)).run (fun () => D'') := by
  iintro HD; unfold GlobalEnv.checkArrayValsDerefLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := h1 $$ HD; iapply iwp_itree_mono $$ H1; intro (); exact h2

theorem iwp_checkValueDerefLang_enum {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator) (sz : Size) (al : Align)
    (vty : Ty) (vtagger : SpecMap Offset (IntType × Int)) (D : IProp GF) (Φ : Unit → IProp GF)
    (hvar : variants.get d = some ⟨vty, vtagger⟩)
    (h : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkValueDerefLang data vty).run Φ) :
    D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (env.checkValueDerefLang (.Variant d data) (.Enum variants dt disc sz al)).run Φ := by
  have hrun : (env.checkValueDerefLang (.Variant d data) (.Enum variants dt disc sz al)).run =
      (env.checkValueDerefLang data vty).run := by
    conv => lhs; arg 1; unfold GlobalEnv.checkValueDerefLang
    split
    · simp_all
    · next v' hvar' => rw [hvar] at hvar'; cases hvar'; rfl
  rw [hrun]; exact h

mutual
  theorem iwp_checkValueDerefLang_of_noSafePtrs {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
      (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      (TermPost : TerminationInfo → IProp GF)
      {LeakPost : IProp GF}
      (env : GlobalEnv (BasicMem T))
      (val : Value (BasicProvenance Unit)) (ty : Ty)
      (hno : ty.hasNoSafePtrs = true) :
      val_valid T env val ty ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkValueDerefLang val ty).run (fun () => emp) := by
    match ty with
    | .Int int_ty =>
      cases val <;> simp only [val_valid]
      case Int i =>
        iintro _; iapply (iwp_checkValueDerefLang_int H_conc TermPost env i int_ty iprop(emp)); itrivial
      all_goals (iintro %hf; cases hf)
    | .Bool =>
      cases val <;> simp only [val_valid]
      case Bool b =>
        iintro _; iapply (iwp_checkValueDerefLang_bool H_conc TermPost env b iprop(emp)); itrivial
      all_goals (iintro %hf; cases hf)
    | .Union fields chunks sz al =>
      cases val <;> simp only [val_valid]
      case Union chunk_data =>
        iintro _; iapply (iwp_checkValueDerefLang_union H_conc TermPost env chunk_data fields chunks sz al iprop(emp)); itrivial
      all_goals (iintro %hf; cases hf)
    | .Ptr ptr_ty =>
      cases val <;> simp only [val_valid]
      case Ptr ptr =>
        simp only [Ty.hasNoSafePtrs, Option.isNone_iff_eq_none] at hno
        iintro _
        iapply (iwp_checkValueDerefLang_ptr H_conc TermPost env ptr ptr_ty iprop(emp) (fun () => iprop(emp))
          (iwp_checkPtrDerefLang_nonSafe H_conc TermPost env ptr ptr_ty hno))
        itrivial
      all_goals (iintro %hf; cases hf)
    | .PatternedPrim innerTy pat =>
      conv => lhs; unfold val_valid
      iintro ⟨Hv, _⟩
      simp only [Ty.hasNoSafePtrs] at hno
      iapply (iwp_checkValueDerefLang_patterned H_conc TermPost env val innerTy pat _ _
        (iwp_checkValueDerefLang_of_noSafePtrs H_conc TermPost env val innerTy hno))
      iexact Hv
    | .Tuple sized_fields layout none =>
      cases val <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨_, Hfs⟩
        simp only [Ty.hasNoSafePtrs] at hno
        iapply (iwp_checkValueDerefLang_tuple H_conc TermPost env vals sized_fields layout _ _
          (iwp_checkTupleFieldsDerefLang_of_noSafePtrs H_conc TermPost env vals sized_fields hno))
        iexact Hfs
      all_goals (iintro %hf; cases hf)
    | .Tuple _ _ (some _) | .Slice _ | .TraitObject _ =>
      simp only [Ty.hasNoSafePtrs] at hno; cases hno
    | .Array elem count =>
      cases val <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨_, Hes⟩
        simp only [Ty.hasNoSafePtrs] at hno
        iapply (iwp_checkValueDerefLang_array H_conc TermPost env vals elem count _ _
          (iwp_checkArrayValsDerefLang_of_noSafePtrs H_conc TermPost env elem vals hno))
        iexact Hes
      all_goals (iintro %hf; cases hf)
    | .Enum variants dt disc sz al =>
      cases val <;> simp only [val_valid]
      case Variant d data =>
        cases hvar : variants.get d with
        | none => iintro %hf; cases hf
        | some var =>
          rcases var with ⟨vty, vtagger⟩
          have _hlt : sizeOf vty < sizeOf variants := by
            have h0 := SpecMap.get_sizeOf_lt variants d hvar
            simp only [Variant.mk.sizeOf_spec] at h0; omega
          unfold Ty.hasNoSafePtrs at hno
          have hvty : vty.hasNoSafePtrs = true := hasNoSafePtrsVariants_get hvar hno
          exact iwp_checkValueDerefLang_enum H_conc TermPost env d data variants dt disc sz al vty vtagger _ _ hvar
            (iwp_checkValueDerefLang_of_noSafePtrs H_conc TermPost env data vty hvty)
      all_goals (iintro %hf; cases hf)
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem iwp_checkTupleFieldsDerefLang_of_noSafePtrs {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
      (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      (TermPost : TerminationInfo → IProp GF)
      {LeakPost : IProp GF}
      (env : GlobalEnv (BasicMem T))
      (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty))
      (hno : Ty.hasNoSafePtrsFields fields = true) :
      tuple_fields_valid T env vals fields ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkTupleFieldsDerefLang vals fields).run (fun () => emp) := by
    match vals, fields with
    | [], [] =>
      iintro _; iapply (iwp_checkTupleFieldsDerefLang_nil H_conc TermPost env iprop(emp)); itrivial
    | [], _ :: _ | _ :: _, [] => simp only [tuple_fields_valid]; iintro %hf; cases hf
    | v :: vs, (off, fty) :: rest =>
      simp only [tuple_fields_valid]
      simp only [Ty.hasNoSafePtrsFields, Bool.and_eq_true] at hno
      iintro ⟨Hv, Hrest⟩
      iapply (iwp_checkTupleFieldsDerefLang_cons H_conc TermPost env v vs off fty rest
        (iprop(val_valid T env v fty ∗ tuple_fields_valid T env vs rest))
        (tuple_fields_valid T env vs rest) iprop(emp)
        (by
          iintro ⟨Hv', Hrest'⟩
          ihave H1 := iwp_checkValueDerefLang_of_noSafePtrs H_conc NoErrPost env v fty hno.1 $$ Hv'
          ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
            (tuple_fields_valid T env vs rest) $$ Hrest' H1
          iapply iwp_itree_mono $$ Hw
          intro (); iintro ⟨_, Hr⟩; iexact Hr)
        (iwp_checkTupleFieldsDerefLang_of_noSafePtrs H_conc TermPost env vs rest hno.2))
      isplitl [Hv]; · iexact Hv
      · iexact Hrest
  termination_by (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem iwp_checkArrayValsDerefLang_of_noSafePtrs {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
      (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      (TermPost : TerminationInfo → IProp GF)
      {LeakPost : IProp GF}
      (env : GlobalEnv (BasicMem T))
      (elem : Ty) (vals : List (Value (BasicProvenance Unit)))
      (hno : elem.hasNoSafePtrs = true) :
      array_elems_valid T env elem vals ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.checkArrayValsDerefLang elem vals).run (fun () => emp) := by
    match vals with
    | [] =>
      iintro _; iapply (iwp_checkArrayValsDerefLang_nil H_conc TermPost env elem iprop(emp)); itrivial
    | v :: vs =>
      simp only [array_elems_valid]
      iintro ⟨Hv, Hrest⟩
      iapply (iwp_checkArrayValsDerefLang_cons H_conc TermPost env elem v vs
        (iprop(val_valid T env v elem ∗ array_elems_valid T env elem vs))
        (array_elems_valid T env elem vs) iprop(emp)
        (by
          iintro ⟨Hv', Hrest'⟩
          ihave H1 := iwp_checkValueDerefLang_of_noSafePtrs H_conc NoErrPost env v elem hno $$ Hv'
          ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
            (array_elems_valid T env elem vs) $$ Hrest' H1
          iapply iwp_itree_mono $$ Hw
          intro (); iintro ⟨_, Hr⟩; iexact Hr)
        (iwp_checkArrayValsDerefLang_of_noSafePtrs H_conc TermPost env elem vs hno))
      isplitl [Hv]; · iexact Hv
      · iexact Hrest
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

end DerefCheckWP

section PlacePointsToWP

private instance instLawfulBEqBasicProv : LawfulBEq (BasicProvenance Unit) where
  rfl {a} := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    change (x == x) && true = true; simp
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨xa⟩, ⟨⟩⟩; rcases b with ⟨⟨xb⟩, ⟨⟩⟩
    have heq : ((xa == xb) && true) = true := h
    simp only [Bool.and_true, beq_iff_eq] at heq; cases heq; rfl

private theorem beq_eq_of_lawful {α : Type} (b1 b2 : BEq α)
    (h1 : @LawfulBEq α b1) (h2 : @LawfulBEq α b2) : b1 = b2 := by
  cases b1 with | mk f1 => cases b2 with | mk f2 =>
  congr 1; funext a b; apply Bool.eq_iff_iff.mpr
  exact (@beq_iff_eq α ⟨f1⟩ h1 a b).trans (@beq_iff_eq α ⟨f2⟩ h2 a b).symm

theorem place_pts_to_uninit (T : Type) [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩
  iexists bs; iexact Hraw

private theorem place_pts_raw_unfold (T : Type) [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      iprop(∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ size, ∃ align,
        ⌜p.aligned = true ∧
          p.ptr.thin_pointer.provenance = some (id, ()) ∧
          off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
          ty.layout? T = some (.Sized size align) ∧
          ty.layout T = .ret (.Sized size align) ∧
          align.isAligned p.ptr.thin_pointer.addr = true ∧
          bs.length = size.bytesNat⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off dq bs) := by
  unfold place_pts_raw; exact .rfl

private def typedLoadCont {T : Type} [Target T]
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

private theorem typedLoadLang_eq_of_layout {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (size : Size) (align : Align) (hlay : ty.layout T = .ret (.Sized size align)) :
    env.typedLoadLang ptr ty Align.ONE .None =
      (triggerMem (.load ptr size Align.ONE .None) >>= typedLoadCont env ty) := by
  unfold GlobalEnv.typedLoadLang typedLoadCont
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) ty) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized size align) "the callers ensure `ty` is sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  rw [h1, pure_bind, h2, pure_bind]
  congr 1; funext bytes; congr 1
  · have hbeq : @instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _) =
        (inferInstance : BEq (BasicProvenance Unit)) :=
      beq_eq_of_lawful _ _ inferInstance instLawfulBEqBasicProv
    simp only [Memory.T, Memory.Provenance] at *
    rw [hbeq]
  · funext opt; cases opt <;> rfl

private theorem typedLoadCont_decode_some_run_eq {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ty : Ty)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit))
    (hdec : OptionT.run (Ty.decode T ty bs) = .ret (some v))
    (hck : (env.checkValue v ty).run = .ret (.ok ())) :
    (typedLoadCont env ty bs).run = (do env.checkValueDerefLang v ty; return v).run := by
  unfold typedLoadCont
  have h1 : (liftM (OptionT.run (Ty.decode T ty bs)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) = pure (some v) := by
    change ITree.liftPanic (Functor.map Except.ok (OptionT.run (Ty.decode T ty bs))) = _; rw [hdec]; rfl
  have h2 : (liftM (env.checkValue v ty) : LangStepM (BasicMem T) Unit) = pure () := by
    change ITree.liftPanic (ExceptT.run (env.checkValue v ty)) = _; rw [hck]; rfl
  rw [h1, pure_bind]; dsimp only; rw [h2, pure_bind]

private theorem alloc_info_dup {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (addr : Address) (sz : Size) (al : Align) :
    (alloc_info (T := T) id kind addr sz al : IProp GF) ⊢
      alloc_info (T := T) id kind addr sz al ∗ alloc_info (T := T) id kind addr sz al := by
  iintro #H
  isplit; · iexact H
  · iexact H

/-- Typed memory load WP rule for arbitrary `dq : DFrac`, threading a framed dereferenceability side condition `D`. -/
theorem iwp_placeLoad {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (D : IProp GF)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v ty).run (fun () => D)) :
    place_pts T env p dq v ty ∗ D ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeLoadLang p ty).run
        (fun res => iprop(⌜res = v⌝ ∗ place_pts T env p dq v ty ∗ D)) := by
  iintro ⟨Hp, HD⟩
  icases (place_pts_decode T env p dq v ty hwf) $$ Hp with ⟨%bs, ⟨%henc, %hdec⟩, Hraw, Hv⟩
  icases (val_valid_dup T env v ty) $$ Hv with ⟨Hv_ck, Hv⟩
  ihave %hck := val_valid_checkValue env v ty $$ Hv_ck
  icases (place_pts_raw_unfold T env p dq bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, Hinfo, Hslice⟩
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
  rw [placeLoadLang_aligned _ _ _ hpa, typedLoadLang_eq_of_layout env p.ptr.thin_pointer ty size align hlay_ret]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (triggerMem (.load p.ptr.thin_pointer size Align.ONE .None)))
  have hload_wp : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_slice_pts (T := T) id off dq bs ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
        (triggerMem (M := BasicMem T) (.load p.ptr.thin_pointer size Align.ONE .None)).run
        (fun bs' => iprop(⌜bs' = bs⌝ ∗ alloc_slice_pts (T := T) id off dq bs)) := by
    iintro ⟨#Hi, Hs⟩
    iapply (iwp_lang_triggerMem H_conc NoErrPost (.load p.ptr.thin_pointer size Align.ONE .None))
    dsimp only [basicMem_iHandler, basicMem_handle, basicMem_load_spec]
    isplit; · ipureintro; exact hal1
    by_cases hz : size.isZero = true
    · have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by simp [Size.isZero, Size.bytesNat] at hz ⊢; omega))
      ileft; isplit; · ipureintro; exact hz
      subst hbs_nil; isplit; · ipureintro; rfl
      iexact Hs
    · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
      iright; isplit; · ipureintro; exact hnz
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists dq; iexists bs
      isplit; · ipureintro; exact ⟨hprov, hoff, hlen⟩
      isplit; · iexact Hi
      isplitl [Hs]; · iexact Hs
      iintro Hs'; isplit; · ipureintro; rfl
      iexact Hs'
  icases (alloc_info_dup id kind base_addr alloc_sz alloc_al) $$ Hinfo with ⟨Hinfo1, Hinfo2⟩
  ihave Hld := hload_wp $$ [Hinfo1 Hslice]
  · isplitl [Hinfo1]
    · iexact Hinfo1
    · iexact Hslice
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ (iprop(D ∗ alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗ val_valid T env v ty)) $$
    [HD Hinfo2 Hv] Hld
  · isplitl [HD]
    · iexact HD
    · isplitl [Hinfo2]
      · iexact Hinfo2
      · iexact Hv
  iapply iwp_itree_mono $$ Hw1
  intro bs'; iintro ⟨⟨%hbs_eq, Hslice'⟩, HD', Hinfo2, Hv⟩; subst hbs_eq
  rw [typedLoadCont_decode_some_run_eq env ty bs' v hdec hck]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (env.checkValueDerefLang v ty))
  ihave Hdf := hDeref $$ HD'
  have Hpts' : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      val_valid T env v ty ∗ alloc_slice_pts (T := T) id off dq bs' ⊢@{IProp GF} place_pts T env p dq v ty := by
    iintro ⟨#Hi', #Hv', Hsl⟩
    unfold place_pts place_pts_raw
    iexists bs'; isplitr; · ipureintro; exact henc
    isplitl [Hsl]
    · iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists size; iexists align
      isplitr [Hsl]; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr [Hsl]
      · iexact Hi'
      · iexact Hsl
    · iexact Hv'
  ihave Hpts_res := Hpts' $$ [Hinfo2 Hv Hslice']
  · isplitl [Hinfo2]
    · iexact Hinfo2
    · isplitl [Hv]
      · iexact Hv
      · iexact Hslice'
  ihave Hw2 := iwp_itree_frame_l (lang_iHandler T H_conc LeakPost) NoErrPost
    (env.checkValueDerefLang v ty).run (place_pts T env p dq v ty) (fun () => D) $$ Hpts_res Hdf
  iapply iwp_itree_mono $$ Hw2
  intro (); iintro ⟨Hpts_f, HD_f⟩
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]; imodintro
  isplitr [Hpts_f HD_f]; · ipureintro; rfl
  isplitl [Hpts_f]
  · iexact Hpts_f
  · iexact HD_f

/-- Convenience `iwp_placeLoad` for types with `ty.hasNoSafePtrs = true` (requiring `emp`). -/
theorem iwp_placeLoad_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    place_pts T env p dq v ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeLoadLang p ty).run
        (fun res => iprop(⌜res = v⌝ ∗ place_pts T env p dq v ty)) := by
  iintro Hp
  icases (show place_pts T env p dq v ty ⊢@{IProp GF}
      place_pts T env p dq v ty ∗ val_valid T env v ty from by
    unfold place_pts; iintro ⟨%bs, %henc, Hraw, #Hv⟩
    isplitl [Hraw]
    · iexists bs; isplitr; · ipureintro; exact henc
      isplitl [Hraw]
      · iexact Hraw
      · iexact Hv
    · iexact Hv) $$ Hp with ⟨Hp', Hv⟩
  ihave Hwp := iwp_placeLoad H_conc TermPost (LeakPost := LeakPost) env p dq v ty (val_valid T env v ty) hwf
    (by
      iintro Hv'
      icases (val_valid_dup T env v ty) $$ Hv' with ⟨Hv1, Hv2⟩
      ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs H_conc NoErrPost env v ty hno $$ Hv1
      ihave Hfr := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ (val_valid T env v ty) $$ Hv2 Hdf
      iapply iwp_itree_mono $$ Hfr
      intro (); iintro ⟨_, Hv2'⟩; iexact Hv2') $$ [Hp' Hv]
  · isplitl [Hp']
    · iexact Hp'
    · iexact Hv
  iapply iwp_itree_mono $$ Hwp
  intro res; iintro ⟨%hres, Hp'', _⟩
  isplitr [Hp'']
  · ipureintro; exact hres
  · iexact Hp''

private theorem typedStoreLang_eq_bind_enc {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (val : Value (BasicProvenance Unit)) (ty : Ty)
    (new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (henc : Ty.encode T ty val = .ret new_bs) :
    env.typedStoreLang ptr val ty Align.ONE .None =
      (liftM (ResultPanicM.isOk (env.checkValue val ty)) >>= fun ok =>
        (liftM (assertM ok "trying to store ill-formed value for type") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        triggerMem (.store ptr new_bs Align.ONE .None)) := by
  unfold GlobalEnv.typedStoreLang
  congr 1; funext ok; congr 1; funext _
  have h1 : (liftM (@Ty.encode (Memory.T (BasicMem T)) (@Memory.targetInst (BasicMem T) _)
      (Memory.Provenance (BasicMem T)) ty val) :
      LangStepM (BasicMem T) (SpecList (AbstractByte (Memory.Provenance (BasicMem T))))) = pure new_bs := by
    change ITree.liftPanic (Functor.map Except.ok (Ty.encode T ty val)) = _
    rw [henc]; rfl
  rw [h1, pure_bind]

/-- Typed store WP given an explicit encoding `new_bs` and full ownership `place_pts_raw`. -/
theorem iwp_placeStore_raw_enc {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (old_bs new_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog)
    (henc : Ty.encode T ty v = .ret new_bs) :
    val_valid T env v ty ∗ place_pts_raw T env p (.own 1) old_bs ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeStoreLang p v ty).run
        (fun () => iprop(place_pts_raw T env p (.own 1) new_bs ty ∗ val_valid T env v ty)) := by
  iintro ⟨#Hv, Hraw⟩
  ihave %hisok := val_valid_isOk env v ty $$ Hv
  icases (place_pts_raw_unfold T env p (.own 1) old_bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  have hnew_len : new_bs.length = size.bytesNat := by
    have h1 := Ty.encode_length env.prog ty v new_bs size align hwf hlay_opt ((runPanic_eq_ok_iff _ _).mpr henc)
    exact h1.trans rfl
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
  have hisok_lift : (liftM (ResultPanicM.isOk (env.checkValue v ty)) : LangStepM (BasicMem T) Bool) =
      Pure.pure true := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hisok]; rfl
  have hassert : (liftM (assertM true "trying to store ill-formed value for type") :
      LangStepM (BasicMem T) Unit) = pure () := rfl
  rw [placeStoreLang_aligned _ _ _ _ hpa, typedStoreLang_eq_bind_enc env p.ptr.thin_pointer v ty new_bs henc,
    hisok_lift, pure_bind, hassert, pure_bind]
  iapply (iwp_lang_triggerMem H_conc TermPost (.store p.ptr.thin_pointer new_bs Align.ONE .None))
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr [Hslice]; · ipureintro; exact hal1
  by_cases hnil : new_bs = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [← hnew_len, hnil]; rfl))
    ileft; isplitr [Hslice]; · ipureintro; exact hnil
    subst hnil hold_nil
    isplitl [Hslice]
    · unfold place_pts_raw
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
      iexists off; iexists size; iexists align
      isplitr [Hslice]; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr
      · iexact Hinfo
      · iexact Hslice
    · iexact Hv
  · iright; isplitr [Hslice]; · ipureintro; exact hnil
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists old_bs
    isplitr [Hslice]; · ipureintro; exact ⟨hprov, hoff, hlen.trans hnew_len.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    isplitl [Hslice']
    · unfold place_pts_raw
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
      iexists off; iexists size; iexists align
      isplitr [Hslice']; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hnew_len⟩
      isplitr
      · iexact Hinfo
      · iexact Hslice'
    · iexact Hv

/-- Typed memory store WP from `val_valid` and raw `place_pts_raw` with full ownership `.own 1`. -/
theorem iwp_placeStore_raw {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_raw T env p (.own 1) old_bs ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeStoreLang p v ty).run
        (fun () => place_pts T env p (.own 1) v ty) := by
  iintro ⟨Hv, Hraw⟩
  icases (val_valid_imp_ValueValid T env v ty) $$ Hv with ⟨%hvv, Hv⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty v hwf hvv
  ihave Hwp := iwp_placeStore_raw_enc H_conc TermPost env p old_bs new_bs v ty hwf henc $$ [Hv Hraw]
  · isplitl [Hv]; · iexact Hv
    · iexact Hraw
  iapply iwp_itree_mono $$ Hwp
  intro ()
  iintro ⟨Hraw', Hv'⟩
  unfold place_pts
  iexists new_bs; isplitr [Hraw' Hv']; · ipureintro; exact henc
  isplitl [Hraw']; · iexact Hraw'
  · iexact Hv'

/-- Typed memory store WP from uninitialized `place_pts_uninit` with full ownership `.own 1`. -/
theorem iwp_placeStore_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_uninit T env p (.own 1) ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeStoreLang p v ty).run
        (fun () => place_pts T env p (.own 1) v ty) := by
  iintro ⟨Hv, Huninit⟩
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(∃ old_bs, place_pts_raw T env p (.own 1) old_bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%old_bs, Hraw⟩
  iapply (iwp_placeStore_raw hwide H_conc TermPost env p old_bs v ty hwf) $$ [Hv Hraw]
  isplitl [Hv]; · iexact Hv
  · iexact Hraw

/-- Typed memory store WP overwriting an existing `place_pts` with full ownership `.own 1`. -/
theorem iwp_placeStore {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (v_old v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts T env p (.own 1) v_old ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeStoreLang p v ty).run
        (fun () => place_pts T env p (.own 1) v ty) := by
  iintro ⟨Hv, Hpts⟩
  ihave Huninit := place_pts_to_uninit T env p (.own 1) v_old ty $$ Hpts
  iapply (iwp_placeStore_uninit hwide H_conc TermPost env p v ty hwf) $$ [Hv Huninit]
  isplitl [Hv]; · iexact Hv
  · iexact Huninit

/-- Typed memory store WP returning both `place_pts` and a duplicate `val_valid` token. -/
theorem iwp_placeStore_valid {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (v_old v : Value (BasicProvenance Unit)) (ty : Ty)
    (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts T env p (.own 1) v_old ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.placeStoreLang p v ty).run
        (fun () => iprop(place_pts T env p (.own 1) v ty ∗ val_valid T env v ty)) := by
  iintro ⟨Hv, Hpts⟩
  icases (val_valid_dup T env v ty) $$ Hv with ⟨Hv1, Hv2⟩
  ihave Hwp := iwp_placeStore hwide H_conc TermPost env p v_old v ty hwf $$ [Hv1 Hpts]
  · isplitl [Hv1]; · iexact Hv1
    · iexact Hpts
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) TermPost
    (env.placeStoreLang p v ty).run (fun () => place_pts T env p (.own 1) v ty)
    (val_valid T env v ty) $$ Hv2 Hwp
  iexact Hw

end PlacePointsToWP

section PlaceAndValueExprWP

/-- Fractional or persistent allocation liveness witnessing in-bounds pointer offset / dereferenceability (NO byte ownership needed). -/
-- (defined in DerefCheckWP above as `ptr_inbounds_alive`)

theorem iwp_ptrOffsetInboundsLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (offset : Int) (dq : DFrac)
    (hoff : SpecInt.inBounds offset .Signed (Target.ptrSize T) = true)
    (hres : SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize T) = true) :
    ptr_inbounds_alive T ptr offset dq ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.ptrOffsetInboundsLang ptr offset).run
        (fun p' => iprop(⌜p' = { addr := ptr.addr + offset, provenance := ptr.provenance }⌝ ∗
          ptr_inbounds_alive T ptr offset dq)) := by
  iintro Halive
  have ha1 : (liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize (Memory.T (BasicMem T))))
      "ptr_offset_inbounds: offset out of isize") : LangStepM (BasicMem T) Unit) = pure () := by
    simp [Memory.T, hoff, assertM]
  have ha2 : (liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize (Memory.T (BasicMem T))))
      "ptr_offset_inbounds: ptr + offset out of usize") : LangStepM (BasicMem T) Unit) = pure () := by
    simp [Memory.T, hres, assertM]
  have htail : ∀ (m : LangStepM (BasicMem T) Unit),
      (m >>= fun _ =>
        (liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize (Memory.T (BasicMem T))))
          "ptr_offset_inbounds: offset out of isize") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        (liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize (Memory.T (BasicMem T))))
          "ptr_offset_inbounds: ptr + offset out of usize") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))) =
      (m >>= fun _ =>
        pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))) := by
    intro m; congr 1; funext _; rw [ha1, pure_bind, ha2, pure_bind]
  by_cases hz : offset = 0
  · subst hz
    have hgt : ¬ ((0 : Int) > 0) := by omega
    have hsz : Size.fromBytes 0 = some ⟨0⟩ := by simp [Size.fromBytes]
    have hrun : (env.ptrOffsetInboundsLang ptr 0).run =
        (triggerMem (.dereferenceable { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩) >>= fun _ =>
          pure ({ addr := ptr.addr + 0, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))).run := by
      unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang
      rw [htail]; simp [hgt, Option.unwrapM, hsz]
    rw [hrun]
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
      (triggerMem (.dereferenceable { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩)))
    iapply (iwp_lang_triggerMem H_conc NoErrPost
      (.dereferenceable { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩))
    dsimp only [basicMem_iHandler, basicMem_handle]
    ileft; isplitr [Halive]; · ipureintro; rfl
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
    isplitr [Halive]; · ipureintro; rfl
    · iexact Halive
  · unfold ptr_inbounds_alive; simp only [hz, ↓reduceIte]
    icases Halive with ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hprov, %hge, %hle⟩, #Hinfo, Halive⟩
    by_cases hpos : offset > 0
    · have hsz : Size.fromBytes offset = some ⟨offset.toNat⟩ := by simp [Size.fromBytes]; omega
      have hnz : (⟨offset.toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
      have hrun : (env.ptrOffsetInboundsLang ptr offset).run =
          (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩) >>= fun () =>
            pure { addr := ptr.addr + offset, provenance := ptr.provenance }).run := by
        unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang
        rw [htail]; simp [hpos, Option.unwrapM, hsz, pure_bind]
      rw [hrun]
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
        (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩)))
      iapply (iwp_lang_triggerMem H_conc NoErrPost (.dereferenceable ptr ⟨offset.toNat⟩))
      dsimp only [basicMem_iHandler, basicMem_handle]
      iright; isplit; · ipureintro; exact hnz
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists dq
      have hlen_pos : (⟨offset.toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
        simp only [Size.bytes, Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ offset)]
        exact Int.toNat_of_nonneg (by omega : 0 ≤ offset)
      isplit; · ipureintro; exact ⟨hprov, by simpa [hpos] using hge, by rw [hlen_pos]; simpa [hpos] using hle⟩
      isplitr [Halive]; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      iintro Halive'
      dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
      isplitr [Halive']; · ipureintro; rfl
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
      isplitr [Halive']; · ipureintro; exact ⟨hprov, hge, hle⟩
      isplitr; · iexact Hinfo
      · iexact Halive'
    · have hneg : offset < 0 := by omega
      have hsz : Size.fromBytes (-offset) = some ⟨(-offset).toNat⟩ := by simp [Size.fromBytes]; omega
      have hnz : (⟨(-offset).toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
      have hrun : (env.ptrOffsetInboundsLang ptr offset).run =
          (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩) >>=
            fun () => pure { addr := ptr.addr + offset, provenance := ptr.provenance }).run := by
        unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang
        rw [htail]; simp [hpos, Option.unwrapM, hsz, pure_bind]
      rw [hrun]
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
        (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩)))
      iapply (iwp_lang_triggerMem H_conc NoErrPost
        (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩))
      dsimp only [basicMem_iHandler, basicMem_handle]
      iright; isplit; · ipureintro; exact hnz
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists dq
      have hlen_neg : (⟨(-offset).toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
        simp only [Size.bytes, Int.ofNat_natAbs_of_nonpos (by omega : offset ≤ 0)]
        exact Int.toNat_of_nonneg (by omega : 0 ≤ -offset)
      isplit; · ipureintro; exact ⟨hprov, by simpa [hpos] using hge, by rw [hlen_neg]; simpa [hpos] using hle⟩
      isplitr [Halive]; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      iintro Halive'
      dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
      isplitr [Halive']; · ipureintro; rfl
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
      isplitr [Halive']; · ipureintro; exact ⟨hprov, hge, hle⟩
      isplitr; · iexact Hinfo
      · iexact Halive'

theorem iwp_evalPlace_local {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (name : LocalName) (frame : StackFrame (BasicMem T)) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit))
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env (.Local name)).run
        (fun res => iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), self)⌝)) := by
  rw [evalPlaceLang_local _ _ _ _ _ _ hcur hfty hget]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

theorem iwp_evalPlace_deref_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr) (ty : Ty)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env operand).run
      (fun ((val, opTy), th1) => iprop(∃ ptr ptr_type tyLay tyAlign,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = none ∧
          ty.layout T = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
        Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env (.Deref operand ty)).run Φ := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env operand))
  ihave H1 := hval $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((val, opTy), th1)
  iintro ⟨%ptr, %ptr_type, %tyLay, %tyAlign, ⟨%hv, %ho, %hsafe, %hlay, %hal⟩, HΦ⟩
  subst hv ho
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have hl2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM (BasicMem T) Align) = pure tyAlign := by
    change ITree.liftPanic (Functor.map Except.ok (env.computeAlign tyLay ptr.metadata)) = _; rw [hal]; rfl
  dsimp only; rw [hsafe]; dsimp only; rw [hl1, pure_bind, hl2, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; iexact HΦ

theorem iwp_evalPlace_deref_safe {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr) (ty : Ty)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env operand).run
      (fun ((val, opTy), th1) => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign dq,
        ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
          env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧
          pAlign.isAligned ptr.thin_pointer.addr = true ∧
          env.computeSize pointee.layout ptr.metadata = .ret pSize ∧
          ty.layout T = .ret tyLay ∧ env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
        ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ∗
        (ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq -∗
          Φ (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env (.Deref operand ty)).run Φ := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env operand))
  ihave H1 := hval $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((val, opTy), th1)
  iintro ⟨%ptr, %ptr_type, %pointee, %pAlign, %pSize, %tyLay, %tyAlign, %dq,
    ⟨%hv, %ho, %hsafe, %hpal, %hpal_ok, %hpsz, %hlay, %hal⟩, Halive, Hwand⟩
  subst hv ho
  have h1 : (liftM (env.computeAlign pointee.layout ptr.metadata) : LangStepM (BasicMem T) Align) = pure pAlign := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hpal]; rfl
  have h2 : (liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr) "evalPlace Deref: unaligned safe pointer") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hpal_ok, assertM]
  have h3 : (liftM (env.computeSize pointee.layout ptr.metadata) : LangStepM (BasicMem T) Size) = pure pSize := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hpsz]; rfl
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have hl2 : (liftM (env.computeAlign tyLay ptr.metadata) : LangStepM (BasicMem T) Align) = pure tyAlign := by
    change ITree.liftPanic (Functor.map Except.ok (env.computeAlign tyLay ptr.metadata)) = _; rw [hal]; rfl
  dsimp only; rw [hsafe]; dsimp only; rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  have htail : ∀ (k : Unit → LangStepM (BasicMem T) ((Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T))),
      (k = fun _ => do
        let tyLay' ← liftM (ty.layout (Memory.T (BasicMem T)))
        let tyAlign' ← liftM (env.computeAlign tyLay' ptr.metadata)
        pure (({ ptr := ptr, aligned := tyAlign'.isAligned ptr.thin_pointer.addr }, ty), th1)) →
      (triggerMem (.dereferenceable ptr.thin_pointer pSize) >>= k : LangStepM (BasicMem T) _).run =
      (triggerMem (.dereferenceable ptr.thin_pointer pSize) >>= fun () =>
        pure (({ ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr }, ty), th1) :
          LangStepM (BasicMem T) _).run := by
    intro k hk; subst hk; congr 2; funext _; rw [hl1, pure_bind, hl2, pure_bind]
  rw [htail _ rfl]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (triggerMem (.dereferenceable ptr.thin_pointer pSize)))
  iapply (iwp_lang_triggerMem H_conc NoErrPost (.dereferenceable ptr.thin_pointer pSize))
  dsimp only [basicMem_iHandler, basicMem_handle]
  by_cases hzp : pSize.isZero = true
  · ileft; isplitr [Halive Hwand]; · ipureintro; exact hzp
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
    iapply Hwand; iexact Halive
  · have hnz : pSize.isZero = false := Bool.eq_false_iff.mpr hzp
    have hne0 : pSize.bytes ≠ 0 := by simp [Size.isZero, Size.bytes] at hzp ⊢; omega
    have hpos : pSize.bytes > 0 := by simp [Size.isZero, Size.bytes] at hzp ⊢; omega
    unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]
    icases Halive with ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al,
      ⟨%hprov, %hge, %hle⟩, #Hinfo, Halive⟩
    iright; isplit; · ipureintro; exact hnz
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists dq
    isplit; · ipureintro; exact ⟨hprov, hge, by simpa [Size.bytes] using hle⟩
    isplitr [Halive Hwand]; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iintro Halive'
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
    iapply Hwand
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
    isplitr [Halive']; · ipureintro; exact ⟨hprov, hge, hle⟩
    isplitr; · iexact Hinfo
    · iexact Halive'

theorem iwp_evalPlace_field {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (field : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env rootExpr).run
      (fun ((root, ty), th1) => iprop(∃ sized_fields headLay unsized offset field_ty tyLay totalSize fieldLay dq,
        ⌜ty = .Tuple sized_fields headLay unsized ∧
          field ≥ 0 ∧ field < SpecList.len sized_fields ∧
          SpecList.indexAtM sized_fields field = .ret (offset, field_ty) ∧
          ty.layout T = .ret tyLay ∧ env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
          offset ≤ totalSize ∧ field_ty.layout T = .ret fieldLay ∧
          SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
          let ptr_off : ThinPointer (BasicProvenance Unit) :=
            { addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance }
          let ptr' := if !fieldLay.isSized then ptr_off.widen root.ptr.metadata else ptr_off.widen none
          Φ (({ root with ptr := ptr' }, field_ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env (.Field rootExpr field)).run Φ := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env rootExpr))
  ihave H1 := hroot $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((root, ty), th1)
  iintro ⟨%sized_fields, %headLay, %unsized, %offset, %field_ty, %tyLay, %totalSize, %fieldLay, %dq,
    ⟨%hty, %hge, %hlt, %hidx, %hlay, %hsz, %hle, %hflay, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  subst hty
  have hcond : (field ≥ 0 && field < SpecList.len sized_fields) = true := by simp [hge, hlt]
  have h0 : (liftM (SpecList.indexAtM sized_fields field) : LangStepM (BasicMem T) (Offset × Ty)) =
      pure (offset, field_ty) := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hidx]; rfl
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Tuple sized_fields headLay unsized)) :
      LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change ITree.liftPanic (Functor.map Except.ok (Ty.layout T _)) = _; rw [hlay]; rfl
  have h2 : (liftM (env.computeSize tyLay root.ptr.metadata) : LangStepM (BasicMem T) Size) = pure totalSize := by
    change ITree.liftPanic (Functor.map Except.ok (env.computeSize tyLay root.ptr.metadata)) = _; rw [hsz]; rfl
  have h3 : (liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
  have h4 : (liftM (field_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure fieldLay := by
    change ITree.liftPanic (Functor.map Except.ok (field_ty.layout T)) = _; rw [hflay]; rfl
  dsimp only; rw [hcond]; simp only [↓reduceIte]; rw [h0, pure_bind]
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes))
  ihave H2 := iwp_ptrOffsetInboundsLang H_conc NoErrPost env root.ptr.thin_pointer offset.bytes dq
    hinb_off hinb_res $$ Hslice
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand H2
  iapply iwp_itree_mono $$ Hw
  intro p'; iintro ⟨⟨%hp', Hslice'⟩, Hwand⟩
  subst hp'
  rw [h4, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand; iexact Hslice'

theorem iwp_evalPlace_index {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env rootExpr).run
      (fun ((root, ty), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueLang env indexExpr).run
          (fun ((idxVal, _), th2) => iprop(∃ elem_ty count index elemLay elem_size offset tyLay totalSize dq,
            ⌜ty = .Array elem_ty count ∧ idxVal = .Int index ∧ 0 ≤ index ∧ index < count ∧
              elem_ty.layout T = .ret elemLay ∧
              elemLay.expectSize "WF ensures array & slice elements are sized" = .ret elem_size ∧
              elem_size.mulM index = .ret offset ∧
              ty.layout T = .ret tyLay ∧ env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
              offset ≤ totalSize ∧
              SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
            (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
              let ptr' : ThinPointer (BasicProvenance Unit) :=
                { addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance }
              Φ (({ root with ptr := ptr'.widen none }, elem_ty), th2)))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env (.Index rootExpr indexExpr)).run Φ := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env rootExpr))
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((root, ty), th1)
  iintro Hstep1
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (th1.evalValueLang env indexExpr))
  iapply iwp_itree_mono $$ Hstep1
  intro ((idxVal, _), th2)
  iintro ⟨%elem_ty, %count, %index, %elemLay, %elem_size, %offset, %tyLay, %totalSize, %dq,
    ⟨%hty, %hidx, %hge, %hlt, %helay, %hesz, %hmul, %hlay, %hsz, %hle, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  subst hty hidx
  have h0 : (decide (index < 0) || decide (index ≥ count)) = false := by simp; omega
  have h1 : (liftM (elem_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure elemLay := by
    change ITree.liftPanic (Functor.map Except.ok (elem_ty.layout T)) = _; rw [helay]; rfl
  have h2 : (liftM (elemLay.expectSize "WF ensures array & slice elements are sized") :
      LangStepM (BasicMem T) Size) = pure elem_size := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hesz]; rfl
  have h3 : (liftM (elem_size.mulM index) : LangStepM (BasicMem T) Size) = pure offset := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hmul]; rfl
  have h4 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Array elem_ty count)) :
      LangStepM (BasicMem T) LayoutStrategy) = pure tyLay := by
    change ITree.liftPanic (Functor.map Except.ok (Ty.layout T _)) = _; rw [hlay]; rfl
  have h5 : (liftM (env.computeSize tyLay root.ptr.metadata) : LangStepM (BasicMem T) Size) = pure totalSize := by
    change ITree.liftPanic (Functor.map Except.ok (env.computeSize tyLay root.ptr.metadata)) = _; rw [hsz]; rfl
  have h6 : (liftM (assertM (offset ≤ totalSize)
      "sanity check: the indexed offset should not be outside what the type allows.") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
  dsimp only; rw [pure_bind]; dsimp only; rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind, h5, pure_bind, h6, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes))
  ihave H2 := iwp_ptrOffsetInboundsLang H_conc NoErrPost env root.ptr.thin_pointer offset.bytes dq
    hinb_off hinb_res $$ Hslice
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand H2
  iapply iwp_itree_mono $$ Hw
  intro p'; iintro ⟨⟨%hp', Hslice'⟩, Hwand⟩
  subst hp'
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand; iexact Hslice'

theorem iwp_evalValue_constant_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (i : Int) (ty : Ty) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Constant (.Int i) ty)).run
        (fun res => iprop(⌜res = ((.Int i, ty), self)⌝)) := by
  rw [evalValueLang_constant_int]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

theorem iwp_evalValue_constant_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (b : Bool) (ty : Ty) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Constant (.Bool b) ty)).run
        (fun res => iprop(⌜res = ((.Bool b, ty), self)⌝)) := by
  rw [evalValueLang_constant_bool]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

theorem iwp_evalValue_load {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (source : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env source).run
      (fun ((p, ty), th1) => iprop(∃ dq v D,
        ⌜ty.Wf T env.prog ∧
          (D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v ty).run (fun () => D))⌝ ∗
        place_pts T env p dq v ty ∗ D ∗ (place_pts T env p dq v ty ∗ D -∗ Φ ((v, ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Load source)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env source))
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%dq, %v, %D, %⟨hwf, hDeref⟩, Hp, HD, Hwand⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (env.placeLoadLang p ty))
  ihave Hld := iwp_placeLoad H_conc NoErrPost env p dq v ty D hwf hDeref $$ [Hp HD]
  · isplitl [Hp]
    · iexact Hp
    · iexact HD
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hld
  iapply iwp_itree_mono $$ Hw
  intro val; iintro ⟨⟨%hval, Hp', HD'⟩, Hwand⟩; subst hval
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand
  isplitl [Hp']
  · iexact Hp'
  · iexact HD'

theorem iwp_evalValue_load_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (source : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env source).run
      (fun ((p, ty), th1) => iprop(∃ dq v, ⌜ty.Wf T env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
        place_pts T env p dq v ty ∗ (place_pts T env p dq v ty -∗ Φ ((v, ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Load source)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env source))
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%dq, %v, %⟨hwf, hno⟩, Hp, Hwand⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (env.placeLoadLang p ty))
  ihave Hld := iwp_placeLoad_noSafePtrs H_conc NoErrPost env p dq v ty hwf hno $$ Hp
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hld
  iapply iwp_itree_mono $$ Hw
  intro val; iintro ⟨⟨%hval, Hp'⟩, Hwand⟩; subst hval
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand; iexact Hp'

theorem iwp_evalValue_load_local {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (name : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : Value (BasicProvenance Unit))
    (D : IProp GF)
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr)
    (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v ty).run (fun () => D)) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Load (.Local name))).run
        (fun res => iprop(⌜res = ((v, ty), self)⌝ ∗
          place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D)) := by
  iintro ⟨Hp, HD⟩
  iapply (iwp_evalValue_load H_conc TermPost self env (.Local name) _
    (iprop(place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D)))
  · iintro ⟨Hp', HD'⟩
    rw [evalPlaceLang_local _ _ _ _ _ _ hcur hfty hget]
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro
    iexists dq; iexists v; iexists D
    isplitr [Hp' HD']; · ipureintro; exact ⟨hwf, hDeref⟩
    isplitl [Hp']; · iexact Hp'
    isplitl [HD']; · iexact HD'
    iintro ⟨Hp'', HD''⟩; isplitr [Hp'' HD'']; · ipureintro; rfl
    isplitl [Hp'']
    · iexact Hp''
    · iexact HD''
  · isplitl [Hp]
    · iexact Hp
    · iexact HD

theorem iwp_evalValue_load_local_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (frame : StackFrame (BasicMem T)) (name : LocalName) (ty : Ty)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : Value (BasicProvenance Unit))
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get name = some ty)
    (hget : frame.locals.get name = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Load (.Local name))).run
        (fun res => iprop(⌜res = ((v, ty), self)⌝ ∗
          place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty)) := by
  iintro Hp
  iapply (iwp_evalValue_load_noSafePtrs H_conc TermPost self env (.Local name) _
    (place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty))
  · iintro Hp'
    rw [evalPlaceLang_local _ _ _ _ _ _ hcur hfty hget]
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro
    iexists dq; iexists v
    isplitr [Hp']; · ipureintro; exact ⟨hwf, hno⟩
    isplitl [Hp']; · iexact Hp'
    iintro Hp''; isplitr [Hp'']; · ipureintro; rfl
    · iexact Hp''
  · iexact Hp

private theorem list_indexAtM_append_singleton {α : Type} (init : List α) (x : α) :
    SpecList.indexAtM (init ++ [x]) (Int.ofNat (init ++ [x]).length - 1) = .ret x := by
  have hlen : Int.ofNat (init ++ [x]).length - 1 = Int.ofNat init.length := by simp [List.length_append]
  rw [hlen]; unfold SpecList.indexAtM
  have hge : decide (Int.ofNat init.length ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hget : (init ++ [x])[init.length]? = some x := by simp
  simp only [assertM, hge, ↓reduceIte, Option.unwrapM, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
  change (match (init ++ [x])[init.length]? with | some a => ITree.ret a | none => _) = _
  rw [hget]

private theorem list_set_append_singleton {α : Type} (init : List α) (x y : α) :
    (init ++ [x]).set (Int.ofNat (init ++ [x]).length - 1).toNat y = init ++ [y] := by
  have hlen : (Int.ofNat (init ++ [x]).length - 1).toNat = init.length := by simp [List.length_append]
  rw [hlen]; induction init with | nil => rfl | cons a rest ih => simp [ih]

private theorem mutateAtM_append_singleton_eq {M α : Type} [Memory M]
    (init : List (StackFrame M)) (frame : StackFrame M)
    (f : StackFrame M → LangStepM M (α × StackFrame M)) :
    (SpecList.mutateAtM (init ++ [frame]) (SpecList.len (init ++ [frame]) - 1) f).run =
      (f frame >>= fun (a, frame') =>
        pure (a, init ++ [frame']) : LangStepM M (α × SpecList (StackFrame M))).run := by
  unfold SpecList.mutateAtM SpecList.len
  have hidx_lift :
      (ITree.liftPanic (E := LangStepSig M)
        (Functor.map Except.ok (SpecList.indexAtM (init ++ [frame]) (Int.ofNat (init ++ [frame]).length - 1)))) =
      (.ret (.ok frame) : ITree (LangStepSig M) (Except TerminationInfo (StackFrame M))) := by
    rw [list_indexAtM_append_singleton]; rfl
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift]
  change ITree.bind (ITree.liftPanic (Functor.map Except.ok _)) _ = _
  rw [hidx_lift]; dsimp only [ITree.bind, ExceptT.bindCont]
  congr 1; funext x; cases x with
  | error e => rfl
  | ok p =>
    rcases p with ⟨a, frame'⟩
    simp only [ITree.pure, Pure.pure, ExceptT.pure, ExceptT.bindCont, list_set_append_singleton]

theorem iwp_mutateCurFrame {T α : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (hstack : self.stack = init ++ [frame])
    (f : StackFrame (BasicMem T) → LangStepM (BasicMem T) (α × StackFrame (BasicMem T)))
    (Φ : α × Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hf : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (f frame).run
      (fun (a, frame') => Φ (a, { self with stack := init ++ [frame'] }))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.mutateCurFrame f).run Φ := by
  iintro HP
  unfold Thread.mutateCurFrame
  have hne : (init ++ [frame]).isEmpty = false := by cases init <;> rfl
  rw [hstack]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (SpecList.mutateAtM (init ++ [frame]) (SpecList.len (init ++ [frame]) - 1) f))
  rw [mutateAtM_append_singleton_eq]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost (f frame))
  ihave H1 := hf $$ HP
  iapply iwp_itree_mono $$ H1
  intro (a, frame'); iintro HΦ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; imodintro; iexact HΦ

theorem iwp_evalValue_addrOf {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (target : PlaceExpr) (ptr_ty : PtrType)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env target).run
      (fun ((p, _), th1) => iprop(∃ init frame D,
        ⌜th1.stack = init ++ [frame] ∧
          (D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkPtrDerefLang p.ptr ptr_ty).run (fun () => D))⌝ ∗
        ptr_valid T env p.ptr ptr_ty ∗ D ∗
        (ptr_valid T env p.ptr ptr_ty ∗ D -∗ Φ ((.Ptr p.ptr, .Ptr ptr_ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.AddrOf target ptr_ty)).run Φ := by
  iintro HP
  rw [evalValueLang_addrOf_eq]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env target))
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, _), th1); iintro ⟨%init, %frame, %D, %⟨hstack, hDeref⟩, Hpv, HD, Hwand⟩
  icases (ptr_valid_dup T env p.ptr ptr_ty) $$ Hpv with ⟨Hpv1, Hpv2⟩
  ihave %hck := ptr_valid_checkPtr env p.ptr ptr_ty $$ Hpv1
  have hck_lift : (liftM (env.checkValue (.Ptr p.ptr) (.Ptr ptr_ty)) : LangStepM (BasicMem T) Unit) = pure () := by
    change ITree.liftPanic (ExceptT.run (env.checkValue (.Ptr p.ptr) (.Ptr ptr_ty))) = _
    have hcv : (env.checkValue (.Ptr p.ptr) (.Ptr ptr_ty)).run = .ret (.ok ()) := by
      conv => lhs; arg 1; unfold GlobalEnv.checkValue
      exact hck
    rw [hcv]; rfl
  dsimp only
  rw [hck_lift, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (env.checkPtrDerefLang p.ptr ptr_ty))
  ihave Hdf := hDeref $$ HD
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost
    (env.checkPtrDerefLang p.ptr ptr_ty).run (fun () => D)
    (iprop(ptr_valid T env p.ptr ptr_ty ∗ (ptr_valid T env p.ptr ptr_ty ∗ D -∗ Φ ((.Ptr p.ptr, .Ptr ptr_ty), th1)))) $$
    [Hpv2 Hwand] Hdf
  · isplitl [Hpv2]
    · iexact Hpv2
    · iexact Hwand
  iapply iwp_itree_mono $$ Hw
  intro (); iintro ⟨HD', Hpv2, Hwand⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_mutateCurFrame H_conc NoErrPost th1 init frame hstack _ _
    (iprop(ptr_valid T env p.ptr ptr_ty ∗ D ∗ (ptr_valid T env p.ptr ptr_ty ∗ D -∗ Φ ((.Ptr p.ptr, .Ptr ptr_ty), th1)))))
  · iintro ⟨#Hpv', HD', Hwand⟩
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
    iapply (iwp_lang_triggerMem H_conc NoErrPost)
    dsimp only [basicMem_iHandler, basicMem_handle]
    have hfr : ({ frame with extra := () } : StackFrame (BasicMem T)) = frame := by cases frame; rfl
    have hth : ({ th1 with stack := init ++ [{ frame with extra := () }] } : Thread (BasicMem T)) = th1 := by
      rw [hfr, ← hstack]
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
    imodintro
    rw [hth]; iapply Hwand
    isplitr [HD']
    · iexact Hpv'
    · iexact HD'
  · isplitl [Hpv2]
    · iexact Hpv2
    · isplitl [HD']
      · iexact HD'
      · iexact Hwand

theorem iwp_evalValueList_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueListLang env []).run
        (fun res => iprop(⌜res = ([], self)⌝)) := by
  rw [evalValueListLang_nil]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

theorem iwp_evalValueList_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (e : ValueExpr) (rest : List ValueExpr)
    (Φ : List (Value (BasicProvenance Unit)) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env e).run
      (fun ((v, _), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueListLang env rest).run
          (fun (vs, th2) => Φ (v :: vs, th2)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueListLang env (e :: rest)).run Φ := by
  iintro HP
  rw [evalValueListLang_cons]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((v, _), th1); iintro Hrest
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hrest
  intro (vs, th2); iintro HΦ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro; iexact HΦ

theorem iwp_evalValue_tuple {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (exprs : List ValueExpr) (ty : Ty)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hvals : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueListLang env exprs).run
      (fun (vals, th1) => Φ ((.Tuple vals, ty), th1))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.Tuple exprs ty)).run Φ := by
  iintro HP
  rw [evalValueLang_tuple]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hvals $$ HP
  iapply iwp_itree_mono $$ H1
  intro (vals, th1); iintro HΦ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro; iexact HΦ

theorem iwp_evalValue_variant {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hdata : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env data).run
      (fun ((v, _), th1) => Φ ((.Variant discriminant v, enum_ty), th1))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.Variant discriminant data enum_ty)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hdata $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((v, _), th1); iintro HΦ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro; iexact HΦ

theorem iwp_evalValue_unOp_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (op : IntUnOp) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env operand).run
      (fun ((v, ty), th1) => iprop(∃ i res int_ty ret_ty,
        ⌜v = .Int i ∧ ty = .Int int_ty ∧
          ret_ty = (match op with | .CountOnes => ⟨.Unsigned, Size.fromBytesConst 4⟩ | _ => int_ty) ∧
          GlobalEnv.evalIntUnOp op i int_ty = .ret (.ok res) ∧
          ret_ty.canRepresent res = true⌝ ∗
        Φ ((.Int res, .Int ret_ty), th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env (.UnOp (.Int op) operand)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hop $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((v, ty), th1); iintro ⟨%i, %res, %int_ty, %ret_ty, ⟨%hv, %hty, %hret, %hev, %hrep⟩, HΦ⟩
  subst hv hty
  dsimp only
  rw [evalUnOpLang_int env op i res int_ty ret_ty hret hev hrep, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro; iexact HΦ

theorem iwp_evalValue_binOp_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (op : IntBinOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env left).run
      (fun ((lv, lty), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueLang env right).run
          (fun ((rv, _), th2) => iprop(∃ l r res int_ty,
            ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
              GlobalEnv.evalIntBinOp op l r int_ty = .ret (.ok res)⌝ ∗
            Φ ((.Int (int_ty.bringInBounds res), .Int int_ty), th2))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.BinOp (.Int op) left right)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((lv, lty), th1); iintro Hright
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hright
  intro ((rv, rty), th2); iintro ⟨%l, %r, %res, %int_ty, ⟨%hlv, %hlty, %hrv, %hev⟩, HΦ⟩
  subst hlv hlty hrv
  dsimp only
  rw [evalBinOpLang_int env op l r res int_ty rty hev, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro; iexact HΦ

theorem iwp_evalValue_ptrOffset_inbounds {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env left).run
      (fun ((lv, lty), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueLang env right).run
          (fun ((rv, _), th2) => iprop(∃ ptr off dq,
            ⌜lv = .Ptr (ptr.widen none) ∧ rv = .Int off ∧
              SpecInt.inBounds off .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (ptr.addr + off) .Unsigned (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T ptr off dq ∗
            (ptr_inbounds_alive T ptr off dq -∗
              Φ ((.Ptr (({ addr := ptr.addr + off, provenance := ptr.provenance } :
                ThinPointer (BasicProvenance Unit)).widen none), lty), th2)))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.BinOp (.PtrOffset true) left right)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((lv, lty), th1); iintro Hright
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hright
  intro ((rv, rty), th2); iintro ⟨%ptr, %off, %dq, ⟨%hlv, %hrv, %hoff, %hres⟩, Hslice, Hwand⟩
  subst hlv hrv
  dsimp only
  rw [evalBinOpLang_ptrOffset_inbounds env ptr off lty rty]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
  ihave H2 := iwp_ptrOffsetInboundsLang H_conc NoErrPost env ptr off dq hoff hres $$ Hslice
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand H2
  iapply iwp_itree_mono $$ Hw
  intro ptr'; iintro ⟨⟨%hp', Hslice'⟩, Hwand⟩
  subst hp'
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  imodintro
  iapply Hwand; iexact Hslice'

end PlaceAndValueExprWP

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
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hfty]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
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
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hfty]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized size align)
      "WF ensures all locals are sized") : LangStepM (BasicMem T) Size) = pure size := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized size align)
      "WF ensures all locals are sized") : LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  dsimp only; rw [hrem]

theorem iwp_stackFrame_storageDeadLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (frame.storageDeadLang loc).run
        (fun frame' => iprop(⌜frame' = { frame with locals := locals' }⌝)) := by
  iintro ⟨Hinfo, Hfree, Hslice⟩
  rw [stackFrame_storageDeadLang_some_eq frame loc ty size align ptr locals' hfty hlay hrem]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerMem H_conc NoErrPost)
  dsimp only [basicMem_iHandler, basicMem_handle]
  iexists id; iexists bs
  isplitr [Hinfo Hfree Hslice]; · ipureintro; exact ⟨hprov, hlen⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  isplitl [Hslice]; · iexact Hslice
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; ipureintro; rfl

theorem iwp_stackFrame_storageDeadLang_none {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals')) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (frame.storageDeadLang loc).run
        (fun frame' => iprop(⌜frame' = { frame with locals := locals' }⌝)) := by
  iintro _
  rw [stackFrame_storageDeadLang_none_eq frame loc ty size align locals' hfty hlay hrem]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; ipureintro; rfl

theorem iwp_stackFrame_storageLiveLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (frame.storageLiveLang loc).run
        (fun frame' => iprop(∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            frame' = { frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit))) := by
  iintro Hemp
  unfold StackFrame.storageLiveLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hsd := iwp_stackFrame_storageDeadLang_none H_conc NoErrPost frame loc ty size align locals'
    hfty hlay hrem $$ Hemp
  iapply iwp_itree_mono $$ Hsd
  intro frame1; iintro %hfr; subst hfr
  dsimp only
  have h1 : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure ty := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hfty]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized size align) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized size align) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerMem H_conc NoErrPost)
  dsimp only [basicMem_iHandler, basicMem_handle]
  isplit; · ipureintro; exact hsz
  iintro %id %addr %hb Hinfo Hfree Hslice
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iexists id; iexists addr
  isplitr [Hinfo Hfree Hslice]; · ipureintro; exact ⟨hb.1, hb.2.1, hb.2.2, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  · iexact Hslice

theorem iwp_evalStatement_storageDead {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageDead loc)).run
        (fun th => iprop(⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  iintro Hres
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_mutateCurFrame H_conc NoErrPost self init frame hstack _ _
    (iprop(alloc_info (T := T) id .Stack ptr.addr size align ∗
      alloc_alive (T := T) id .Stack size (.own 1) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs)))
  · iintro Hres'
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
    ihave Hsd := iwp_stackFrame_storageDeadLang H_conc NoErrPost frame loc ty size align ptr locals' id bs
      hfty hlay hrem hprov hlen $$ Hres'
    iapply iwp_itree_mono $$ Hsd
    intro frame'; iintro %hfr; subst hfr
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; imodintro; ipureintro; rfl
  · iexact Hres

theorem iwp_evalStatement_storageDead_none {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals')) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageDead loc)).run
        (fun th => iprop(⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  iintro Hemp
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_mutateCurFrame H_conc NoErrPost self init frame hstack _ _ (emp : IProp GF))
  · iintro Hemp'
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
    ihave Hsd := iwp_stackFrame_storageDeadLang_none H_conc NoErrPost frame loc ty size align locals'
      hfty hlay hrem $$ Hemp'
    iapply iwp_itree_mono $$ Hsd
    intro frame'; iintro %hfr; subst hfr
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; imodintro; ipureintro; rfl
  · iexact Hemp

theorem iwp_evalStatement_storageLive {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageLive loc)).run
        (fun th => iprop(∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit))) := by
  iintro Hemp
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_mutateCurFrame H_conc NoErrPost self init frame hstack _ _ (emp : IProp GF))
  · iintro Hemp'
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
    ihave Hsl := iwp_stackFrame_storageLiveLang H_conc NoErrPost frame loc ty size align locals'
      hfty hlay hrem hsz $$ Hemp'
    iapply iwp_itree_mono $$ Hsl
    intro frame'; iintro ⟨%id, %addr, ⟨%h1, %h2, %h3, %hfr⟩, Hinfo, Hfree, Hslice⟩; subst hfr
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; imodintro
    iexists id; iexists addr
    isplitr [Hinfo Hfree Hslice]; · ipureintro; exact ⟨h1, h2, h3, rfl⟩
    isplitl [Hinfo]; · iexact Hinfo
    isplitl [Hfree]; · iexact Hfree
    · iexact Hslice
  · iexact Hemp

theorem iwp_evalStatement_storageLive_place_pts_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageLive loc)).run
        (fun th => iprop(∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          alloc_alive (T := T) id .Stack size ∗
          place_pts_uninit T env
            { ptr := ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty)) := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro Hemp
  ihave Hsl := iwp_evalStatement_storageLive H_conc TermPost self env init frame loc ty size align locals'
    hstack hfty hlay hrem hsz $$ Hemp
  iapply iwp_itree_mono $$ Hsl
  intro th; iintro ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, Hinfo, Hfree, Hslice⟩
  iexists id; iexists addr
  isplitr [Hinfo Hfree Hslice]; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  isplitl [Hfree]; · iexact Hfree
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate size.bytesNat .Uninit)
  iexists id; iexists .Stack; iexists addr; iexists size; iexists align; iexists ⟨0⟩; iexists size; iexists align
  isplitr [Hinfo Hslice]; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay, hal, List.length_replicate⟩
  isplitl [Hinfo]; · iexact Hinfo
  · iexact Hslice

theorem iwp_evalStatement_assign {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env dst).run
      (fun ((p, ty_dst), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueLang env src).run
          (fun ((v, ty_src), th2) =>
            iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T env.prog⌝ ∗
              place_pts_uninit T env p (.own 1) ty_dst ∗ val_valid T env v ty_dst ∗
              (place_pts T env p (.own 1) v ty_dst -∗ Φ th2))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalStatementLang env (.Assign dst src)).run Φ := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty_dst), th1); iintro Hsrc
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hsrc
  intro ((v, ty_src), th2); iintro ⟨⟨%hty, %hwide, %hwf⟩, Huninit, Hv, Hwand⟩
  subst hty
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hst := iwp_placeStore_uninit hwide H_conc NoErrPost env p v ty_dst hwf $$ [Hv Huninit]
  · isplitl [Hv]; · iexact Hv
    · iexact Huninit
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hst
  iapply iwp_itree_mono $$ Hw
  intro (); iintro ⟨Hp, Hwand⟩
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand; iexact Hp

theorem iwp_evalStatement_placeMention {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env place).run
      (fun (_, th1) => Φ th1)) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalStatementLang env (.PlaceMention place)).run Φ := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro (_, th1); iintro HΦ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iexact HΦ

mutual
  theorem iwp_retagValLang {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
      (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      (TermPost : TerminationInfo → IProp GF)
      {LeakPost : IProp GF}
      (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
      (fn_entry : Bool)
      (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
      (hstack : self.stack = init ++ [frame]) :
      ∀ (val : Value (BasicProvenance Unit)) (ty : Ty),
        val_valid T env val ty ⊢
          iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.retagValLang env val ty fn_entry).run
            (fun res => iprop(⌜res = (val, self)⌝))
    | val, .Int _ => by
      cases val
      case Int _ =>
        iintro _; unfold Thread.retagValLang
        dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
        imodintro; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Bool => by
      cases val
      case Bool _ =>
        iintro _; unfold Thread.retagValLang
        dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
        imodintro; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Union _ _ _ _ => by
      cases val
      case Union _ =>
        iintro _; unfold Thread.retagValLang
        dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
        imodintro; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
    | val, .Ptr ptr_type => by
      cases val
      case Ptr ptr =>
        iintro _
        unfold Thread.retagValLang
        iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
        iapply (iwp_mutateCurFrame H_conc NoErrPost self init frame hstack _ _ (emp : IProp GF))
        · iintro _
          iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
          iapply (iwp_lang_triggerMem H_conc NoErrPost)
          dsimp only [basicMem_iHandler, basicMem_handle]
          dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
          imodintro; imodintro; ipureintro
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
        dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
        imodintro; ipureintro; rfl
      | Ptr p =>
        rw [show self.retagValLang env (.Ptr p) (.PatternedPrim innerTy _) fn_entry =
          self.retagValLang env (.Ptr p) innerTy fn_entry from by conv => lhs; unfold Thread.retagValLang; rfl]
        iapply (iwp_retagValLang H_conc TermPost self env fn_entry init frame hstack (.Ptr p) innerTy) $$ Hv'
      | Tuple vs =>
        rw [show self.retagValLang env (.Tuple vs) (.PatternedPrim innerTy _) fn_entry =
          self.retagValLang env (.Tuple vs) innerTy fn_entry from by conv => lhs; unfold Thread.retagValLang; rfl]
        iapply (iwp_retagValLang H_conc TermPost self env fn_entry init frame hstack (.Tuple vs) innerTy) $$ Hv'
      | Variant d data =>
        rw [show self.retagValLang env (.Variant d data) (.PatternedPrim innerTy _) fn_entry =
          self.retagValLang env (.Variant d data) innerTy fn_entry from by conv => lhs; unfold Thread.retagValLang; rfl]
        iapply (iwp_retagValLang H_conc TermPost self env fn_entry init frame hstack (.Variant d data) innerTy) $$ Hv'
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
        iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
        ihave Htf := iwp_retagTupleFieldsLang H_conc NoErrPost self env fn_entry init frame hstack vals sized_fields $$ Ht
        iapply iwp_itree_mono $$ Htf
        intro (vals', self'); iintro %heq; cases heq
        dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
        imodintro; ipureintro; rfl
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
        iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
        ihave Har := iwp_retagArrayValsLang H_conc NoErrPost self env fn_entry init frame hstack vals elem $$ Ha
        iapply iwp_itree_mono $$ Har
        intro (vals', self'); iintro %heq; cases heq
        dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
        imodintro; ipureintro; rfl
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
          iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
          ihave Hr := iwp_retagValLang H_conc NoErrPost self env fn_entry init frame hstack data vty $$ Hd
          iapply iwp_itree_mono $$ Hr
          intro (data', self'); iintro %heq; cases heq
          dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
          imodintro; ipureintro; rfl
      all_goals (conv => lhs; unfold val_valid); iintro Hf; iexfalso; iexact Hf
  termination_by _ ty => (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem iwp_retagTupleFieldsLang {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
      (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      (TermPost : TerminationInfo → IProp GF)
      {LeakPost : IProp GF}
      (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
      (fn_entry : Bool)
      (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
      (hstack : self.stack = init ++ [frame]) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)),
        tuple_fields_valid T env vals fields ⊢
          iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.retagTupleFieldsLang env vals fields fn_entry).run
            (fun res => iprop(⌜res = (vals, self)⌝))
    | [], [] => by
      iintro _; unfold Thread.retagTupleFieldsLang
      dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
      imodintro; ipureintro; rfl
    | v :: vs, (_off, fty) :: fs => by
      simp only [tuple_fields_valid]
      iintro ⟨Hv, Hfs⟩
      unfold Thread.retagTupleFieldsLang
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
      ihave H1 := iwp_retagValLang H_conc NoErrPost self env fn_entry init frame hstack v fty $$ Hv
      ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hfs H1
      iapply iwp_itree_mono $$ Hw1
      intro (v', self1); iintro ⟨%heq1, Hfs⟩; cases heq1
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
      ihave H2 := iwp_retagTupleFieldsLang H_conc NoErrPost self env fn_entry init frame hstack vs fs $$ Hfs
      iapply iwp_itree_mono $$ H2
      intro (vs', self2); iintro %heq2; cases heq2
      dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
      imodintro; ipureintro; rfl
    | [], _ :: _ | _ :: _, [] => by
      simp only [tuple_fields_valid]
      first | (iintro %hf; cases hf) | (iintro Hf; iexfalso; iexact Hf)
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem iwp_retagArrayValsLang {T : Type} [Target T]
      {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
      (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      (TermPost : TerminationInfo → IProp GF)
      {LeakPost : IProp GF}
      (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
      (fn_entry : Bool)
      (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
      (hstack : self.stack = init ++ [frame]) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (elem : Ty),
        array_elems_valid T env elem vals ⊢
          iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.retagArrayValsLang env vals elem fn_entry).run
            (fun res => iprop(⌜res = (vals, self)⌝))
    | [], _ => by
      iintro _; unfold Thread.retagArrayValsLang
      dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
      imodintro; ipureintro; rfl
    | v :: vs, elem => by
      simp only [array_elems_valid]
      iintro ⟨Hv, Hvs⟩
      unfold Thread.retagArrayValsLang
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
      ihave H1 := iwp_retagValLang H_conc NoErrPost self env fn_entry init frame hstack v elem $$ Hv
      ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hvs H1
      iapply iwp_itree_mono $$ Hw1
      intro (v', self1); iintro ⟨%heq1, Hvs⟩; cases heq1
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
      ihave H2 := iwp_retagArrayValsLang H_conc NoErrPost self env fn_entry init frame hstack vs elem $$ Hvs
      iapply iwp_itree_mono $$ H2
      intro (vs', self2); iintro %heq2; cases heq2
      dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
      imodintro; ipureintro; rfl
  termination_by vals elem => (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

theorem iwp_evalStatement_validate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr) (fn_entry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env place).run
      (fun ((p, ty), th1) =>
        iprop(∃ (v : Value (BasicProvenance Unit)) (D : IProp GF),
          ⌜ty.Wf T env.prog ∧ Target.WidePtrWf T ∧
            (∃ init frame, th1.stack = init ++ [frame]) ∧
            (D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v ty).run (fun () => D))⌝ ∗
          place_pts T env p (.own 1) v ty ∗ D ∗
          (place_pts T env p (.own 1) v ty ∗ D -∗ Φ th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalStatementLang env (.Validate place fn_entry)).run Φ := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1); iintro ⟨%v, %D, %⟨hwf, hwide, ⟨init, frame, hstack⟩, hDeref⟩, Hp, HD, Hwand⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hld := iwp_placeLoad H_conc NoErrPost env p (.own 1) v ty D hwf hDeref $$ [Hp HD]
  · isplitl [Hp]
    · iexact Hp
    · iexact HD
  ihave Hwl := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hld
  iapply iwp_itree_mono $$ Hwl
  intro val0; iintro ⟨⟨%hval0, Hp', HD'⟩, Hwand⟩; subst val0
  icases (place_pts_decode T env p (.own 1) v ty hwf) $$ Hp' with ⟨%bs, ⟨_, _⟩, Hraw, Hv⟩
  icases (val_valid_dup T env v ty) $$ Hv with ⟨Hv1, Hv2⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hret := iwp_retagValLang H_conc NoErrPost th1 env fn_entry init frame hstack v ty $$ Hv1
  ihave Hwr := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(val_valid T env v ty ∗ place_pts_raw T env p (.own 1) bs ty ∗ D ∗
      (place_pts T env p (.own 1) v ty ∗ D -∗ Φ th1))) $$ [Hv2 Hraw HD' Hwand] Hret
  · isplitl [Hv2]
    · iexact Hv2
    · isplitl [Hraw]
      · iexact Hraw
      · isplitl [HD']
        · iexact HD'
        · iexact Hwand
  iapply iwp_itree_mono $$ Hwr
  intro (val1, th2); iintro ⟨%hret_eq, Hv2, Hraw', HD'', Hwand⟩; cases hret_eq
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hst := iwp_placeStore_raw hwide H_conc NoErrPost env p bs v ty hwf $$ [Hv2 Hraw']
  · isplitl [Hv2]
    · iexact Hv2
    · iexact Hraw'
  ihave Hws := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(D ∗ (place_pts T env p (.own 1) v ty ∗ D -∗ Φ th1))) $$ [HD'' Hwand] Hst
  · isplitl [HD'']
    · iexact HD''
    · iexact Hwand
  iapply iwp_itree_mono $$ Hws
  intro (); iintro ⟨Hp'', HD''', Hwand⟩
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand
  isplitl [Hp'']
  · iexact Hp''
  · iexact HD'''

theorem iwp_deinitLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (ty : Ty) (sz : Size) (al : Align)
    (hal : al.isAligned p.ptr.thin_pointer.addr = true)
    (hlaysz : ∃ align, ty.layout? T = some (.Sized sz align)) :
    place_pts_uninit T env p (.own 1) ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (deinitLang (M := BasicMem T) p.ptr.thin_pointer sz al).run
        (fun () => place_pts_uninit T env p (.own 1) ty) := by
  iintro Huninit
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(∃ old_bs, place_pts_raw T env p (.own 1) old_bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%old_bs, Hraw⟩
  icases (place_pts_raw_unfold T env p (.own 1) old_bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, Hinfo, Hslice⟩
  rcases hlaysz with ⟨align', hlay'⟩
  rw [hlay_opt] at hlay'; cases hlay'
  unfold deinitLang
  iapply (iwp_lang_triggerMem H_conc TermPost
    (.store p.ptr.thin_pointer (List.replicate sz.bytesNat .Uninit) al .None))
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr [Hinfo Hslice]; · ipureintro; exact hal
  by_cases hnil : List.replicate sz.bytesNat (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit)) = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by
      have := congrArg List.length hnil; simp [List.length_replicate] at this; exact this))
    ileft; isplitr [Hinfo Hslice]; · ipureintro; exact hnil
    subst hold_nil
    unfold place_pts_uninit place_pts_raw
    iexists []; iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
    iexists off; iexists sz; iexists align
    isplitr [Hinfo Hslice]; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
    isplitl [Hinfo]; · iexact Hinfo
    · iexact Hslice
  · icases (alloc_info_dup id kind base_addr alloc_sz alloc_al) $$ Hinfo with ⟨Hinfo1, Hinfo2⟩
    iright; isplitr [Hinfo1 Hinfo2 Hslice]; · ipureintro; exact hnil
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists old_bs
    isplitr [Hinfo1 Hinfo2 Hslice]; · ipureintro; exact ⟨hprov, hoff, hlen.trans List.length_replicate.symm⟩
    isplitl [Hinfo1]; · iexact Hinfo1
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    unfold place_pts_uninit place_pts_raw
    iexists (List.replicate sz.bytesNat .Uninit)
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al
    iexists off; iexists sz; iexists align
    isplitr [Hinfo2 Hslice']; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, List.length_replicate⟩
    isplitl [Hinfo2]; · iexact Hinfo2
    · iexact Hslice'

theorem iwp_evalStatement_deinit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env place).run
      (fun ((p, ty), th1) =>
        iprop(place_pts_uninit T env p (.own 1) ty ∗ (place_pts_uninit T env p (.own 1) ty -∗ Φ th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalStatementLang env (.Deinit place)).run Φ := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1); iintro ⟨Huninit, Hwand⟩
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(⌜p.aligned = true ∧ ∃ size align, ty.layout? T = some (.Sized size align) ∧ ty.layout T = .ret (.Sized size align)⌝ ∗
        place_pts_uninit T env p (.own 1) ty) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%hpa, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinf, Hsl⟩
      isplitr [Hinf Hsl]; · ipureintro; exact ⟨hpa, sz, al, h4, h5⟩
      iexists bs; iexists id; iexists kind; iexists ba; iexists asz; iexists aal; iexists off; iexists sz; iexists al
      isplitr [Hinf Hsl]; · ipureintro; exact ⟨hpa, h2, h3, h4, h5, h6, h7⟩
      isplitl [Hinf]; · iexact Hinf
      · iexact Hsl) $$ Huninit with ⟨⟨%hpa, %size, %align, %hlay_opt, %hlay_ret⟩, Huninit⟩
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
  have hl1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay_ret]; rfl
  have hl2 : (liftM (LayoutStrategy.expectSize (.Sized size align) "WF ensures deinits are sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  simp only [hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl1, pure_bind, hl2]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hd := iwp_deinitLang H_conc NoErrPost env p ty size Align.ONE hal1 ⟨align, hlay_opt⟩ $$ Huninit
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hd
  iapply iwp_itree_mono $$ Hw
  intro (); iintro ⟨Huninit', Hwand⟩
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand; iexact Huninit'

end StatementWP

section TerminatorAndStepWP

private theorem typedLoadLang_eq_of_layout_al {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (al : Align) (size : Size) (align : Align)
    (hlay : ty.layout T = .ret (.Sized size align)) :
    env.typedLoadLang ptr ty al .None =
      (triggerMem (.load ptr size al .None) >>= typedLoadCont env ty) := by
  unfold GlobalEnv.typedLoadLang typedLoadCont
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) ty) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized size align) "the callers ensure `ty` is sized") :
      LangStepM (BasicMem T) Size) = pure size := rfl
  rw [h1, pure_bind, h2, pure_bind]
  congr 1; funext bytes; congr 1
  · have hbeq : @instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _) =
        (inferInstance : BEq (BasicProvenance Unit)) :=
      beq_eq_of_lawful _ _ inferInstance instLawfulBEqBasicProv
    simp only [Memory.T, Memory.Provenance] at *
    rw [hbeq]
  · funext opt; cases opt <;> rfl

theorem iwp_typedLoadLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (D : IProp GF)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog)
    (hDeref : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang v ty).run (fun () => D)) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.typedLoadLang ptr ty al .None).run
        (fun res => iprop(⌜res = v⌝ ∗ place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ D)) := by
  iintro ⟨Hp, HD⟩
  icases (place_pts_decode T env { ptr := ptr.widen none, aligned := true } dq v ty hwf) $$ Hp with
    ⟨%bs, ⟨%henc, %hdec⟩, Hraw, Hv⟩
  icases (val_valid_dup T env v ty) $$ Hv with ⟨Hv_ck, Hv⟩
  ihave %hck := val_valid_checkValue env v ty $$ Hv_ck
  icases (place_pts_raw_unfold T env { ptr := ptr.widen none, aligned := true } dq bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, Hinfo, Hslice⟩
  rw [typedLoadLang_eq_of_layout_al env ptr ty al size align hlay_ret]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  have hload_wp : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_slice_pts (T := T) id off dq bs ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
        (triggerMem (M := BasicMem T) (.load ptr size al .None)).run
        (fun bs' => iprop(⌜bs' = bs⌝ ∗ alloc_slice_pts (T := T) id off dq bs)) := by
    iintro ⟨#Hi, Hs⟩
    iapply (iwp_lang_triggerMem H_conc NoErrPost)
    dsimp only [basicMem_iHandler, basicMem_handle, basicMem_load_spec]
    isplit; · ipureintro; exact hal
    by_cases hz : size.isZero = true
    · have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by simp [Size.isZero, Size.bytesNat] at hz ⊢; omega))
      ileft; isplit; · ipureintro; exact hz
      subst hbs_nil; isplit; · ipureintro; rfl
      iexact Hs
    · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
      iright; isplit; · ipureintro; exact hnz
      iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists dq; iexists bs
      isplit; · ipureintro; exact ⟨hprov, hoff, hlen⟩
      isplit; · iexact Hi
      isplitl [Hs]; · iexact Hs
      iintro Hs'; isplit; · ipureintro; rfl
      iexact Hs'
  icases (alloc_info_dup id kind base_addr alloc_sz alloc_al) $$ Hinfo with ⟨Hinfo1, Hinfo2⟩
  ihave Hld := hload_wp $$ [Hinfo1 Hslice]
  · isplitl [Hinfo1]
    · iexact Hinfo1
    · iexact Hslice
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(D ∗ alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗ val_valid T env v ty)) $$
    [HD Hinfo2 Hv] Hld
  · isplitl [HD]
    · iexact HD
    · isplitl [Hinfo2]
      · iexact Hinfo2
      · iexact Hv
  iapply iwp_itree_mono $$ Hw1
  intro bs'; iintro ⟨⟨%hbs_eq, Hslice'⟩, HD', Hinfo2, Hv⟩; subst hbs_eq
  rw [typedLoadCont_decode_some_run_eq env ty bs' v hdec hck]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (env.checkValueDerefLang v ty))
  ihave Hdf := hDeref $$ HD'
  have Hpts_of : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      val_valid T env v ty ∗ alloc_slice_pts (T := T) id off dq bs' ⊢@{IProp GF}
      place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty := by
    iintro ⟨#Hi', #Hv', Hsl⟩; unfold place_pts place_pts_raw
    iexists bs'; isplitr; · ipureintro; exact henc
    isplitl [Hsl]
    · iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists size; iexists align
      isplitr [Hsl]; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr [Hsl]
      · iexact Hi'
      · iexact Hsl
    · iexact Hv'
  ihave Hpts_res := Hpts_of $$ [Hinfo2 Hv Hslice']
  · isplitl [Hinfo2]
    · iexact Hinfo2
    · isplitl [Hv]
      · iexact Hv
      · iexact Hslice'
  ihave Hw2 := iwp_itree_frame_l (lang_iHandler T H_conc LeakPost) NoErrPost
    (env.checkValueDerefLang v ty).run
    (place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty) (fun () => D) $$ Hpts_res Hdf
  iapply iwp_itree_mono $$ Hw2
  intro (); iintro ⟨Hpts_f, HD_f⟩
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]; imodintro
  isplitr [Hpts_f HD_f]; · ipureintro; rfl
  isplitl [Hpts_f]
  · iexact Hpts_f
  · iexact HD_f

theorem iwp_typedLoadLang_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.typedLoadLang ptr ty al .None).run
        (fun res => iprop(⌜res = v⌝ ∗ place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty)) := by
  iintro Hp
  icases (show place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ⊢@{IProp GF}
      place_pts T env { ptr := ptr.widen none, aligned := true } dq v ty ∗ val_valid T env v ty from by
    unfold place_pts; iintro ⟨%bs, %henc, Hraw, #Hv⟩
    isplitl [Hraw]
    · iexists bs; isplitr; · ipureintro; exact henc
      isplitl [Hraw]
      · iexact Hraw
      · iexact Hv
    · iexact Hv) $$ Hp with ⟨Hp', Hv⟩
  ihave Hwp := iwp_typedLoadLang H_conc TermPost (LeakPost := LeakPost) env ptr al dq v ty (val_valid T env v ty) hal hwf
    (by
      iintro Hv'
      icases (val_valid_dup T env v ty) $$ Hv' with ⟨Hv1, Hv2⟩
      ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs H_conc NoErrPost env v ty hno $$ Hv1
      ihave Hfr := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ (val_valid T env v ty) $$ Hv2 Hdf
      iapply iwp_itree_mono $$ Hfr
      intro (); iintro ⟨_, Hv2'⟩; iexact Hv2') $$ [Hp' Hv]
  · isplitl [Hp']
    · iexact Hp'
    · iexact Hv
  iapply iwp_itree_mono $$ Hwp
  intro res; iintro ⟨%hres, Hp'', _⟩
  isplitr [Hp'']
  · ipureintro; exact hres
  · iexact Hp''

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
    change ITree.liftPanic (Functor.map Except.ok (Ty.encode T ty val)) = _; rw [henc]; rfl
  rw [h1, pure_bind]

theorem iwp_typedStoreLang_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (al : Align)
    (v : Value (BasicProvenance Unit)) (ty : Ty)
    (hal : al.isAligned ptr.addr = true) (hwf : ty.Wf T env.prog) :
    val_valid T env v ty ∗ place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.typedStoreLang ptr v ty al .None).run
        (fun () => place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty) := by
  iintro ⟨#Hv, Huninit⟩
  ihave %hisok := val_valid_isOk env v ty $$ Hv
  icases (val_valid_imp_ValueValid T env v ty) $$ Hv with ⟨%hvv, _⟩
  obtain ⟨new_bs, henc⟩ := ty_encode_exists T hwide env.prog ty v hwf hvv
  icases (show place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      iprop(∃ old_bs, place_pts_raw T env { ptr := ptr.widen none, aligned := true } (.own 1) old_bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Huninit with ⟨%old_bs, Hraw⟩
  icases (place_pts_raw_unfold T env { ptr := ptr.widen none, aligned := true } (.own 1) old_bs ty) $$ Hraw with
    ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
      ⟨%hpa, %hprov, %hoff, %hlay_opt, %hlay_ret, %halign, %hlen⟩, #Hinfo, Hslice⟩
  have hnew_len : new_bs.length = size.bytesNat :=
    Ty.encode_length env.prog ty v new_bs size align hwf hlay_opt ((runPanic_eq_ok_iff _ _).mpr henc)
  have hisok_lift : (liftM (ResultPanicM.isOk (env.checkValue v ty)) : LangStepM (BasicMem T) Bool) =
      Pure.pure true := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hisok]; rfl
  have hassert : (liftM (assertM true "trying to store ill-formed value for type") :
      LangStepM (BasicMem T) Unit) = pure () := rfl
  rw [typedStoreLang_eq_bind_enc_al env ptr v ty al new_bs henc, hisok_lift, pure_bind, hassert, pure_bind]
  iapply (iwp_lang_triggerMem H_conc TermPost (.store ptr new_bs al .None))
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr [Hslice]; · ipureintro; exact hal
  by_cases hnil : new_bs = []
  · have hold_nil : old_bs = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [← hnew_len, hnil]; rfl))
    ileft; isplitr [Hslice]; · ipureintro; exact hnil
    subst hnil hold_nil
    unfold place_pts place_pts_raw
    iexists []; isplitr [Hslice]; · ipureintro; exact henc
    isplitl [Hslice]
    · iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists size; iexists align
      isplitr [Hslice]; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hlen⟩
      isplitr
      · iexact Hinfo
      · iexact Hslice
    · iexact Hv
  · iright; isplitr [Hslice]; · ipureintro; exact hnil
    iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists old_bs
    isplitr [Hslice]; · ipureintro; exact ⟨hprov, hoff, hlen.trans hnew_len.symm⟩
    isplitr; · iexact Hinfo
    isplitl [Hslice]; · iexact Hslice
    iintro Hslice'
    unfold place_pts place_pts_raw
    iexists new_bs; isplitr [Hslice']; · ipureintro; exact henc
    isplitl [Hslice']
    · iexists id; iexists kind; iexists base_addr; iexists alloc_sz; iexists alloc_al; iexists off; iexists size; iexists align
      isplitr [Hslice']; · ipureintro; exact ⟨hpa, hprov, hoff, hlay_opt, hlay_ret, halign, hnew_len⟩
      isplitr
      · iexact Hinfo
      · iexact Hslice'
    · iexact Hv

theorem iwp_prepareForInplacePassingLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty) :
    place_pts_uninit T env p (.own 1) ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (env.prepareForInplacePassingLang p ty).run
        (fun () => place_pts_uninit T env p (.own 1) ty) := by
  iintro Huninit
  icases (show place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      iprop(⌜∃ size align, ty.layout? T = some (.Sized size align) ∧ ty.layout T = .ret (.Sized size align) ∧
        align.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ place_pts_uninit T env p (.own 1) ty) from by
      unfold place_pts_uninit place_pts_raw
      iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinf, Hsl⟩
      isplitr [Hinf Hsl]; · ipureintro; exact ⟨sz, al, h4, h5, h6⟩
      iexists bs; iexists id; iexists kind; iexists ba; iexists asz; iexists aal; iexists off; iexists sz; iexists al
      isplitr [Hinf Hsl]; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
      isplitl [Hinf]; · iexact Hinf
      · iexact Hsl) $$ Huninit with ⟨⟨%size, %align, %hlay_opt, %hlay_ret, %hal⟩, Huninit⟩
  unfold GlobalEnv.prepareForInplacePassingLang
  have h1 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized size align) := by
    change ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay_ret]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized size align)
      "WF ensures arguments and return types are sized") : LangStepM (BasicMem T) Size) = pure size := rfl
  have h3 : (liftM (LayoutStrategy.expectAlign (.Sized size align)
      "WF ensures arguments and return types are sized") : LangStepM (BasicMem T) Align) = pure align := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]
  iapply (iwp_deinitLang H_conc TermPost env p ty size align hal ⟨align, hlay_opt⟩)
  iexact Huninit

theorem iwp_evalTerminator_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self th' : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (block : BbName)
    (hjmp : self.jumpToBlock block = .ret th') :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (self.evalTerminatorLang env (.Goto block)).run
        (fun res => iprop(⌜res = th'⌝)) := by
  rw [evalTerminatorLang_goto]
  exact iwp_lang_liftPanic H_conc TermPost (self.jumpToBlock block) hjmp

theorem iwp_evalTerminator_goto_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (block : BbName) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env
          (.Goto block)).run
        (fun res => iprop(⌜res = ({ stack := [fr.jumpToBlock block], state := st, unwind_payloads := up } :
          Thread (BasicMem T))⌝)) := by
  rw [evalTerminatorLang_goto_singleton]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

theorem iwp_evalTerminator_switch {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2⌝ ∗ Φ th2))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalTerminatorLang env (.Switch value cases fallback)).run Φ := by
  iintro HP
  unfold Thread.evalTerminatorLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hval $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((val, _), th1); iintro ⟨%v, %th2, ⟨%hv, %hjmp⟩, HΦ⟩
  subst hv
  have h1 : (liftM (th1.jumpToBlock ((cases.get v).getD fallback)) : LangStepM (BasicMem T) (Thread (BasicMem T))) =
      pure th2 := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hjmp]; rfl
  dsimp only; rw [h1]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; iexact HΦ

theorem iwp_evalTerminator_call {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (callee : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (next_block unwind_block : Option BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env ret_expr).run
      (fun ((ret_place, ret_ty), th1) =>
        iprop(place_pts_uninit T env ret_place (.own 1) ret_ty ∗
          (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
            iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueLang env callee).run
              (fun ((callee_val, _), th2) => iprop(∃ callee_fn : Function,
                ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
                iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
                  (SpecList.mapStateM arguments th2 fun arg th => th.evalArgumentLang env arg).run
                  (fun (evalArgs, th3) =>
                    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
                      (th3.evalCallLang env callee_fn caller_conv evalArgs (ret_place, ret_ty)
                        next_block unwind_block).run Φ))))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalTerminatorLang env (.Call callee caller_conv arguments ret_expr next_block unwind_block)).run Φ := by
  iintro HP
  rw [evalTerminatorLang_call]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((ret_place, ret_ty), th1); iintro ⟨Huninit, Hwand⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hp := iwp_prepareForInplacePassingLang H_conc NoErrPost env ret_place ret_ty $$ Huninit
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hp
  iapply iwp_itree_mono $$ Hw
  intro (); iintro ⟨Huninit', Hwand⟩
  ihave Hcal := Hwand $$ Huninit'
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hcal
  intro ((callee_val, _), th2); iintro ⟨%callee_fn, %hfn, Hargs⟩
  have hfn_lift : (liftM (env.fnFromPtr callee_val) : LangStepM (BasicMem T) Function) = pure callee_fn := by
    change ITree.liftPanic (ExceptT.run (env.fnFromPtr callee_val)) = _; rw [hfn]; rfl
  dsimp only; rw [hfn_lift, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iexact Hargs

theorem iwp_lang_triggerConc {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (q : ConcReq (BasicMem T))
    (Φ : ConcResp q → IProp GF) :
    H_conc.handle q Φ ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (triggerConcLang (M := BasicMem T) q).run Φ := by
  unfold triggerConcLang liftThreadStep triggerConc ExceptT.run
  dsimp only [ExceptT.lift, ExceptT.mk, ITree.inl, ITree.trigger, ITree.bind, ITree.pure,
    Functor.map, Function.comp, iwp_itree, lang_iHandler, iHandler.sum]
  iintro Hh; imodintro
  iapply (H_conc.mono_ext q (fun r => fupd_intro (E := ⊤) (P := Φ r)))
  iexact Hh

private theorem place_pts_dup_val_valid {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF}
      iprop(place_pts T env p dq v ty ∗ val_valid T env v ty) := by
  unfold place_pts
  iintro ⟨%bs, %henc, Hraw, Hv⟩
  icases (val_valid_dup T env v ty) $$ Hv with ⟨Hv1, Hv2⟩
  isplitr [Hv2]
  · iexists bs; isplitr [Hraw Hv1]; · ipureintro; exact henc
    isplitl [Hraw]; · iexact Hraw
    · iexact Hv1
  · iexact Hv2

theorem iwp_evalTerminator_return_bottom_post {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost fr.teardownLocalsLang.run (fun () => Q))
    (hDeref : R ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang ret_val callee_ty).run (fun () => R)) :
    R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
      (Q -∗ H_conc.handle .finishBottomFrame (fun () => P)) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env .Return).run
        (fun th => iprop(⌜th = { stack := [], state := .Terminated, unwind_payloads := up }⌝ ∗ P)) := by
  iintro ⟨HR, Hpts, Hconc⟩
  rw [evalTerminatorLang_return_bottom fr st up env callee_ty callee_lay align ret_local_ptr hpop hret hlay hal_exp hloc]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hld := iwp_typedLoadLang H_conc NoErrPost env ret_local_ptr align dq ret_val callee_ty R hal hwf hDeref $$
    [Hpts HR]
  · isplitl [Hpts]
    · iexact Hpts
    · iexact HR
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hconc Hld
  iapply iwp_itree_mono $$ Hw1
  intro _; iintro ⟨⟨_, Hpts', HR⟩, Hconc⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Htd := htear $$ [HR Hpts']
  · isplitl [HR]
    · iexact HR
    · iexact Hpts'
  ihave Hw2 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hconc Htd
  iapply iwp_itree_mono $$ Hw2
  intro (); iintro ⟨HQ, Hconc⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerConc H_conc NoErrPost .finishBottomFrame)
  ihave Hfin := Hconc $$ HQ
  istop
  refine H_conc.mono_ext .finishBottomFrame fun _ => ?_
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro HP; imodintro; isplitr [HP]; · ipureintro; rfl
  iexact HP

theorem iwp_evalTerminator_return_bottom {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (callee_ty : Ty) (callee_lay : LayoutStrategy)
    (align : Align) (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (ret_val : Value (BasicProvenance Unit))
    (R Q : IProp GF)
    (hpop : fr.stack_pop_action = .BottomOfStack)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hlay : callee_ty.layout T = .ret callee_lay)
    (hal_exp : callee_lay.expectAlign "the return value is a local and thus sized" = .ret align)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hal : align.isAligned ret_local_ptr.addr = true)
    (hwf : callee_ty.Wf T env.prog)
    (htear : R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost fr.teardownLocalsLang.run (fun () => Q))
    (hDeref : R ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang ret_val callee_ty).run (fun () => R)) :
    R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
      (Q -∗ H_conc.handle .finishBottomFrame
        (fun () => iprop(emp))) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env .Return).run
        (fun th => iprop(⌜th = { stack := [], state := .Terminated, unwind_payloads := up }⌝)) := by
  iintro Hpre
  ihave H := iwp_evalTerminator_return_bottom_post H_conc TermPost (LeakPost := LeakPost)
    fr st up env callee_ty callee_lay align ret_local_ptr dq ret_val R Q iprop(emp)
    hpop hret hlay hal_exp hloc hal hwf htear hDeref $$ Hpre
  iapply iwp_itree_mono $$ H
  intro th; iintro ⟨%hth, _⟩; ipureintro; exact hth

theorem iwp_evalTerminator_return_backToCaller {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost fr.teardownLocalsLang.run (fun () => Q))
    (hDeref : R ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (env.checkValueDerefLang ret_val callee_ty).run (fun () => R)) :
    R ∗ place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } dq ret_val callee_ty ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (({ stack := caller_rest ++ [caller_fr, fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .Return).run
        (fun th => iprop(⌜th = th'⌝ ∗ Q ∗
          place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty)) := by
  iintro ⟨HR, Hpts, Hdst⟩
  rw [evalTerminatorLang_return_backToCaller caller_fr fr caller_rest st up env nb ub caller_ret_ptr
    ret_local_ptr callee_ty callee_lay align hpop hret hlay hal_exp hloc]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hld := iwp_typedLoadLang H_conc NoErrPost env ret_local_ptr align dq ret_val callee_ty R hal_src hwf hDeref $$
    [Hpts HR]
  · isplitl [Hpts]
    · iexact Hpts
    · iexact HR
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hdst Hld
  iapply iwp_itree_mono $$ Hw1
  intro rv; iintro ⟨⟨%hrv, Hpts', HR⟩, Hdst⟩; subst rv
  icases (place_pts_dup_val_valid env _ dq ret_val callee_ty) $$ Hpts' with ⟨Hpts', Hv⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Htd := htear $$ [HR Hpts']
  · isplitl [HR]
    · iexact HR
    · iexact Hpts'
  ihave Hw2 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ (iprop(val_valid T env ret_val callee_ty ∗ _)) $$
    [Hv Hdst] Htd
  · isplitl [Hv]
    · iexact Hv
    · iexact Hdst
  iapply iwp_itree_mono $$ Hw2
  intro (); iintro ⟨HQ, Hv, Hdst⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hst := iwp_typedStoreLang_uninit hwide H_conc NoErrPost env caller_ret_ptr align ret_val callee_ty
    hal_dst hwf $$ [Hv Hdst]
  · isplitl [Hv]
    · iexact Hv
    · iexact Hdst
  ihave Hw3 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ HQ Hst
  iapply iwp_itree_mono $$ Hw3
  intro (); iintro ⟨Hdst', HQ⟩
  have hjmp_run : (liftM (({ stack := caller_rest ++ [caller_fr], state := st, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb) : LangStepM (BasicMem T) (Thread (BasicMem T))).run = .ret (.ok th') := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hjmp]; rfl
  rw [hjmp_run]; dsimp only [iwp_itree]; imodintro
  isplitr [HQ Hdst']; · ipureintro; rfl
  isplitl [HQ]; · iexact HQ
  · iexact Hdst'

theorem iwp_evalTerminator_intrinsic {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env ret_expr).run
      (fun ((ret_place, ret_ty), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run
          (fun (evalArgs, th2) =>
            iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run
              (fun (value, th3) =>
                iprop(∃ th4, ⌜ret_ty.Wf T env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
                  val_valid T env value ret_ty ∗
                  place_pts_uninit T env ret_place (.own 1) ret_ty ∗
                  (place_pts T env ret_place (.own 1) value ret_ty -∗ Φ th4)))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalTerminatorLang env (.Intrinsic intrinsic arguments ret_expr (some nb))).run Φ := by
  iintro HP
  rw [evalTerminatorLang_intrinsic]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hstep $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((ret_place, ret_ty), th1); iintro Hargs
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hargs
  intro (evalArgs, th2); iintro Hintr
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ Hintr
  intro (value, th3); iintro ⟨%th4, ⟨%hwf, %hjmp⟩, Hv, Huninit, Hwand⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hst := iwp_placeStore_uninit hwide H_conc NoErrPost env ret_place value ret_ty hwf $$ [Hv Huninit]
  · isplitl [Hv]; · iexact Hv
    · iexact Huninit
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Hst
  iapply iwp_itree_mono $$ Hw
  intro (); iintro ⟨Hpts, Hwand⟩
  have hjmp_run : (liftM (th3.jumpToBlock nb) : LangStepM (BasicMem T) (Thread (BasicMem T))).run = .ret (.ok th4) := by
    change ITree.liftPanic (Functor.map Except.ok _) = _; rw [hjmp]; rfl
  rw [hjmp_run]; dsimp only [iwp_itree]; imodintro
  iapply Hwand; iexact Hpts

theorem iwp_evalIntrinsic_allocate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (sizeBytes alignBytes : Int) (szTy alTy : Ty) (ptr_ty : PtrType)
    (size : Size) (align : Align)
    (hsb : Size.fromBytes sizeBytes = some size)
    (hab : Align.fromBytes alignBytes = some align)
    (hmk : ptr_ty.metaKind = .None)
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .Allocate
          [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] (.Ptr ptr_ty)).run
        (fun res => iprop(∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            res = (.Ptr (({ addr := addr, provenance := some (id, ()) } :
              ThinPointer (BasicProvenance Unit)).widen none), self)⌝ ∗
          alloc_info (T := T) id .Heap addr size align ∗
          alloc_alive (T := T) id .Heap size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit))) := by
  iintro _
  rw [evalIntrinsicLang_allocate self env sizeBytes alignBytes szTy alTy ptr_ty size align hsb hab hmk]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerMem H_conc NoErrPost)
  dsimp only [basicMem_iHandler, basicMem_handle]
  isplit; · ipureintro; exact hsz
  iintro %id %addr %hb Hinfo Hfree Hslice
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iexists id; iexists addr
  isplitr [Hinfo Hfree Hslice]; · ipureintro; exact ⟨hb.1, hb.2.1, hb.2.2, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  · iexact Hslice

theorem iwp_evalIntrinsic_deallocate {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .Deallocate
          [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] unitTy).run
        (fun res => iprop(⌜res = (unitValue, self)⌝)) := by
  iintro ⟨Hinfo, Hfree, Hslice⟩
  rw [evalIntrinsicLang_deallocate self env ptr sizeBytes alignBytes ptrTy szTy alTy size align hsb hab]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerMem H_conc NoErrPost)
  dsimp only [basicMem_iHandler, basicMem_handle]
  iexists id; iexists bs
  isplitr [Hinfo Hfree Hslice]; · ipureintro; exact ⟨hprov, hlen⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  isplitl [Hslice]; · iexact Hslice
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; ipureintro; rfl

theorem iwp_evalIntrinsic_expose {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .PointerExposeProvenance [(.Ptr (ptr.widen none), ptrTy)]
          (.Int { signed := .Unsigned, size := Target.ptrSize T })).run
        (fun res => iprop(⌜res = (.Int ptr.addr, self)⌝ ∗
          match ptr.provenance with | none => emp | some p => is_exposed p)) := by
  iintro _
  erw [evalIntrinsicLang_pointerExposeProvenance self env ptr ptrTy]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply (iwp_lang_triggerCast H_conc NoErrPost)
  dsimp only [basicMem_iHandler, basicMem_handle]
  cases hp : ptr.provenance with
  | none =>
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; isplit; · ipureintro; rfl
    · itrivial
  | some p =>
    iintro Hexp
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; isplitr [Hexp]; · ipureintro; rfl
    · iexact Hexp

theorem iwp_evalIntrinsic_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) (ret_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(TermPost .MachineStop ∧ LeakPost) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .Exit args ret_ty).run Φ := by
  iintro Hpre
  rw [evalIntrinsicLang_exit]
  unfold GlobalEnv.exitLang throwMachineStop
  rw [bind_assoc]
  iapply (iwp_itree_bind (lang_iHandler T H_conc LeakPost) TermPost (triggerMem .leakCheck))
  iapply (iwp_lang_triggerMem H_conc TermPost .leakCheck)
  dsimp only [basicMem_iHandler, basicMem_handle]
  isplit
  · dsimp only [throw, throwThe, MonadExceptOf.throw, ExceptT.pure, Pure.pure, ITree.pure,
      ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.bind, iwp_itree]
    imodintro
    iapply BI.and_elim_l $$ Hpre
  · iapply BI.and_elim_r $$ Hpre

private theorem liftSpecLang_evalPrint_eq {T : Type} [Target T]
    (stream : DynWrite) (args : SpecList (Value (BasicProvenance Unit) × Ty)) :
    (liftSpecLang (M := BasicMem T) (GlobalEnv.evalPrint stream args)).run =
      ITree.inl (ITree.inl (GlobalEnv.evalPrint stream args).run) := rfl

def evalPrintOutput : SpecList (Value (BasicProvenance Unit) × Ty) → String
  | [] => ""
  | (.Int i, _) :: tl => toString i ++ "\n" ++ evalPrintOutput tl
  | (.Bool b, _) :: tl => (if b = true then "true\n" else "false\n") ++ evalPrintOutput tl
  | _ :: tl => evalPrintOutput tl

private theorem iwp_evalPrint_aux {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (stream : DynWrite)
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hargs : ∀ p ∈ args, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))
    (s : String) :
    output_is stream s ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (ITree.inl (ITree.inl (GlobalEnv.evalPrint stream args).run))
        (fun () => output_is stream (s ++ evalPrintOutput args)) := by
  induction args generalizing s with
  | nil =>
    unfold GlobalEnv.evalPrint evalPrintOutput
    simp only [List.forIn_nil, Bind.bind, ExceptT.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure,
      ITree.pure, ITree.bind, ExceptT.run, ExceptT.mk, ITree.inl, String.append_empty]
    dsimp only [iwp_itree]; iintro Hs; imodintro; iexact Hs
  | cons hd tl ih =>
    have hhd := hargs hd (by simp)
    have htl : ∀ p ∈ tl, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b) := fun p hp => hargs p (by simp [hp])
    rcases hd with ⟨arg, ty⟩
    have run_write : ∀ (text : String),
        (GlobalEnv.evalPrint stream ((arg, ty) :: tl)).run =
          ITree.vis (MiniRustReq.write stream text) (fun _ => (GlobalEnv.evalPrint stream tl).run) →
        evalPrintOutput ((arg, ty) :: tl) = text ++ evalPrintOutput tl →
        output_is stream s ⊢
          iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
            (ITree.inl (ITree.inl (GlobalEnv.evalPrint stream ((arg, ty) :: tl)).run))
            (fun () => output_is stream (s ++ evalPrintOutput ((arg, ty) :: tl))) := by
      intro text hstep hout
      rw [hstep, hout]
      dsimp only [ITree.inl, iwp_itree]
      have hlang_base : ∀ Ψ,
          (lang_iHandler T H_conc LeakPost).handle
            (Sum.inl (Sum.inl (MiniRustReq.write stream text))) Ψ =
            (base_iHandler (BasicProvenance Unit)).handle (MiniRustReq.write stream text) Ψ := fun _ => rfl
      rw [hlang_base]
      let Φ : Unit → IProp GF := fun () =>
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
          (ITree.inl (ITree.inl (GlobalEnv.evalPrint stream tl).run))
          (fun () => output_is stream (s ++ (text ++ evalPrintOutput tl)))
      have mp_ent : ∀ (A B C : IProp GF), (⊢ A -∗ B -∗ C) → (⊢ B) → (A ⊢ C) := by
        intro A B C h1 h2
        iintro Ha
        ihave H1 := h1
        ihave H2 := h2
        ihave H3 := H1 $$ Ha H2
        iexact H3
      have hcont : ⊢@{IProp GF} output_is stream (s ++ text) ={⊤}=∗ Φ () := by
        iintro Hs'; imodintro
        dsimp only [Φ]
        rw [← String.append_assoc]
        iapply (ih htl (s ++ text)) $$ Hs'
      have hstep_ent := mp_ent _ _ _ (base_iHandler_write (BasicProvenance Unit) stream s text Φ) hcont
      exact hstep_ent.trans fupd_intro
    rcases hhd with ⟨i, hi⟩ | ⟨b, hb⟩
    · dsimp only at hi; subst hi
      refine run_write (toString i ++ "\n") ?_ rfl
      unfold GlobalEnv.evalPrint
      rw [List.forIn_cons]
      simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, DynWrite.writeStr,
        Bind.bind, ExceptT.bind, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk,
        Functor.map, ITree.pure, ITree.bind]
      rfl
    · dsimp only at hb; subst hb
      refine run_write (if b = true then "true\n" else "false\n") ?_ rfl
      unfold GlobalEnv.evalPrint
      rw [List.forIn_cons]
      simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, DynWrite.writeStr,
        Bind.bind, ExceptT.bind, Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk,
        Functor.map, ITree.pure, ITree.bind]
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
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hargs : ∀ p ∈ args, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))
    (s : String) :
    output_is env.stdout s ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .PrintStdout args unitTy).run
        (fun res => iprop(⌜res = (unitValue, self)⌝ ∗
          output_is env.stdout (s ++ evalPrintOutput args))) := by
  iintro Hs
  rw [evalIntrinsicLang_printStdout]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  rw [liftSpecLang_evalPrint_eq]
  ihave Hpr := iwp_evalPrint_aux H_conc NoErrPost (LeakPost := LeakPost) env.stdout args hargs s $$ Hs
  iapply iwp_itree_mono $$ Hpr
  intro (); iintro Hs'
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; isplitr [Hs']; · ipureintro; rfl
  · iexact Hs'

theorem iwp_evalIntrinsic_printStderr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hargs : ∀ p ∈ args, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))
    (s : String) :
    output_is env.stderr s ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .PrintStderr args unitTy).run
        (fun res => iprop(⌜res = (unitValue, self)⌝ ∗
          output_is env.stderr (s ++ evalPrintOutput args))) := by
  iintro Hs
  rw [evalIntrinsicLang_printStderr]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  rw [liftSpecLang_evalPrint_eq]
  ihave Hpr := iwp_evalPrint_aux H_conc NoErrPost (LeakPost := LeakPost) env.stderr args hargs s $$ Hs
  iapply iwp_itree_mono $$ Hpr
  intro (); iintro Hs'
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; isplitr [Hs']; · ipureintro; rfl
  · iexact Hs'

private theorem mutateCurFrame_nextStmt_eq {M : Type} [Memory M]
    (th : Thread M) (init : List (StackFrame M)) (fr : StackFrame M)
    (hstack : th.stack = init ++ [fr]) :
    (th.mutateCurFrame (m := PanicM) fun fr' => pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })) =
      .ret ((), { th with stack := init ++ [{ fr with next_stmt := fr.next_stmt + 1 }] }) := by
  unfold Thread.mutateCurFrame
  have hne : (init ++ [fr]).isEmpty = false := by cases init <;> rfl
  rw [hstack]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold SpecList.mutateAtM SpecList.len
  rw [list_indexAtM_append_singleton]
  simp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure, list_set_append_singleton,
    liftM, MonadLiftT.monadLift]

theorem iwp_stepLang_stmt_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (heval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalStatementLang env stmt).run
      (fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1]⌝ ∗
        Φ { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run Φ := by
  iintro HP
  rw [Thread.stepLang_stmt_singleton fr st up env blk stmt hblk hne hstmt]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := heval $$ HP
  iapply iwp_itree_mono $$ H1
  intro th1; iintro ⟨%init1, %fr1, %hstack, HΦ⟩
  have hmut : (liftM (th1.mutateCurFrame (m := PanicM) fun fr' =>
      pure ((), { fr' with next_stmt := fr'.next_stmt + 1 })) :
      LangStepM (BasicMem T) (Unit × Thread (BasicMem T))) =
      pure ((), { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }) := by
    change ITree.liftPanic (Functor.map Except.ok _) = _
    rw [mutateCurFrame_nextStmt_eq th1 init1 fr1 hstack]; rfl
  rw [hmut, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; iexact HΦ

theorem iwp_stepLang_terminator_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hterm : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).evalTerminatorLang env
        blk.terminator).run Φ) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run Φ := by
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

/-- End-to-end fractional `alloc_alive` split/recombine demo: loads `r : &mut i32` via one half of `alloc_alive`, mutates `*r` via full `place_pts`, recombines both halves, and deallocates the heap allocation. -/
theorem iwp_demo_mutRef_load_store_dealloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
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
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (do
          let loaded ← env.placeLoadLang p_ref demoMutI32RefTy
          let deref_ptr ← match loaded with
            | .Ptr ptr => pure ptr
            | _ => liftM (specPanic "not a pointer")
          env.placeStoreLang { ptr := deref_ptr, aligned := true } (.Int new_v) demoI32Ty
          let (_, th1) ← self.evalIntrinsicLang env .Deallocate
            [(.Ptr (r_thin.widen none), demoMutI32RefTy), (.Int 4, szTy), (.Int 4, alTy)] unitTy
          return th1).run
        (fun th => iprop(⌜th = self⌝ ∗
          place_pts T env p_ref (.own 1) (.Ptr (r_thin.widen none)) demoMutI32RefTy)) := by
  iintro ⟨Hinfo, Halive, Hpref, Hpval⟩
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
  icases (alloc_info_dup id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 }) $$ Hinfo with ⟨Hinfo1, Hinfo2⟩
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (env.placeLoadLang p_ref demoMutI32RefTy))
  let D : IProp GF := iprop(alloc_info (T := T) id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } ∗
    alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half))
  have hDeref : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (env.checkValueDerefLang (.Ptr (r_thin.widen none)) demoMutI32RefTy).run (fun () => D) := by
    unfold demoMutI32RefTy
    iapply (iwp_checkValueDerefLang_ptr H_conc NoErrPost env (r_thin.widen none) (.Ref .Mutable demoMutI32Pointee) D (fun () => D))
    iintro ⟨Hi, Ha⟩
    icases (alloc_info_dup id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 }) $$ Hi with ⟨Hi1, Hi2⟩
    ihave Hal' := iwp_checkPtrDerefLang_alive H_conc NoErrPost env (r_thin.widen none)
      (.Ref .Mutable demoMutI32Pointee) demoMutI32Pointee (Size.fromBytesConst 4)
      id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } (.own (1 : Qp).half)
      rfl rfl hprov (by simp [ThinPointer.widen]) (by simp [ThinPointer.widen, Size.bytes]) $$ [Hi1 Ha]
    · isplitl [Hi1]
      · iexact Hi1
      · iexact Ha
    ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hi2 Hal'
    iapply iwp_itree_mono $$ Hw
    intro (); iintro ⟨Ha', Hi2'⟩
    isplitl [Hi2']
    · iexact Hi2'
    · iexact Ha'
  ihave Hld := iwp_placeLoad H_conc NoErrPost env p_ref (.own 1) (.Ptr (r_thin.widen none))
    demoMutI32RefTy D hwf_ref hDeref $$ [Hpref Hinfo1 Halive1]
  · isplitl [Hpref]
    · iexact Hpref
    · isplitl [Hinfo1]
      · iexact Hinfo1
      · iexact Halive1
  ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(alloc_info (T := T) id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } ∗
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half) ∗
      place_pts T env { ptr := r_thin.widen none, aligned := true } (.own 1) (.Int old_v) demoI32Ty)) $$
    [Hinfo2 Halive2 Hpval] Hld
  · isplitl [Hinfo2]
    · iexact Hinfo2
    · isplitl [Halive2]
      · iexact Halive2
      · iexact Hpval
  iapply iwp_itree_mono $$ Hw1
  intro loaded; iintro ⟨⟨%hloaded, Hpref', Hinfo1, Halive1⟩, Hinfo2, Halive2, Hpval⟩; subst hloaded
  dsimp only; rw [pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  have Hvnew : (⊢@{IProp GF} val_valid T env (.Int new_v) demoI32Ty) := by
    simp only [demoI32Ty]; unfold val_valid; dsimp only; ipureintro; exact hnew
  ihave Hst := iwp_placeStore hwide H_conc NoErrPost env { ptr := r_thin.widen none, aligned := true }
    (.Int old_v) (.Int new_v) demoI32Ty hwf_i32 $$ [Hpval]
  · isplitr [Hpval]
    · iapply Hvnew
    · iexact Hpval
  ihave Hw2 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(place_pts T env p_ref (.own 1) (.Ptr (r_thin.widen none)) demoMutI32RefTy ∗
      alloc_info (T := T) id .Heap r_thin.addr (Size.fromBytesConst 4) { log2 := 2 } ∗
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half) ∗
      alloc_alive (T := T) id .Heap (Size.fromBytesConst 4) (.own (1 : Qp).half))) $$
    [Hpref' Hinfo2 Halive1 Halive2] Hst
  · isplitl [Hpref']
    · iexact Hpref'
    · isplitl [Hinfo2]
      · iexact Hinfo2
      · isplitl [Halive1]
        · iexact Halive1
        · iexact Halive2
  iapply iwp_itree_mono $$ Hw2
  intro (); iintro ⟨Hpval', Hpref', Hinfo2, Halive1, Halive2⟩
  icases (place_pts_decode T env { ptr := r_thin.widen none, aligned := true } (.own 1)
    (.Int new_v) demoI32Ty hwf_i32) $$ Hpval' with ⟨%bs, _, Hraw, _⟩
  icases (place_pts_raw_unfold T env { ptr := r_thin.widen none, aligned := true } (.own 1)
    bs demoI32Ty) $$ Hraw with
    ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al',
      ⟨_, %hprov', %hoff', %hlay', _, _, %hlen'⟩, Hinfo', Hslice⟩
  have hid : id' = id := by dsimp only [ThinPointer.widen] at hprov'; rw [hprov] at hprov'; cases hprov'; rfl
  subst id'
  icases (alloc_info_dup id kind' ba' asz' aal') $$ Hinfo' with ⟨Hinfo_a, Hinfo_de⟩
  ihave %hagree := alloc_info_agree (T := T) id kind' .Heap ba' r_thin.addr asz' (Size.fromBytesConst 4)
    aal' { log2 := 2 } $$ Hinfo_a Hinfo2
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
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hde := iwp_evalIntrinsic_deallocate H_conc NoErrPost self env r_thin 4 4 demoMutI32RefTy szTy alTy
    (Size.fromBytesConst 4) { log2 := 2 } id bs rfl (by decide) hprov hlen' $$ [Hinfo_de Halive Hslice]
  · isplitl [Hinfo_de]
    · iexact Hinfo_de
    · isplitl [Halive]
      · iexact Halive
      · iexact Hslice
  ihave Hw3 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hpref' Hde
  iapply iwp_itree_mono $$ Hw3
  intro (_, th1); iintro ⟨%hres, Hpref''⟩; cases hres
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  isplitr [Hpref'']
  · ipureintro; rfl
  · iexact Hpref''

end DemoMutRefSplit

end MiniRust.Iris
