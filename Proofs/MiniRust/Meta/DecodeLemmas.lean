import Proofs.MiniRust.Meta.EnumWf

namespace MiniRust

open Specr

section DecodeHelpers

private theorem opt_bind_some' {E : EffectSig} {α β : Type}
    (t : OptionM E α) (a : α) (f : α → OptionM E β)
    (ht : OptionT.run t = ITree.ret (some a)) :
    OptionT.run (t >>= f) = OptionT.run (f a) := by
  simp only [OptionT.run_bind, ht, Option.elimM]; rfl

private theorem opt_lift_ret' {E : EffectSig} {α : Type} (t : ITree E α) (a : α)
    (ht : t = ITree.ret a) :
    OptionT.run (liftM t : OptionM E α) = ITree.ret (some a) := by
  simp [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
    Bind.bind, ITree.bind, ht, pure, ITree.pure]

private theorem optionT_run_bind_eq_ret {α β : Type}
    (t : OptionM PanicSig α) (f : α → OptionM PanicSig β) (b : β)
    (h : OptionT.run (t >>= f) = ITree.ret (some b)) :
    ∃ a, OptionT.run t = ITree.ret (some a) ∧ OptionT.run (f a) = ITree.ret (some b) := by
  rw [OptionT.run_bind] at h
  obtain ⟨oa, hta, hfa⟩ := panic_bind_eq_ret _ _ _ h
  cases oa with
  | none => simp [pure, ITree.pure] at hfa
  | some a => exact ⟨a, hta, hfa⟩

private theorem optionT_run_lift_eq_ret {α : Type} (t : ITree PanicSig α) (a : α)
    (h : OptionT.run (liftM t : OptionM PanicSig α) = ITree.ret (some a)) :
    t = ITree.ret a := by
  simp only [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk] at h
  obtain ⟨x, hx, hret⟩ := panic_bind_eq_ret _ _ _ h
  simp only [pure, ITree.pure, ITree.ret.injEq, Option.some.injEq] at hret
  subst hret
  exact hx

private theorem optionT_run_mk_eq_ret {α : Type} (t : ITree PanicSig (Option α)) (a : α)
    (h : OptionT.run (OptionT.mk t : OptionM PanicSig α) = ITree.ret (some a)) :
    t = ITree.ret (some a) := h

private theorem optionT_run_pure_eq {α : Type} (a b : α)
    (h : OptionT.run (pure a : OptionM PanicSig α) = ITree.ret (some b)) : a = b := by
  change (ITree.ret (some a) : ITree PanicSig (Option α)) = ITree.ret (some b) at h
  exact Option.some.inj (ITree.ret.inj h)

private theorem optionT_run_pure_self {α : Type} (a : α) :
    OptionT.run (pure a : OptionM PanicSig α) = ITree.ret (some a) := rfl

theorem Ty.layout_ret_of_wf {T : Type} [Target T] {prog : Program} {ty : Ty} {lay : LayoutStrategy}
    (hwf : ty.Wf T prog) (h : ty.layout T = ITree.ret lay) :
    ty.layout? T = some lay := by
  have hwf' : ty.checkWf T prog = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : ty.checkWf T prog with
    | ok _ => rfl
    | error _ => simp [hc, Except.isOk, Except.toBool] at hwf
  cases hlay? : ty.layout? T with
  | some lay' =>
    have h' := Ty.layout_eq_ret_of_layout? T ty lay' hlay?
    rw [h] at h'
    cases h'; rfl
  | none =>
    exfalso
    have hcontra : ∀ (ty0 : Ty), ty0.layout? T = none →
        (do
          let some layout := ty0.layout? T | throwWf "Type: invalid layout"
          layout.checkWf T prog
          layout.checkAligned
          ensureWfPure (layout.metaKind == ty0.metaKind)
            "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok () → False := by
      intro ty0 h0 hdo
      rw [h0] at hdo
      cases hdo
    cases ty with
    | Int _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      exact hcontra _ hlay? h1
    | Bool =>
      unfold Ty.checkWf at hwf'
      exact hcontra _ hlay? hwf'
    | Ptr _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      exact hcontra _ hlay? h1
    | PatternedPrim inner pat =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      cases inner with
      | Int _ =>
        cases pat with
        | PatternedInt _ =>
          obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
          exact hcontra _ hlay? h2
        | PatternedPtrNonNull =>
          obtain ⟨_, hbad, _⟩ := wf_bind_ok _ _ _ h1
          cases hbad
      | Ptr ptr_ty =>
        cases ptr_ty <;> cases pat <;> dsimp only at h1 <;>
          first
          | (obtain ⟨_, hbad, _⟩ := wf_bind_ok _ _ _ h1; cases hbad; done)
          | (obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1; exact hcontra _ hlay? h2)
      | _ =>
        obtain ⟨_, hbad, _⟩ := wf_bind_ok _ _ _ h1
        cases hbad
    | Tuple _ head _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
      obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
      obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, h5⟩ := wf_bind_ok _ _ _ h4; exact hcontra _ hlay? h5
      · exact hcontra _ hlay? h4
    | Array elem _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
      dsimp only at h2
      split at h2
      · obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2; exact hcontra _ hlay? h3
      · obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2; exact hcontra _ hlay? h3
    | Slice elem =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      dsimp only at h1
      split at h1
      · obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1; exact hcontra _ hlay? h2
      · obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1; exact hcontra _ hlay? h2
    | Union _ _ _ _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
      obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
      exact hcontra _ hlay? h3
    | Enum _ _ _ _ _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
      obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
      obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
      obtain ⟨_, _, h5⟩ := wf_bind_ok _ _ _ h4
      exact hcontra _ hlay? h5
    | TraitObject _ =>
      unfold Ty.checkWf at hwf'
      obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
      exact hcontra _ hlay? h1

private theorem mapM_data_length' {Prov : Type} :
    ∀ (bs : SpecList (AbstractByte Prov)) (ds : List UInt8),
      bs.mapM AbstractByte.data = some ds → ds.length = bs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by rw [List.mapM_nil] at h; cases h
  | _ :: _, [], h => by
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h
    split at h <;> simp at h
    split at h <;> simp at h
  | b :: rest, d :: ds, h => by
    simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at h
    cases hd : AbstractByte.data b <;> rw [hd] at h <;> simp at h
    cases hm : rest.mapM AbstractByte.data <;> rw [hm] at h <;> simp at h
    rcases h with ⟨rfl, rfl⟩
    simp [mapM_data_length' rest _ hm]

private def foldAccU8' (acc : Int) (b : UInt8) : Int :=
  acc * 256 + Int.ofNat b.toNat

theorem decodeIntBytes_to_unsigned (T : Type) [Target T] {Prov : Type}
    (ity : IntType) (sub : SpecList (AbstractByte Prov)) (val : Int)
    (hpos : 0 < ity.size.raw)
    (hdec : OptionT.run (decodeIntBytes T ity sub) = ITree.ret (some val)) :
    ity.canRepresent val = true ∧
    OptionT.run (decodeIntBytes T ⟨.Unsigned, ity.size⟩ sub) =
      ITree.ret (some (toUnsignedVal ity val)) ∧
    0 ≤ toUnsignedVal ity val ∧ toUnsignedVal ity val < intMod ity.size := by
  unfold decodeIntBytes at hdec
  dsimp only at hdec
  by_cases hlen : (SpecList.len sub != ity.size.bytes) = true
  · simp only [hlen, ↓reduceIte, OptionT.run_bind] at hdec
    cases hdec
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
    have hblen : sub.length = ity.size.raw := by
      have hbeq : (SpecList.len sub == ity.size.bytes) = true := by
        cases h : (SpecList.len sub == ity.size.bytes) <;> simp_all [bne]
      exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
    change OptionT.run ((OptionT.mk (pure (sub.mapM AbstractByte.data))) >>=
      (fun bytes_data => OptionT.lift ((Target.endianness T).decode ity.signed bytes_data))) =
      ITree.ret (some val) at hdec
    cases hmap : sub.mapM AbstractByte.data with
    | none =>
      rw [hmap] at hdec
      simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, Option.elim] at hdec
      cases hdec
    | some bytes_data =>
      have hdlen : bytes_data.length = ity.size.raw := by
        rw [← hblen]; exact mapM_data_length' sub bytes_data hmap
      have holen : (match Target.endianness T with
          | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data).length = ity.size.raw := by
        cases Target.endianness T <;> simp [hdlen]
      cases hord : (match Target.endianness T with
          | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data) with
      | nil => rw [hord] at holen; simp at holen; omega
      | cons first tail =>
        let u := tail.foldl (fun acc (b : UInt8) => acc * 256 + Int.ofNat b.toNat) (Int.ofNat first.toNat)
        have hdec_u : OptionT.run (decodeIntBytes T ⟨.Unsigned, ity.size⟩ sub) = ITree.ret (some u) := by
          unfold decodeIntBytes
          simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          change OptionT.run ((OptionT.mk (pure (sub.mapM AbstractByte.data))) >>=
            (fun bd => OptionT.lift ((Target.endianness T).decode .Unsigned bd))) = _
          rw [hmap]
          simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift, Option.elim]
          unfold Endianness.decode
          dsimp only
          have hord' : (match Target.endianness T with
              | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data) = first :: tail := hord
          cases he : Target.endianness T <;> simp only [he] at hord' ⊢ <;> rw [hord'] <;> rfl
        obtain ⟨hu0, hult, val', hdec', hrep, hu_eq⟩ := decodeIntBytes_unsigned_sound T ity sub u hpos hdec_u
        have hdec_orig : OptionT.run (decodeIntBytes T ity sub) = ITree.ret (some val) := by
          unfold decodeIntBytes
          simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          exact hdec
        rw [hdec_orig] at hdec'
        have hval_eq : val' = val := Option.some.inj (ITree.ret.inj hdec'.symm)
        subst hval_eq
        rw [← hu_eq] at hdec_u hu0 hult
        exact ⟨hrep, hdec_u, hu0, hult⟩

theorem decodePtr_decodeIntBytes (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (sub : SpecList (AbstractByte Prov)) (ptr : ThinPointer Prov)
    (hdec : OptionT.run (decodePtr T sub) = ITree.ret (some ptr)) :
    sub.length = (Target.ptrSize T).raw ∧
    OptionT.run (decodeIntBytes T ⟨.Unsigned, Target.ptrSize T⟩ sub) = ITree.ret (some ptr.addr) := by
  unfold decodePtr at hdec
  by_cases hlen : (sub.len != (Target.ptrSize T).bytes) = true
  · simp only [hlen, ↓reduceIte] at hdec
    simp only [specPanic, bind] at hdec
    cases hdec
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
    have hblen : sub.length = (Target.ptrSize T).raw := by
      have hbeq : (sub.len == (Target.ptrSize T).bytes) = true := by
        cases h : (sub.len == (Target.ptrSize T).bytes) <;> simp_all [bne]
      exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
    obtain ⟨bytes_data, hmap_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hmap : sub.mapM AbstractByte.data = some bytes_data := by
      have hm := optionT_run_mk_eq_ret _ _ hmap_opt
      simp only [pure, ITree.pure, ITree.ret.injEq] at hm
      exact hm
    obtain ⟨addr, haddr_opt, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    have haddr := optionT_run_lift_eq_ret _ _ haddr_opt
    obtain ⟨byte0, _, h3⟩ := optionT_run_bind_eq_ret _ _ _ h2
    simp only [OptionT.run, pure, OptionT.pure, ITree.pure] at h3
    have haddr_eq : addr = ptr.addr := by cases h3; rfl
    rw [haddr_eq] at haddr
    refine ⟨hblen, ?_⟩
    unfold decodeIntBytes
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    change OptionT.run ((OptionT.mk (pure (sub.mapM AbstractByte.data))) >>=
      (fun bd => OptionT.lift ((Target.endianness T).decode .Unsigned bd))) = _
    rw [hmap]
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift, Option.elim]
    rw [haddr]; rfl

theorem subsliceWithLengthM_append_left {α : Type} (l1 l2 : List α) (start len : Int)
    (hs : 0 ≤ start) (hn : 0 ≤ len) (hb : start.toNat + len.toNat ≤ l1.length) :
    SpecList.subsliceWithLengthM (l1 ++ l2) start len =
      SpecList.subsliceWithLengthM l1 start len := by
  rw [subsliceWithLengthM_eq_ret (l1 ++ l2) start len hs hn (by simp [List.length_append]; omega),
      subsliceWithLengthM_eq_ret l1 start len hs hn hb]
  congr 1
  by_cases hle : start.toNat ≤ l1.length
  · rw [List.drop_append_of_le_length hle, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · omega

private theorem specPanic_bind_congr {α β : Type} (msg : String) (f g : α → ITree PanicSig β) :
    ((specPanic msg : ITree PanicSig α) >>= f) = ((specPanic msg : ITree PanicSig α) >>= g) := by
  unfold specPanic
  change ITree.vis (PanicReq.panic msg) (fun r => ITree.bind (Empty.elim r) f) =
    ITree.vis (PanicReq.panic msg) (fun r => ITree.bind (Empty.elim r) g)
  congr 1; funext r; exact Empty.elim r

theorem subsliceWithLengthM_append_right {α : Type} (l1 l2 : List α) (off len : Nat) :
    SpecList.subsliceWithLengthM (l1 ++ l2) (Int.ofNat (l1.length + off)) (Int.ofNat len) =
      SpecList.subsliceWithLengthM l2 (Int.ofNat off) (Int.ofNat len) := by
  unfold SpecList.subsliceWithLengthM assertM
  have h1 : decide (Int.ofNat (l1.length + off) ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have h2 : decide (Int.ofNat len ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have h3 : decide (Int.ofNat off ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hto1 : (Int.ofNat (l1.length + off)).toNat = l1.length + off := by
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
  have hto2 : (Int.ofNat off).toNat = off := by simp [Int.ofNat_eq_natCast]
  have hto3 : (Int.ofNat len).toNat = len := by simp [Int.ofNat_eq_natCast]
  simp only [h1, h2, h3, Bool.true_and, hto1, hto2, hto3, List.length_append]
  by_cases hfit : off + len ≤ l2.length
  · have hb1 : decide (l1.length + off + len ≤ l1.length + l2.length) = true :=
      decide_eq_true (by omega)
    have hb2 : decide (off + len ≤ l2.length) = true := decide_eq_true hfit
    simp only [hb1, hb2, ↓reduceIte, pure_bind]
    congr 1
    rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
    simp
  · have hb1 : decide (l1.length + off + len ≤ l1.length + l2.length) = false :=
      decide_eq_false (by omega)
    have hb2 : decide (off + len ≤ l2.length) = false := decide_eq_false hfit
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact specPanic_bind_congr _ _ _

end DecodeHelpers

section DiscrTagsLeDefined

private theorem checkDiscrChildrenTagsLeDefined_mem (variants : SpecMap Int Variant) (env : ScalarEnv)
    (off : Offset) (vty : IntType) (uivs : List Interval) :
    ∀ (entries : List ((Int × Int) × Discriminator)),
      checkDiscrChildrenTagsLeDefined variants env off vty uivs entries = .ok () →
      ∀ s e child, ((s, e), child) ∈ entries →
        let brUivs := interIvs uivs (toUnsignedIvs vty [(s, e)])
        brUivs ≠ [] →
        checkDiscrTagsLeDefined variants (setScalar env (off, vty.size) brUivs) child = .ok ()
  | [], _, _, _, _, hm, _ => by cases hm
  | ((s0, e0), c0) :: rest, h, s, e, child, hm, hne => by
    unfold checkDiscrChildrenTagsLeDefined at h
    dsimp only at h
    simp only [List.mem_cons] at hm
    by_cases hemp0 : (interIvs uivs (toUnsignedIvs vty [(s0, e0)])).isEmpty
    · simp only [hemp0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases hm with h1 | hmem
      · cases h1
        have hemp : interIvs uivs (toUnsignedIvs vty [(s0, e0)]) = [] := by
          cases hbr : interIvs uivs (toUnsignedIvs vty [(s0, e0)]) <;> simp_all
        exact absurd hemp hne
      · exact checkDiscrChildrenTagsLeDefined_mem variants env off vty uivs rest h s e child hmem hne
    · simp only [hemp0, Bool.not_false, ↓reduceIte] at h
      obtain ⟨_, h0, hrest⟩ := wf_bind_ok _ _ _ h
      rcases hm with h1 | hmem
      · cases h1; exact h0
      · exact checkDiscrChildrenTagsLeDefined_mem variants env off vty uivs rest hrest s e child hmem hne

theorem checkDiscrTagsLeDefined_sound (T : Type) [Target T] {Prov : Type}
    (size : Size) (variants : SpecMap Int Variant) (bs : SpecList (AbstractByte Prov))
    (d : Int) (hlen : bs.length = size.raw) :
    ∀ (disc : Discriminator) (env : ScalarEnv),
      Discriminator.checkWf size variants disc = .ok () →
      checkDiscrTagsLeDefined variants env disc = .ok () →
      BytesSatisfyEnv T bs env →
      decodeDiscriminant T (fun offset sz => bs.subsliceWithLengthM offset.bytes sz.bytes) disc =
        ITree.ret (some d) →
      ∃ var, variants.get d = some var ∧
        ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
          BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) := by
  intro disc env
  refine Nat.strongRecOn (motive := fun m => ∀ (disc : Discriminator) (env : ScalarEnv),
      sizeOf disc ≤ m →
      Discriminator.checkWf size variants disc = .ok () →
      checkDiscrTagsLeDefined variants env disc = .ok () →
      BytesSatisfyEnv T bs env →
      decodeDiscriminant T (fun offset sz => bs.subsliceWithLengthM offset.bytes sz.bytes) disc =
        ITree.ret (some d) →
      ∃ var, variants.get d = some var ∧
        ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
          BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]))
    (sizeOf disc) ?_ disc env (Nat.le_refl _)
  intro m ih disc env hsz hdwf htags henv hdec
  cases disc with
  | Known val =>
    unfold decodeDiscriminant at hdec
    simp only [pure, ITree.pure, ITree.ret.injEq, Option.some.injEq] at hdec
    subst hdec
    unfold checkDiscrTagsLeDefined at htags
    cases hv : variants.get val with
    | none => rw [hv] at htags; cases htags
    | some var =>
      rw [hv] at htags; dsimp only at htags
      refine ⟨var, rfl, fun ⟨ot, (it, v)⟩ he hpos => ?_⟩
      have hfor : ∀ l : List (Offset × (IntType × Int)),
          (forIn l PUnit.unit (fun (x : Offset × (IntType × Int)) (_ : PUnit) => do
            let some uivs := lookupScalar env (x.1, x.2.1.size)
              | do throwWf "Type::Enum: discriminator fails to constrain tagger byte"
                   pure (ForInStep.yield PUnit.unit)
            ensureWfPure (ivsSubset uivs (toUnsignedIvs x.2.1 [(x.2.2, x.2.2 + 1)]))
              "Type::Enum: discriminator does not uniquely determine tagger"
            pure (ForInStep.yield PUnit.unit))) = .ok PUnit.unit →
          ∀ p ∈ l, ∃ uivs, lookupScalar env (p.1, p.2.1.size) = some uivs ∧
            ivsSubset uivs (toUnsignedIvs p.2.1 [(p.2.2, p.2.2 + 1)]) = true := by
        intro l hl p hp
        induction l with
        | nil => cases hp
        | cons x xs ihx =>
          simp only [List.forIn_cons] at hl
          obtain ⟨step, hs, hxs⟩ := wf_bind_ok _ _ _ hl
          cases hlu : lookupScalar env (x.1, x.2.1.size) with
          | none => rw [hlu] at hs; cases hs
          | some uivs =>
            rw [hlu] at hs; dsimp only at hs
            obtain ⟨_, hsub_ok, hret⟩ := wf_bind_ok _ _ _ hs
            cases hret
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hpxs
            · exact ⟨uivs, hlu, ensureWfPure_ok _ _ hsub_ok⟩
            · exact ihx hxs hpxs
      obtain ⟨_, hfor_ok, _⟩ := wf_bind_ok _ _ _ htags
      obtain ⟨uivs, hlu, hsub⟩ := hfor var.tagger.entries hfor_ok (ot, (it, v)) he
      obtain ⟨hp1, hp2, sub, u, hss, hdu, hm_u⟩ :=
        bytesSatisfyEnv_lookup T bs env (ot, it.size) uivs henv hlu
      exact ⟨hp1, hp2, sub, u, hss, hdu, ivsSubset_sound hsub u hm_u⟩
  | Invalid =>
    unfold decodeDiscriminant at hdec
    simp [pure, ITree.pure] at hdec
  | Branch off vty fb children =>
    rcases children with ⟨entries⟩
    unfold Discriminator.checkWf at hdwf
    obtain ⟨_, hvwf, h1⟩ := wf_bind_ok _ _ _ hdwf
    obtain ⟨_, hoff_fit, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, hfb_wf, hchildren_wf⟩ := wf_bind_ok _ _ _ h2
    have hpos : 0 < vty.size.raw := by
      have hpow : SpecInt.isPowerOfTwo vty.size.bytes = true := ensureWfPure_ok _ _ hvwf
      unfold SpecInt.isPowerOfTwo at hpow
      split at hpow
      · cases hpow
      · rename_i hle; simp [Size.bytes] at hle; omega
    have hfit : off.raw + vty.size.raw ≤ bs.length := by
      have hle : off.raw + vty.size.raw ≤ size.raw := of_decide_eq_true (ensureWfPure_ok _ _ hoff_fit)
      omega
    unfold decodeDiscriminant at hdec
    simp only [Bind.bind, Pure.pure, ITree.pure] at hdec
    obtain ⟨sub, hsub, h1_dec⟩ := panic_bind_eq_ret _ _ _ hdec
    change ITree.bind (OptionT.run (decodeIntBytes T vty sub)) _ = _ at h1_dec
    obtain ⟨mval, hmval, h2_dec⟩ := panic_bind_eq_ret _ _ _ h1_dec
    cases mval with
    | none => simp [ITree.ret.injEq] at h2_dec
    | some val =>
      obtain ⟨hrep, hdec_u, hu0, hult⟩ := decodeIntBytes_to_unsigned T vty sub val hpos hmval
      let u := toUnsignedVal vty val
      have hkey_base : BytesSatisfyKey T bs (off, vty.size)
          ((lookupScalar env (off, vty.size)).getD (fullUnsignedIvs vty.size)) := by
        cases hlu : lookupScalar env (off, vty.size) with
        | none =>
          have hnz : (vty.size.raw == 0) = false := by simp [Nat.ne_of_gt hpos]
          refine ⟨hpos, hfit, sub, u, hsub, hdec_u, ⟨(0, intMod vty.size), ?_, hu0, hult⟩⟩
          simp [fullUnsignedIvs, hnz]
        | some uivs =>
          exact bytesSatisfyEnv_lookup T bs env (off, vty.size) uivs henv hlu
      have hmem_uivs : memIvs u ((lookupScalar env (off, vty.size)).getD (fullUnsignedIvs vty.size)) := by
        rcases hkey_base with ⟨_, _, sub', u', hsub', hdec_u', hmem'⟩
        rw [hsub] at hsub'; cases hsub'
        rw [hdec_u] at hdec_u'
        have hu_eq : u' = u := Option.some.inj (ITree.ret.inj hdec_u'.symm)
        rwa [← hu_eq]
      let uivs := (lookupScalar env (off, vty.size)).getD (fullUnsignedIvs vty.size)
      unfold checkDiscrTagsLeDefined at htags
      dsimp only at htags
      obtain ⟨_, hchildren_tags, hfb_tags⟩ := wf_bind_ok _ _ _ htags
      dsimp only at h2_dec
      cases hfind : entries.find? (fun ((s, e), _) => decide (s ≤ val) && decide (val < e)) with
      | some p =>
        rw [hfind] at h2_dec
        rcases p with ⟨⟨s, e⟩, child⟩
        have hmem_e := List.mem_of_find?_eq_some hfind
        have hbounds := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        let brUivs := interIvs uivs (toUnsignedIvs vty [(s, e)])
        have hmem_br : memIvs u brUivs := by
          refine (memIvs_interIvs u uivs (toUnsignedIvs vty [(s, e)])).mpr ⟨hmem_uivs, ?_⟩
          exact (memIvs_toUnsignedIvs vty [(s, e)] val hrep).mpr
            ⟨(s, e), by simp, hbounds.1, hbounds.2⟩
        have hbr_ne : brUivs ≠ [] := by
          intro hnil; obtain ⟨iv, hiv, _⟩ := hmem_br; rw [hnil] at hiv; cases hiv
        have htags_c := checkDiscrChildrenTagsLeDefined_mem variants env off vty uivs entries
          hchildren_tags s e child hmem_e hbr_ne
        have henv_c := bytesSatisfyEnv_setScalar T bs env (off, vty.size) brUivs henv
          ⟨hpos, hfit, sub, u, hsub, hdec_u, hmem_br⟩
        have hdwf_c : Discriminator.checkWf size variants child = .ok () := by
          have aux : ∀ (l : List ((Int × Int) × Discriminator)) (idx : Nat),
              Discriminator.checkChildren size variants entries idx vty l = .ok () →
              ∀ p ∈ l, Discriminator.checkWf size variants p.2 = .ok () := by
            intro l idx hl p hp
            induction l generalizing idx with
            | nil => cases hp
            | cons x xs ihx =>
              unfold Discriminator.checkChildren at hl
              obtain ⟨_, _, hl1⟩ := wf_bind_ok _ _ _ hl
              obtain ⟨_, _, hl2⟩ := wf_bind_ok _ _ _ hl1
              obtain ⟨_, _, hl3⟩ := wf_bind_ok _ _ _ hl2
              obtain ⟨_, _, hl4⟩ := wf_bind_ok _ _ _ hl3
              obtain ⟨_, hcw, hrest⟩ := wf_bind_ok _ _ _ hl4
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hpxs
              · exact hcw
              · exact ihx (idx + 1) hrest hpxs
          exact aux entries 0 hchildren_wf ((s, e), child) hmem_e
        have hlt_c : sizeOf child < sizeOf (Discriminator.Branch off vty fb ⟨entries⟩) := by
          have hm := List.sizeOf_lt_of_mem hmem_e; simp [Prod.mk.sizeOf_spec] at hm ⊢; omega
        exact ih (m - 1) (by omega) child (setScalar env (off, vty.size) brUivs) (by omega)
          hdwf_c htags_c henv_c h2_dec
      | none =>
        rw [hfind] at h2_dec
        let fbUivs := subtractIvs uivs (toUnsignedIvs vty (entries.map Prod.fst))
        have hnot_mem : ¬ memIvs val (entries.map Prod.fst) := by
          rintro ⟨⟨s, e⟩, hmp, hs1, hs2⟩
          simp only [List.mem_map] at hmp
          rcases hmp with ⟨⟨⟨s', e'⟩, c'⟩, hm_c, heq⟩
          cases heq
          have hf := List.find?_eq_none.mp hfind ((s, e), c') hm_c
          dsimp only at hs1 hs2 hf
          simp [hs1, hs2] at hf
        have hnot_u : ¬ memIvs u (toUnsignedIvs vty (entries.map Prod.fst)) := by
          intro hm
          exact hnot_mem ((memIvs_toUnsignedIvs vty (entries.map Prod.fst) val hrep).mp hm)
        have hmem_fb : memIvs u fbUivs :=
          (memIvs_subtractIvs u uivs (toUnsignedIvs vty (entries.map Prod.fst))).mpr ⟨hmem_uivs, hnot_u⟩
        have hfb_ne : !(fbUivs).isEmpty = true := by
          cases h : fbUivs with
          | nil => obtain ⟨iv, hiv, _⟩ := hmem_fb; rw [h] at hiv; cases hiv
          | cons _ _ => rfl
        have htags_fb : checkDiscrTagsLeDefined variants (setScalar env (off, vty.size) fbUivs) fb = .ok () := by
          change (if !(fbUivs).isEmpty = true then
            checkDiscrTagsLeDefined variants (setScalar env (off, vty.size) fbUivs) fb else pure ()) = .ok () at hfb_tags
          rw [hfb_ne] at hfb_tags
          exact hfb_tags
        have henv_fb := bytesSatisfyEnv_setScalar T bs env (off, vty.size) fbUivs henv
          ⟨hpos, hfit, sub, u, hsub, hdec_u, hmem_fb⟩
        have hlt_fb : sizeOf fb < sizeOf (Discriminator.Branch off vty fb ⟨entries⟩) := by
          simp; omega
        exact ih (m - 1) (by omega) fb (setScalar env (off, vty.size) fbUivs) (by omega)
          hfb_wf htags_fb henv_fb h2_dec

end DiscrTagsLeDefined

section DecodeValidScalarsAndAgrees

private theorem validScalars_shift_subslice' (T : Type) [Target T] {Prov : Type}
    (bs sub : SpecList (AbstractByte Prov)) (off : Offset) (fsz : Size) (env : ScalarEnv)
    (hfit : off.raw + fsz.raw ≤ bs.length)
    (hsub : SpecList.subsliceWithLengthM bs off.bytes fsz.bytes = ITree.ret sub)
    (henv : BytesSatisfyEnv T sub env)
    (hbnd : ∀ p ∈ env, 0 < p.1.2.raw ∧ p.1.1.raw + p.1.2.raw ≤ fsz.raw) :
    BytesSatisfyEnv T bs (shiftScalars off env) := by
  intro ⟨⟨ko, ks⟩, ivs⟩ hp
  unfold shiftScalars at hp
  simp only [List.mem_map, Prod.mk.injEq] at hp
  rcases hp with ⟨⟨⟨uo, us⟩, ivs'⟩, hmem, hko, rfl⟩
  rcases hko with ⟨rfl, rfl⟩
  rcases henv ((uo, us), ivs') hmem with ⟨hpos, _, ssub, u, hss, hdec, hmem_u⟩
  obtain ⟨_, hufit⟩ := hbnd ((uo, us), ivs') hmem
  dsimp only at hufit
  have hsub2 := subsliceWithLengthM_subsliceWithLengthM bs sub off.raw fsz.raw uo.raw us.raw hfit hufit
    (by simpa [Size.bytes] using hsub)
  change SpecList.subsliceWithLengthM sub (Int.ofNat uo.raw) (Int.ofNat us.raw) = _ at hsub2
  have hss' : SpecList.subsliceWithLengthM sub (Int.ofNat uo.raw) (Int.ofNat us.raw) = ITree.ret ssub := by
    simpa [Size.bytes] using hss
  rw [hss'] at hsub2
  refine ⟨hpos, by change off.raw + uo.raw + us.raw ≤ bs.length; omega, ssub, u, ?_, hdec, hmem_u⟩
  exact hsub2.symm

private theorem ptr_pos_of_inBounds' {addr : Int} {sz : Size}
    (h : SpecInt.inBounds addr .Unsigned sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  cases hsz : sz.raw with
  | zero => simp [Size.isZero, hsz] at h
  | succ _ => omega

private theorem unsigned_nonneg_of_inBounds' (x : Int) (sz : Size)
    (h : SpecInt.inBounds x .Unsigned sz = true) : 0 ≤ x ∧ x < intMod sz := by
  have hb := (canRepresent_iff_bounds ⟨.Unsigned, sz⟩ x).mp h
  simpa [intTypeBounds] using hb.2

private theorem enumVariantsInhabited_of_mem' {d : Int} {var : Variant} :
    ∀ entries : List (Int × Variant), (d, var) ∈ entries → var.ty.isInhabited = true →
      enumVariantsInhabited entries = true
  | [], hm, _ => by cases hm
  | (d0, ⟨vty0, vtag0⟩) :: rest, hm, hinh => by
    unfold enumVariantsInhabited
    simp only [List.mem_cons] at hm
    rcases hm with heq | hmem
    · cases heq; simp [hinh]
    · simp [enumVariantsInhabited_of_mem' rest hmem hinh]

theorem valueValid_implies_isInhabited {T : Type} [Target T] {prog : Program} {Prov : Type} :
    ∀ (v : Value Prov) (ty : Ty), ValueValid T prog v ty → ty.isInhabited = true := by
  intro v ty
  refine Nat.strongRecOn (motive := fun m => ∀ (v : Value Prov) (ty : Ty),
      sizeOf ty ≤ m → ValueValid T prog v ty → ty.isInhabited = true)
    (sizeOf ty) ?_ v ty (Nat.le_refl _)
  intro m ih v ty hsz hv
  cases ty with
  | Bool | Int _ | Union _ _ _ _ => unfold Ty.isInhabited; rfl
  | Ptr p =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    unfold ValueValid at hv; unfold Ty.isInhabited
    cases hsp : p.safePointee <;> simp_all
  | PatternedPrim inner pat =>
    unfold ValueValid at hv
    have hv_in : ValueValid T prog v inner := by
      cases v <;> cases pat <;> first | exact hv.1 | exact False.elim hv.2
    have hinh := ih (sizeOf inner) (by simp at hsz; omega) v inner (Nat.le_refl _) hv_in
    unfold Ty.isInhabited
    simp only [hinh, Bool.true_and]
    cases inner with
    | Int ity =>
      cases pat with
      | PatternedInt niches =>
        cases v <;> try (dsimp only at hv; exact False.elim hv.2)
        rename_i i
        dsimp only at hv hv_in
        have hv_rep : ity.canRepresent i = true := by unfold ValueValid at hv_in; exact hv_in
        have hmem_bnd : memIvs i [intTypeBounds ity] :=
          ⟨intTypeBounds ity, by simp, (canRepresent_iff_bounds ity i).mp hv_rep |>.2⟩
        have hnot_n : ¬ memIvs i niches := by
          rintro ⟨⟨s, e⟩, hm, hs, he⟩
          have hany : (List.any niches fun (s, e) => decide (s ≤ i) && decide (i < e)) = true :=
            List.any_eq_true.mpr ⟨(s, e), hm, by simp [hs, he]⟩
          rw [hany] at hv; cases hv.2
        have hmem_sub := (memIvs_subtractIvs i [intTypeBounds ity] niches).mpr ⟨hmem_bnd, hnot_n⟩
        cases hne : (subtractIvs [intTypeBounds ity] niches).isEmpty with
        | false => simp [hne]
        | true =>
          rw [List.isEmpty_iff.mp hne] at hmem_sub
          obtain ⟨iv, hiv, _⟩ := hmem_sub; cases hiv
      | PatternedPtrNonNull =>
        cases v <;> unfold ValueValid at hv <;> dsimp only at hv <;>
          first | exact False.elim hv.1 | exact False.elim hv.2
    | Ptr _ =>
      cases pat with
      | PatternedPtrNonNull => rfl
      | PatternedInt _ =>
        cases v <;> unfold ValueValid at hv <;> dsimp only at hv <;>
          first | exact False.elim hv.1 | exact False.elim hv.2
    | PatternedPrim _ _ => rfl
    | _ =>
      cases v <;> cases pat <;> unfold ValueValid at hv <;> dsimp only at hv <;>
        first | exact False.elim hv.1 | exact False.elim hv.2
  | Tuple fields _ unsized =>
    cases unsized with
    | some _ => cases v <;> unfold ValueValid at hv <;> exact False.elim hv
    | none =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      rename_i vals
      unfold ValueValid at hv
      unfold Ty.isInhabited
      simp only [Option.isNone_none, Bool.true_and]
      have aux : ∀ (fs : List (Offset × Ty)) (vs : List (Value Prov)),
          (∀ f ∈ fs, sizeOf f.2 < m) →
          TupleFieldsValid T prog vs fs → tupleFieldsInhabited fs = true := by
        intro fs vs hflt htf
        induction fs generalizing vs with
        | nil => unfold tupleFieldsInhabited; rfl
        | cons f fs' ihf =>
          rcases f with ⟨o, fty⟩
          cases vs with
          | nil => unfold TupleFieldsValid at htf; exact False.elim htf
          | cons w ws =>
            unfold TupleFieldsValid at htf
            unfold tupleFieldsInhabited
            have h1 := ih (sizeOf fty) (by have := hflt (o, fty) (by simp); omega) w fty
              (Nat.le_refl _) htf.1
            have h2 := ihf ws (fun q hq => hflt q (List.mem_cons_of_mem _ hq)) htf.2
            simp [h1, h2]
      exact aux fields vals (fun f hf => by
        have hm := List.sizeOf_lt_of_mem hf; rcases f with ⟨o, t⟩; simp at hm hsz ⊢; omega) hv
  | Array elem count =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i vals
    unfold ValueValid at hv
    unfold Ty.isInhabited
    cases vals with
    | nil =>
      have hlen := hv.1
      have h0 : count = 0 := by simp [SpecList.len] at hlen; omega
      simp [h0]
    | cons v0 _ =>
      have hv0 := (by unfold ArrayElemsValid at hv; exact hv.2.1 : ValueValid T prog v0 elem)
      have hinh := ih (sizeOf elem) (by simp at hsz; omega) v0 elem (Nat.le_refl _) hv0
      simp [hinh]
  | Enum variants _ _ _ _ =>
    cases variants with | mk entries =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i d data
    unfold ValueValid at hv; dsimp only at hv
    revert hv
    cases hget : SpecMap.get ⟨entries⟩ d with
    | none => intro hv; exact False.elim hv
    | some var =>
      rcases var with ⟨vty, vtag⟩
      intro hv; dsimp only at hv
      have hlt := SpecMap.get_sizeOf_lt ⟨entries⟩ d hget
      have hinh := ih (sizeOf vty) (by simp [Variant.mk.sizeOf_spec] at hlt hsz; omega)
        data vty (Nat.le_refl _) hv
      unfold SpecMap.get at hget
      cases hf : entries.find? (fun (ek, _) => compare ek d == .eq) with
      | none => rw [hf] at hget; cases hget
      | some p =>
        rcases p with ⟨d', ⟨vty', vtag'⟩⟩
        rw [hf] at hget; cases hget
        unfold Ty.isInhabited
        exact enumVariantsInhabited_of_mem' entries (List.mem_of_find?_eq_some hf) hinh
  | Slice _ | TraitObject _ =>
    cases v <;> unfold ValueValid at hv <;> exact False.elim hv

private theorem ptr_wide_meta_size' (T : Type) [Target T] (ptr_type : PtrType)
    (flds : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwp : ptr_type.asWidePair T = ITree.ret (some (.Tuple flds head none))) :
    ∃ mlay mal, (ptr_type.metaKind.ty T).layout T = ITree.ret mlay ∧
      mlay = .Sized (Target.ptrSize T) mal := by
  unfold PtrType.asWidePair at hwp
  dsimp only at hwp
  split at hwp
  · simp [pure, ITree.pure] at hwp
  · obtain ⟨mlay, hmlay, h1⟩ := panic_bind_eq_ret _ _ _ hwp
    obtain ⟨msz, hmsz, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨mal, _, h3⟩ := panic_bind_eq_ret _ _ _ h2
    obtain ⟨_, hsz_eq, _⟩ := panic_bind_eq_ret _ _ _ h3
    have hmsz_eq : msz = Target.ptrSize T := by
      have hb := assertM_eq_ret _ _ _ hsz_eq
      cases msz; cases htp : Target.ptrSize T; rw [htp] at hb
      congr; exact beq_iff_eq.mp hb
    cases mlay with
    | Sized s a =>
      simp [LayoutStrategy.expectSize, pure, ITree.pure] at hmsz
      subst hmsz; subst hmsz_eq
      exact ⟨.Sized (Target.ptrSize T) a, a, hmlay, rfl⟩
    | _ => simp [LayoutStrategy.expectSize, specPanic] at hmsz

private theorem decode_wide_ptr_congr' (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (ptr_type : PtrType) (flds : List (Offset × Ty)) (head : TupleHeadLayout)
    (bs1 bs0 : SpecList (AbstractByte Prov))
    (hwp : ptr_type.asWidePair T = ITree.ret (some (.Tuple flds head none)))
    (hpos : 0 < (Target.ptrSize T).raw)
    (h0_eq : bs0.length = head.headSizeAndAlign.1.raw)
    (h1 : bs1.length = bs0.length)
    (h0_le : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ bs0.length)
    (hag : AgreesOn bs1 bs0 ((Ty.Ptr ptr_type).usedBytes T))
    (hm : ptr_type.metaKind ≠ .None) :
    OptionT.run ((Ty.Ptr ptr_type).decode T bs1) =
      OptionT.run ((Ty.Ptr ptr_type).decode T bs0) := by
  have hm_b : (ptr_type.metaKind == .None) = false := by
    cases h : ptr_type.metaKind with
    | None => exact absurd h hm
    | ElementCount => rfl
    | VTablePointer _ => rfl
  have hub1 : (Size.ZERO, Target.ptrSize T) ∈ (Ty.Ptr ptr_type).usedBytes T := by
    unfold Ty.usedBytes; simp [hpos, hm_b]
  have hub2 : (Target.ptrSize T, Target.ptrSize T) ∈ (Ty.Ptr ptr_type).usedBytes T := by
    unfold Ty.usedBytes; simp [hpos, hm_b]
  have hs0 := hag (Size.ZERO, Target.ptrSize T) hub1 hpos (by simp [Size.ZERO]; omega)
  have hs1 := hag (Target.ptrSize T, Target.ptrSize T) hub2 hpos h0_le
  have henc0 : bs0.subsliceWithLengthM Size.ZERO.bytes (Target.ptrSize T).bytes =
      .ret ((bs0.drop Size.ZERO.bytes.toNat).take (Target.ptrSize T).bytes.toNat) :=
    subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Target.ptrSize T).bytes
      (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _)
      (by simp [Size.ZERO, Size.bytes]; omega)
  have henc1 : bs0.subsliceWithLengthM (Target.ptrSize T).bytes (Target.ptrSize T).bytes =
      .ret ((bs0.drop (Target.ptrSize T).bytes.toNat).take (Target.ptrSize T).bytes.toNat) :=
    subsliceWithLengthM_eq_ret bs0 (Target.ptrSize T).bytes (Target.ptrSize T).bytes
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simp [Size.bytes]; omega)
  have hs0' := hs0.trans henc0
  have hs1' := hs1.trans henc1
  dsimp only at hs0' hs1'
  obtain ⟨mlay, mal, hmlay, rfl⟩ := ptr_wide_meta_size' T ptr_type flds head hwp
  have hthin_lay : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hb1 : (bs1.len != head.headSizeAndAlign.1.bytes) = false := by
    simp [SpecList.len, Size.bytes, h1, h0_eq]
  have hb0 : (bs0.len != head.headSizeAndAlign.1.bytes) = false := by
    simp [SpecList.len, Size.bytes, h0_eq]
  unfold Ty.decode
  rw [opt_bind_some' _ (some (.Tuple flds head none)) _ (opt_lift_ret' _ _ hwp),
      opt_bind_some' _ (some (.Tuple flds head none)) _ (opt_lift_ret' _ _ hwp)]
  dsimp only
  change OptionT.run ((do
    if bs1.len != head.headSizeAndAlign.1.bytes then liftM (specPanic "decode of Type::Tuple with invalid length")
    let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
    let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
    let thin_sub ← liftM (bs1.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
    let thin_ptr ← decodePtr T thin_sub
    let kind := ptr_type.metaKind
    let meta_ty := kind.ty T
    let meta_lay ← liftM (meta_ty.layout T)
    let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
    let meta_sub ← liftM (bs1.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
    let metaVal : Value Prov ← match kind with
      | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
      | .ElementCount => do let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub; pure (.Int i)
      | .VTablePointer _ => do let vp ← decodePtr T meta_sub; pure (.Ptr (vp.widen none))
    let metaRes ← liftM (kind.decodeValue metaVal)
    liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
    return thin_ptr.widen metaRes) >>= fun ptr => pure (Value.Ptr ptr)) =
    OptionT.run ((do
    if bs0.len != head.headSizeAndAlign.1.bytes then liftM (specPanic "decode of Type::Tuple with invalid length")
    let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
    let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
    let thin_sub ← liftM (bs0.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
    let thin_ptr ← decodePtr T thin_sub
    let kind := ptr_type.metaKind
    let meta_ty := kind.ty T
    let meta_lay ← liftM (meta_ty.layout T)
    let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
    let meta_sub ← liftM (bs0.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
    let metaVal : Value Prov ← match kind with
      | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
      | .ElementCount => do let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub; pure (.Int i)
      | .VTablePointer _ => do let vp ← decodePtr T meta_sub; pure (.Ptr (vp.widen none))
    let metaRes ← liftM (kind.decodeValue metaVal)
    liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
    return thin_ptr.widen metaRes) >>= fun ptr => pure (Value.Ptr ptr))
  simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [opt_bind_some' _ (LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)) _ (opt_lift_ret' _ _ hthin_lay),
      opt_bind_some' _ (LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)) _ (opt_lift_ret' _ _ hthin_lay)]
  rw [opt_bind_some' _ (Target.ptrSize T) _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
      opt_bind_some' _ (Target.ptrSize T) _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
  rw [opt_bind_some' _ _ _ (opt_lift_ret' _ _ hs0'),
      opt_bind_some' _ _ _ (opt_lift_ret' _ _ henc0)]
  simp only [OptionT.run_bind, Option.elimM]
  congr 1; funext thin_ptr
  cases thin_ptr with
  | none => rfl
  | some _ =>
    simp only [Option.elim, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      OptionT.lift, OptionT.mk, OptionT.run, hmlay, LayoutStrategy.expectSize,
      Bind.bind, Pure.pure, ITree.bind, ITree.pure, hs1', henc1]

private theorem list_mapM_subslice_congr' {α : Type} {Prov : Type}
    (bs1 bs0 : SpecList (AbstractByte Prov))
    (l : List α) (f : α → SpecList (AbstractByte Prov) → PanicM (SpecList (AbstractByte Prov)))
    (hf : ∀ x ∈ l, f x bs1 = f x bs0) :
    l.mapM (fun x => (liftM (f x bs1) : OptionM PanicSig (SpecList (AbstractByte Prov)))) =
      l.mapM (fun x => (liftM (f x bs0) : OptionM PanicSig (SpecList (AbstractByte Prov)))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, hf a (by simp), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]

private theorem decode_ptr_validScalars_and_agrees (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov]
    (ptr_type : PtrType) (ptr : Pointer Prov) (sz : Size) (al : Align)
    (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Ptr ptr_type).Wf T prog)
    (hlay : (Ty.Ptr ptr_type).layout? T = some (.Sized sz al))
    (hv : ValueValid T prog (.Ptr ptr) (.Ptr ptr_type))
    (hlen : bs0.length = sz.raw)
    (hdec : OptionT.run ((Ty.Ptr ptr_type).decode T bs0) = ITree.ret (some (.Ptr ptr))) :
    BytesSatisfyEnv T bs0 ((Ty.Ptr ptr_type).validScalars T) ∧
    (ptr.thin_pointer.addr ≠ 0 →
      BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T) [(1, intMod (Target.ptrSize T))]) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 ((Ty.Ptr ptr_type).usedBytes T) →
      OptionT.run ((Ty.Ptr ptr_type).decode T bs1) = ITree.ret (some (.Ptr ptr))) := by
  have hdec_orig := hdec
  unfold ValueValid at hv
  have hpos : 0 < (Target.ptrSize T).raw := ptr_pos_of_inBounds' hv.1
  obtain ⟨hu0, hult⟩ := unsigned_nonneg_of_inBounds' ptr.thin_pointer.addr (Target.ptrSize T) hv.1
  unfold Ty.decode at hdec
  obtain ⟨wpOpt, hwp_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
  have hwp := optionT_run_lift_eq_ret _ _ hwp_opt
  rcases PtrType.asWidePair_spec T ptr_type wpOpt hwp with ⟨rfl, hmk⟩ | ⟨flds, head, rfl, hmk, hend, hal⟩
  · have hsz_eq : sz = Target.ptrSize T := by
      unfold Ty.layout? at hlay; simp [hmk] at hlay; cases hlay; rfl
    subst hsz_eq
    dsimp only at h1
    obtain ⟨thin_ptr, hthin_dec, hret⟩ := optionT_run_bind_eq_ret _ _ _ h1
    have hptr_eq : thin_ptr.widen none = ptr := Value.Ptr.inj (optionT_run_pure_eq _ _ hret)
    have hthin_eq : thin_ptr = ptr.thin_pointer := by rw [← hptr_eq]; rfl
    rw [hthin_eq] at hthin_dec
    obtain ⟨_, hdec_u⟩ := decodePtr_decodeIntBytes T bs0 ptr.thin_pointer hthin_dec
    have hsub0 : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret bs0 := by
      rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Target.ptrSize T).bytes
        (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hlen])]
      simp [Size.ZERO, Size.bytes, ← hlen, List.take_length]
    have hthin_key : BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T)
        (if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, intMod (Target.ptrSize T))]
          else [(0, intMod (Target.ptrSize T))]) := by
      refine ⟨hpos, by simp [Size.ZERO, hlen], bs0, ptr.thin_pointer.addr, hsub0, hdec_u, ?_⟩
      split
      · rename_i hs
        have hne : ptr.thin_pointer.addr ≠ 0 := by
          cases hsp : ptr_type.safePointee with
          | some pi => rw [hsp] at hv; exact hv.2.2.1
          | none =>
            rw [hsp] at hs hv
            cases ptr_type with
            | FnPtr => exact hv.2.2
            | Ref _ _ | Box _ | Raw _ | VTablePtr _ => cases hs
        have hge1 : 1 ≤ ptr.thin_pointer.addr := by
          cases h0 : ptr.thin_pointer.addr with
          | ofNat k => cases k with
            | zero => exact absurd h0 hne
            | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
          | negSucc _ => rw [h0] at hu0; cases hu0
        exact ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩
      · exact ⟨(0, intMod (Target.ptrSize T)), by simp, hu0, hult⟩
    have hthin_nz : ptr.thin_pointer.addr ≠ 0 →
        BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T) [(1, intMod (Target.ptrSize T))] := by
      intro hne
      have hge1 : 1 ≤ ptr.thin_pointer.addr := by
        cases h0 : ptr.thin_pointer.addr with
        | ofNat k => cases k with
          | zero => exact absurd h0 hne
          | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
        | negSucc _ => rw [h0] at hu0; cases hu0
      exact ⟨hpos, by simp [Size.ZERO, hlen], bs0, ptr.thin_pointer.addr, hsub0, hdec_u,
        ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩⟩
    have hnone_beq : (PointerMetaKind.None == PointerMetaKind.None) = true := rfl
    refine ⟨fun p hp => ?_, hthin_nz, fun bs1 hbs1 hag => ?_⟩
    · unfold Ty.validScalars at hp
      simp only [hpos, hmk, hnone_beq, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hthin_key
    · have hag' : AgreesOn bs1 bs0 [(Size.ZERO, Target.ptrSize T)] :=
        agreesOn_mono bs1 bs0 _ _ (fun x hx => by unfold Ty.usedBytes; simp [hpos, hmk, hnone_beq] at hx ⊢; exact hx) hag
      rw [bs_eq_of_agreesOn_full bs1 bs0 (Target.ptrSize T) hpos hbs1 hlen hag']
      exact hdec_orig
  · have hmb : (ptr_type.metaKind == .None) = false := by
      cases h : ptr_type.metaKind <;> first | exact absurd h hmk | rfl
    have hsz_eq : sz = (Target.ptrSize T).mulNat 2 := by
      unfold Ty.layout? at hlay; simp only [hmb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlay
      cases hlay; rfl
    have hdvd := Ty.wf_ptr_aligned T prog ptr_type hwf hmk
    have htot_eq : head.headSizeAndAlign.1 = (Target.ptrSize T).mulNat 2 := by
      unfold TupleHeadLayout.headSizeAndAlign; rw [hend, hal]; exact Size.alignTo_eq_self_of_dvd _ _ hdvd
    have h0_eq : bs0.length = head.headSizeAndAlign.1.raw := by rw [hlen, hsz_eq, htot_eq]
    have h0_le : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ bs0.length := by
      rw [h0_eq, htot_eq]; simp [Size.mulNat]; omega
    obtain ⟨mlay, mal, hmlay, rfl⟩ := ptr_wide_meta_size' T ptr_type flds head hwp
    have hthin_lay : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
    have hb0 : (bs0.len != head.headSizeAndAlign.1.bytes) = false := by
      simp [SpecList.len, Size.bytes, h0_eq]
    change OptionT.run ((do
      if bs0.len != head.headSizeAndAlign.1.bytes then liftM (specPanic "decode of Type::Tuple with invalid length")
      let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
      let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
      let thin_sub ← liftM (bs0.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
      let thin_ptr ← decodePtr T thin_sub
      let kind := ptr_type.metaKind
      let meta_ty := kind.ty T
      let meta_lay ← liftM (meta_ty.layout T)
      let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
      let meta_sub ← liftM (bs0.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
      let metaVal : Value Prov ← match kind with
        | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
        | .ElementCount => do let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub; pure (.Int i)
        | .VTablePointer _ => do let vp ← decodePtr T meta_sub; pure (.Ptr (vp.widen none))
      let metaRes ← liftM (kind.decodeValue metaVal)
      liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
      return thin_ptr.widen metaRes) >>= fun p => pure (Value.Ptr p)) = ITree.ret (some (.Ptr ptr)) at h1
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, bind_assoc] at h1
    rw [opt_bind_some' _ (LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)) _
          (opt_lift_ret' _ _ hthin_lay),
        opt_bind_some' _ (Target.ptrSize T) _
          (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))] at h1
    obtain ⟨thin_sub, hthin_sub_opt, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    have hthin_sub := optionT_run_lift_eq_ret _ _ hthin_sub_opt
    obtain ⟨thin_ptr, hthin_dec, h3⟩ := optionT_run_bind_eq_ret _ _ _ h2
    rw [opt_bind_some' _ (LayoutStrategy.Sized (Target.ptrSize T) mal) _ (opt_lift_ret' _ _ hmlay),
        opt_bind_some' _ (Target.ptrSize T) _
          (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))] at h3
    obtain ⟨meta_sub, hmeta_sub_opt, h4⟩ := optionT_run_bind_eq_ret _ _ _ h3
    have hmeta_sub := optionT_run_lift_eq_ret _ _ hmeta_sub_opt
    obtain ⟨metaVal, hmetaVal_dec, h5⟩ := optionT_run_bind_eq_ret _ _ _ h4
    have hptr_eq : metaVal = ptr := Value.Ptr.inj (optionT_run_pure_eq _ _ h5)
    rw [hptr_eq] at hmetaVal_dec
    have hthin_eq : thin_ptr = ptr.thin_pointer := by
      cases hmk_c : ptr_type.metaKind with
      | None => exact absurd hmk_c hmk
      | ElementCount =>
        rw [hmk_c] at hmetaVal_dec; dsimp only at hmetaVal_dec
        obtain ⟨cnt, _, h5a⟩ := optionT_run_bind_eq_ret _ _ _ hmetaVal_dec
        obtain ⟨mv, _, h5b⟩ := optionT_run_bind_eq_ret _ _ _ h5a
        obtain ⟨mr, _, h5c⟩ := optionT_run_bind_eq_ret _ _ _ h5b
        obtain ⟨_, _, h5d⟩ := optionT_run_bind_eq_ret _ _ _ h5c
        have heq := optionT_run_pure_eq _ _ h5d
        rw [← heq]; rfl
      | VTablePointer _ =>
        rw [hmk_c] at hmetaVal_dec; dsimp only at hmetaVal_dec
        obtain ⟨vp, _, h5a⟩ := optionT_run_bind_eq_ret _ _ _ hmetaVal_dec
        obtain ⟨mv, _, h5b⟩ := optionT_run_bind_eq_ret _ _ _ h5a
        obtain ⟨mr, _, h5c⟩ := optionT_run_bind_eq_ret _ _ _ h5b
        obtain ⟨_, _, h5d⟩ := optionT_run_bind_eq_ret _ _ _ h5c
        have heq := optionT_run_pure_eq _ _ h5d
        rw [← heq]; rfl
    rw [hthin_eq] at hthin_dec
    obtain ⟨_, hdec_thin_u⟩ := decodePtr_decodeIntBytes T thin_sub ptr.thin_pointer hthin_dec
    have hthin_key : BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T)
        (if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, intMod (Target.ptrSize T))]
          else [(0, intMod (Target.ptrSize T))]) := by
      refine ⟨hpos, by simp [Size.ZERO]; omega, thin_sub, ptr.thin_pointer.addr, hthin_sub, hdec_thin_u, ?_⟩
      split
      · rename_i hs
        have hne : ptr.thin_pointer.addr ≠ 0 := by
          cases hsp : ptr_type.safePointee with
          | some pi => rw [hsp] at hv; exact hv.2.2.1
          | none =>
            rw [hsp] at hs hv
            cases ptr_type with
            | FnPtr => exact hv.2.2
            | Ref _ _ | Box _ | Raw _ | VTablePtr _ => cases hs
        have hge1 : 1 ≤ ptr.thin_pointer.addr := by
          cases h0 : ptr.thin_pointer.addr with
          | ofNat k => cases k with
            | zero => exact absurd h0 hne
            | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
          | negSucc _ => rw [h0] at hu0; cases hu0
        exact ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩
      · exact ⟨(0, intMod (Target.ptrSize T)), by simp, hu0, hult⟩
    have hthin_nz : ptr.thin_pointer.addr ≠ 0 →
        BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T) [(1, intMod (Target.ptrSize T))] := by
      intro hne
      have hge1 : 1 ≤ ptr.thin_pointer.addr := by
        cases h0 : ptr.thin_pointer.addr with
        | ofNat k => cases k with
          | zero => exact absurd h0 hne
          | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
        | negSucc _ => rw [h0] at hu0; cases hu0
      exact ⟨hpos, by simp [Size.ZERO]; omega, thin_sub, ptr.thin_pointer.addr, hthin_sub, hdec_thin_u,
        ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩⟩
    have hmeta_key : BytesSatisfyKey T bs0 (Target.ptrSize T, Target.ptrSize T) [(0, intMod (Target.ptrSize T))] := by
      cases hmk_c : ptr_type.metaKind with
      | None => exact absurd hmk_c hmk
      | ElementCount =>
        rw [hmk_c] at hmetaVal_dec; dsimp only at hmetaVal_dec
        obtain ⟨cnt, hcnt_dec, h5a⟩ := optionT_run_bind_eq_ret _ _ _ hmetaVal_dec
        obtain ⟨mv, hmv_opt, h5b⟩ := optionT_run_bind_eq_ret _ _ _ h5a
        have hmv_eq := optionT_run_pure_eq _ _ hmv_opt
        subst hmv_eq
        obtain ⟨metaRes, hmetaRes_opt, h5c⟩ := optionT_run_bind_eq_ret _ _ _ h5b
        obtain ⟨_, _, h5d⟩ := optionT_run_bind_eq_ret _ _ _ h5c
        have hptr_w := optionT_run_pure_eq _ _ h5d
        have hmetaRes_eq := optionT_run_lift_eq_ret _ _ hmetaRes_opt
        simp [PointerMetaKind.decodeValue, pure, ITree.pure] at hmetaRes_eq
        subst hmetaRes_eq
        have hmeta_eq : ptr.metadata = some (.ElementCount cnt) := by rw [← hptr_w]; rfl
        have hcnt_rep : (IntType.usizeTy T).canRepresent cnt = true := by
          rw [hmk_c, hmeta_eq] at hv; exact hv.2.1
        obtain ⟨hc0, hclt⟩ := unsigned_nonneg_of_inBounds' cnt (Target.ptrSize T) hcnt_rep
        exact ⟨hpos, h0_le, meta_sub, cnt, hmeta_sub, hcnt_dec,
          ⟨(0, intMod (Target.ptrSize T)), by simp, hc0, hclt⟩⟩
      | VTablePointer tn =>
        rw [hmk_c] at hmetaVal_dec; dsimp only at hmetaVal_dec
        obtain ⟨vp, hvp_dec, h5a⟩ := optionT_run_bind_eq_ret _ _ _ hmetaVal_dec
        obtain ⟨mv, hmv_opt, h5b⟩ := optionT_run_bind_eq_ret _ _ _ h5a
        have hmv_eq := optionT_run_pure_eq _ _ hmv_opt
        subst hmv_eq
        obtain ⟨metaRes, hmetaRes_opt, h5c⟩ := optionT_run_bind_eq_ret _ _ _ h5b
        obtain ⟨_, _, h5d⟩ := optionT_run_bind_eq_ret _ _ _ h5c
        have hptr_w := optionT_run_pure_eq _ _ h5d
        have hmetaRes_eq := optionT_run_lift_eq_ret _ _ hmetaRes_opt
        simp [PointerMetaKind.decodeValue, ThinPointer.widen, pure, ITree.pure] at hmetaRes_eq
        subst hmetaRes_eq
        have hmeta_eq : ptr.metadata = some (.VTablePointer vp) := by rw [← hptr_w]; rfl
        have hvp_rep : SpecInt.inBounds vp.addr .Unsigned (Target.ptrSize T) = true := by
          rw [hmk_c, hmeta_eq] at hv; exact hv.2.1
        obtain ⟨_, hvp_u⟩ := decodePtr_decodeIntBytes T meta_sub vp hvp_dec
        obtain ⟨hv0, hvlt⟩ := unsigned_nonneg_of_inBounds' vp.addr (Target.ptrSize T) hvp_rep
        exact ⟨hpos, h0_le, meta_sub, vp.addr, hmeta_sub, hvp_u,
          ⟨(0, intMod (Target.ptrSize T)), by simp, hv0, hvlt⟩⟩
    refine ⟨fun p hp => ?_, hthin_nz, fun bs1 hbs1 hag => ?_⟩
    · unfold Ty.validScalars at hp
      simp only [hpos, hmb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hthin_key
      · exact hmeta_key
    · rw [decode_wide_ptr_congr' T ptr_type flds head bs1 bs0 hwp hpos h0_eq (hbs1.trans hlen.symm) h0_le hag hmk]
      exact hdec_orig

private theorem decode_tupleFields_validScalars_and_agrees (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] (bound : Size) :
    ∀ (fields : List (Offset × Ty)) (vals : List (Value Prov)) (bs0 : SpecList (AbstractByte Prov)),
      bs0.length = bound.raw →
      (∀ f ∈ fields, f.2.Wf T prog ∧ ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧
        f.1.raw + fsz.raw ≤ bound.raw) →
      TupleFieldsValid T prog vals fields →
      OptionT.run (Ty.decodeTupleFields T bs0 fields) = ITree.ret (some vals) →
      (∀ f ∈ fields, ∀ (w : Value Prov) (fsz : Size) (fal : Align) (sub : SpecList (AbstractByte Prov)),
        f.2.Wf T prog → f.2.layout? T = some (.Sized fsz fal) →
        ValueValid T prog w f.2 → sub.length = fsz.raw →
        OptionT.run (f.2.decode T sub) = ITree.ret (some w) →
        BytesSatisfyEnv T sub (f.2.validScalars T) ∧
        (∀ bs1, bs1.length = fsz.raw → AgreesOn bs1 sub (f.2.usedBytes T) →
          OptionT.run (f.2.decode T bs1) = ITree.ret (some w))) →
      BytesSatisfyEnv T bs0 (tupleFieldsValidScalars T fields) ∧
      (∀ bs1, bs1.length = bound.raw → AgreesOn bs1 bs0 (tupleFieldsUsedBytes T fields) →
        OptionT.run (Ty.decodeTupleFields T bs1 fields) = ITree.ret (some vals))
  | [], vals, bs0, _, _, hv, hdec, _ => by
    cases vals with
    | nil =>
      refine ⟨fun p hp => by simp [tupleFieldsValidScalars] at hp, fun _ _ _ => ?_⟩
      simp [Ty.decodeTupleFields, pure]; rfl
    | cons _ _ => unfold TupleFieldsValid at hv; exact False.elim hv
  | (off, fty) :: fs, vals, bs0, hlen, hfwf, hv, hdec, hih => by
    cases vals with
    | nil => unfold TupleFieldsValid at hv; exact False.elim hv
    | cons v vs =>
      unfold TupleFieldsValid at hv; obtain ⟨hvf, hvs⟩ := hv
      obtain ⟨hfwf0, fsz, fal, hlay0, hfit0⟩ := hfwf (off, fty) (by simp)
      change off.raw + fsz.raw ≤ bound.raw at hfit0
      unfold Ty.decodeTupleFields at hdec
      rw [opt_bind_some' _ (LayoutStrategy.Sized fsz fal) _
            (opt_lift_ret' _ _ (Ty.layout_eq_ret_of_layout? T fty (.Sized fsz fal) hlay0)),
          opt_bind_some' _ fsz _
            (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))] at hdec
      obtain ⟨sub, hsub_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      have hsub := optionT_run_lift_eq_ret _ _ hsub_opt
      obtain ⟨v', hv_dec, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
      obtain ⟨vs', hvs_dec, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
      have hret' := List.cons.inj (optionT_run_pure_eq _ _ hret)
      have hv_eq : v' = v := hret'.1
      have hvs_eq : vs' = vs := hret'.2
      rw [hv_eq] at hv_dec
      rw [hvs_eq] at hvs_dec
      have hsub_len : sub.length = fsz.raw := by
        rw [subsliceWithLengthM_eq_ret bs0 off.bytes fsz.bytes (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (by simp [Size.bytes, hlen, hfit0])] at hsub
        cases hsub
        rw [List.length_take_of_le (by rw [List.length_drop, hlen]; simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast]; omega)]
        simp [Size.bytes]
      obtain ⟨henv_f, hdec_f⟩ := hih (off, fty) (by simp) v fsz fal sub hfwf0 hlay0 hvf hsub_len hv_dec
      obtain ⟨ih_env, ih_dec⟩ := decode_tupleFields_validScalars_and_agrees T prog bound fs vs bs0
        hlen (fun q hq => hfwf q (List.mem_cons_of_mem _ hq)) hvs hvs_dec
        (fun q hq => hih q (List.mem_cons_of_mem _ hq))
      refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
      · unfold tupleFieldsValidScalars at hp; simp only [List.mem_append] at hp
        rcases hp with hcur | htail
        · exact validScalars_shift_subslice' T bs0 sub off fsz (fty.validScalars T)
            (by rw [hlen]; exact hfit0) hsub henv_f (validScalars_bounded T prog fty fsz fal hfwf0 hlay0) p hcur
        · exact ih_env p htail
      · unfold tupleFieldsUsedBytes at hag
        have hag_f := agreesOn_mono bs1 bs0 _ _ (fun x hx => List.mem_append.mpr (Or.inl hx)) hag
        have hag_fs := agreesOn_mono bs1 bs0 _ _ (fun x hx => List.mem_append.mpr (Or.inr hx)) hag
        have hsub1 := subsliceWithLengthM_eq_ret bs1 off.bytes fsz.bytes
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simp [Size.bytes, hbs1, hfit0])
        let sub1 := (bs1.drop off.bytes.toNat).take fsz.bytes.toNat
        have hsub1_len : sub1.length = fsz.raw := by
          dsimp only [sub1]
          rw [List.length_take_of_le (by rw [List.length_drop, hbs1]; simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast]; omega)]
          simp [Size.bytes]
        have hdv := hdec_f sub1 hsub1_len (agreesOn_shift_subslice bs1 bs0 sub1 sub off fsz
          (fty.usedBytes T) (by simp [hbs1]; exact hfit0) (by rw [hlen]; exact hfit0) hsub1 hsub hsub_len hag_f)
        unfold Ty.decodeTupleFields
        rw [opt_bind_some' _ (LayoutStrategy.Sized fsz fal) _
              (opt_lift_ret' _ _ (Ty.layout_eq_ret_of_layout? T fty (.Sized fsz fal) hlay0)),
            opt_bind_some' _ fsz _
              (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
            opt_bind_some' _ sub1 _ (opt_lift_ret' _ _ hsub1),
            opt_bind_some' _ v _ hdv,
            opt_bind_some' _ vs _ (ih_dec bs1 hbs1 hag_fs)]
        rfl

private theorem decode_arrayElems_validScalars_and_agrees (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] (elem : Ty) (esz : Size) (al : Align)
    (hewf : elem.Wf T prog) (hlay : elem.layout? T = some (.Sized esz al))
    (bs0 : SpecList (AbstractByte Prov)) :
    ∀ (n idx : Nat) (vals : List (Value Prov)),
      (idx + n) * esz.raw ≤ bs0.length →
      ArrayElemsValid T prog elem vals →
      OptionT.run (Ty.decodeArrayElems T bs0 elem esz idx n) = ITree.ret (some vals) →
      (∀ (w : Value Prov) (sub : SpecList (AbstractByte Prov)),
        ValueValid T prog w elem → sub.length = esz.raw →
        OptionT.run (elem.decode T sub) = ITree.ret (some w) →
        BytesSatisfyEnv T sub (elem.validScalars T) ∧
        (∀ bs1, bs1.length = esz.raw → AgreesOn bs1 sub (elem.usedBytes T) →
          OptionT.run (elem.decode T bs1) = ITree.ret (some w))) →
      (∀ i < n, BytesSatisfyEnv T bs0 (shiftScalars ⟨(idx + i) * esz.raw⟩ (elem.validScalars T))) ∧
      (∀ bs1, bs1.length = bs0.length →
        (∀ i < n, AgreesOn bs1 bs0 (shiftUsedBytes ⟨(idx + i) * esz.raw⟩ (elem.usedBytes T))) →
        OptionT.run (Ty.decodeArrayElems T bs1 elem esz idx n) = ITree.ret (some vals))
  | 0, idx, vals, _, _, hdec, _ => by
    unfold Ty.decodeArrayElems at hdec
    have hdec' := optionT_run_pure_eq _ _ hdec
    subst hdec'
    exact ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ _ _ => by unfold Ty.decodeArrayElems; exact optionT_run_pure_self []⟩
  | n + 1, idx, vals, hfit, hv, hdec, hih => by
    unfold Ty.decodeArrayElems at hdec
    obtain ⟨sub, hsub_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hsub := optionT_run_lift_eq_ret _ _ hsub_opt
    obtain ⟨v, hv_dec, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    obtain ⟨vs, hvs_dec, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
    have hret' := optionT_run_pure_eq _ _ hret
    subst hret'
    unfold ArrayElemsValid at hv; obtain ⟨hvv, hvvs⟩ := hv
    have hfit0 : idx * esz.raw + esz.raw ≤ bs0.length := by
      have : (idx + 1) * esz.raw ≤ (idx + (n + 1)) * esz.raw :=
        Nat.mul_le_mul_right esz.raw (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hsub_len : sub.length = esz.raw := by
      have h1' : Int.ofNat idx * esz.bytes = Int.ofNat (idx * esz.raw) := by
        simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
      rw [h1', subsliceWithLengthM_eq_ret bs0 (Int.ofNat (idx * esz.raw)) esz.bytes
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Size.bytes]; exact hfit0)] at hsub
      cases hsub
      rw [List.length_take_of_le (by rw [List.length_drop]; simp [Size.bytes]; omega)]
      simp [Size.bytes]
    obtain ⟨henv_v, hdec_v⟩ := hih v sub hvv hsub_len hv_dec
    obtain ⟨ih_env, ih_dec⟩ := decode_arrayElems_validScalars_and_agrees T prog elem esz al hewf hlay bs0
      n (idx + 1) vs (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact hfit) hvvs hvs_dec hih
    refine ⟨fun i hi => ?_, fun bs1 hbs1 hag => ?_⟩
    · cases i with
      | zero =>
        have hsub0' : SpecList.subsliceWithLengthM bs0 (Size.bytes ⟨idx * esz.raw⟩) esz.bytes = ITree.ret sub := by
          have h1' : Size.bytes ⟨idx * esz.raw⟩ = Int.ofNat idx * esz.bytes := by
            simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
          rw [h1']; exact hsub
        simpa using validScalars_shift_subslice' T bs0 sub ⟨idx * esz.raw⟩ esz (elem.validScalars T)
          hfit0 hsub0' henv_v (validScalars_bounded T prog elem esz al hewf hlay)
      | succ j =>
        have ihj := ih_env j (Nat.lt_of_succ_lt_succ hi)
        rw [Nat.add_assoc, Nat.add_comm 1 j] at ihj
        exact ihj
    · have hag0 := hag 0 (Nat.zero_lt_succ _)
      have hsub1 : SpecList.subsliceWithLengthM bs1 (Int.ofNat idx * esz.bytes) esz.bytes =
          ITree.ret ((bs1.drop (idx * esz.raw)).take esz.raw) := by
        have h1' : Int.ofNat idx * esz.bytes = Int.ofNat (idx * esz.raw) := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1']
        exact subsliceWithLengthM_eq_ret bs1 (Int.ofNat (idx * esz.raw)) esz.bytes
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Size.bytes]; rw [hbs1]; exact hfit0)
      let sub1 := (bs1.drop (idx * esz.raw)).take esz.raw
      have hsub1_len : sub1.length = esz.raw := by
        dsimp only [sub1]
        rw [List.length_take_of_le (by rw [List.length_drop, hbs1]; omega)]
      have hsub1' : SpecList.subsliceWithLengthM bs1 (Size.bytes ⟨idx * esz.raw⟩) esz.bytes = ITree.ret sub1 := by
        have h1' : Size.bytes ⟨idx * esz.raw⟩ = Int.ofNat idx * esz.bytes := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1']; exact hsub1
      have hsub0' : SpecList.subsliceWithLengthM bs0 (Size.bytes ⟨idx * esz.raw⟩) esz.bytes = ITree.ret sub := by
        have h1' : Size.bytes ⟨idx * esz.raw⟩ = Int.ofNat idx * esz.bytes := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1']; exact hsub
      have hdv := hdec_v sub1 hsub1_len (agreesOn_shift_subslice bs1 bs0 sub1 sub
        ⟨idx * esz.raw⟩ esz (elem.usedBytes T) (by rw [hbs1]; exact hfit0) hfit0 hsub1' hsub0' hsub_len
        (by simpa using hag0))
      have hvs_dec1 := ih_dec bs1 hbs1 (fun j hj => by
        have h := hag (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm j 1] using h)
      unfold Ty.decodeArrayElems
      rw [opt_bind_some' _ sub1 _ (opt_lift_ret' _ _ hsub1),
          opt_bind_some' _ v _ hdv,
          opt_bind_some' _ vs _ hvs_dec1]
      rfl

private theorem enumVariantsValidScalars_of_mem' (T : Type) [Target T]
    (entries : List (Int × Variant)) (d : Int) (v : Variant)
    (hm : (d, v) ∈ entries) (hinh : v.ty.isInhabited = true) :
    variantValidScalars (v.ty.validScalars T) v.tagger ∈ enumVariantsValidScalars T entries := by
  induction entries with
  | nil => cases hm
  | cons entry rest ih =>
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    unfold enumVariantsValidScalars
    simp only [List.mem_cons] at hm
    split
    · rcases hm with heq | hmem
      · cases heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)
    · rcases hm with heq | hmem
      · cases heq; simp_all
      · exact ih hmem

private theorem enumVariantsUsedBytes_of_mem' (T : Type) [Target T]
    (entries : List (Int × Variant)) (d : Int) (v : Variant)
    (hm : (d, v) ∈ entries) (hinh : v.ty.isInhabited = true) :
    ∀ k, (k ∈ v.ty.usedBytes T ∨
      k ∈ (v.tagger.entries.filter (fun (_, (ity, _)) => 0 < ity.size.raw)).map
        (fun (off, (ity, _)) => (off, ity.size))) →
      k ∈ enumVariantsUsedBytes T entries := by
  induction entries with
  | nil => cases hm
  | cons entry rest ih =>
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    intro k hk
    unfold enumVariantsUsedBytes
    simp only [List.mem_cons] at hm
    simp only [List.mem_append]
    rcases hm with heq | hmem
    · cases heq; dsimp only at hk; exact Or.inl (by simp only [hinh, ↓reduceIte, List.mem_append]; exact hk)
    · exact Or.inr (ih hmem k hk)

private theorem enum_wf_discr_and_tags {T : Type} [Target T] {prog : Program}
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog) :
    Discriminator.checkWf size variants disc = .ok () ∧
    checkDiscrTagsLeDefined variants [] disc = .ok () := by
  have hwf' : Ty.checkWf T prog (.Enum variants dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum variants dt disc size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
  obtain ⟨_, hdwf, h3⟩ := wf_bind_ok _ _ _ h2
  obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
  obtain ⟨_, htags, _⟩ := wf_bind_ok _ _ _ h4
  exact ⟨hdwf, htags⟩

private theorem specMap_get_mem_eq {α : Type} (entries : List (Int × α)) (d : Int) (val : α)
    (hget : (SpecMap.mk entries).get d = some val) :
    (d, val) ∈ entries := by
  unfold SpecMap.get at hget
  cases hf : entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rcases p with ⟨ek, val'⟩
    rw [hf] at hget; cases hget
    have hc := beq_iff_eq.mp (List.find?_some (p := fun (x : Int × α) => compare x.1 d == .eq) hf)
    have heq : ek = d := by
      simp only [compare, compareOfLessAndEq] at hc
      split at hc
      · cases hc
      · split at hc
        · assumption
        · cases hc
    rw [← heq]
    exact List.mem_of_find?_eq_some hf

private theorem decode_validScalars_and_agrees_aux (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] [LawfulBEq Prov] (n : Nat) :
    ∀ (ty : Ty), sizeOf ty ≤ n →
    ∀ (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov)),
      ty.Wf T prog →
      ty.layout? T = some (.Sized sz al) →
      ValueValid T prog v ty →
      bs0.length = sz.raw →
      OptionT.run (ty.decode T bs0) = ITree.ret (some v) →
      BytesSatisfyEnv T bs0 (ty.validScalars T) ∧
      (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (ty.usedBytes T) →
        OptionT.run (ty.decode T bs1) = ITree.ret (some v)) := by
  refine Nat.strongRecOn (motive := fun m => ∀ (ty : Ty), sizeOf ty ≤ m →
      ∀ (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov)),
        ty.Wf T prog → ty.layout? T = some (.Sized sz al) → ValueValid T prog v ty →
        bs0.length = sz.raw → OptionT.run (ty.decode T bs0) = ITree.ret (some v) →
        BytesSatisfyEnv T bs0 (ty.validScalars T) ∧
        (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (ty.usedBytes T) →
          OptionT.run (ty.decode T bs1) = ITree.ret (some v))) n ?_
  intro n ih ty hsz v sz al bs0 hwf hlay hv hlen hdec
  cases ty with
  | Bool =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i b
    have hsz_eq : sz = Size.fromBytesConst 1 := by unfold Ty.layout? at hlay; cases hlay; rfl
    subst hsz_eq
    have hpos : 0 < (Size.fromBytesConst 1).raw := by decide
    have hb0 : (bs0.len != (1 : Int)) = false := by
      have hlen1 : bs0.length = 1 := hlen
      simp [SpecList.len, hlen1]
    have hdec_orig := hdec
    unfold Ty.decode at hdec
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hdec
    obtain ⟨byte0, hidx_opt, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hidx := optionT_run_lift_eq_ret _ _ hidx_opt
    obtain ⟨b0, hb0_eq⟩ := List.length_eq_one_iff.mp hlen
    rw [hb0_eq] at hidx
    unfold SpecList.indexAtM assertM Option.unwrapM at hidx
    simp only [show decide ((0 : Int) ≥ 0) = true from rfl, ↓reduceIte, pure_bind,
      Int.toNat_zero, List.getElem?_cons_zero] at hidx
    change ITree.ret b0 = ITree.ret byte0 at hidx
    have hidx' := ITree.ret.inj hidx
    subst hidx'
    have hbyte_val : ∃ frag, b0 = .Init (if b then 1 else 0) frag := by
      cases b0 with
      | Uninit => simp [OptionT.fail, OptionT.run_mk, pure, ITree.pure] at hret
      | Init w frag =>
        split at hret
        · rename_i heq; cases heq; have hret' := optionT_run_pure_eq _ _ hret; cases hret'; exact ⟨frag, rfl⟩
        · rename_i heq; cases heq; have hret' := optionT_run_pure_eq _ _ hret; cases hret'; exact ⟨frag, rfl⟩
        · simp [OptionT.fail, OptionT.run_mk, pure, ITree.pure] at hret
    obtain ⟨frag, rfl⟩ := hbyte_val
    have hmap : bs0.mapM AbstractByte.data = some [if b then (1 : UInt8) else 0] := by
      rw [hb0_eq]; cases b <;> rfl
    have henc_u : (Target.endianness T).encode .Unsigned (Size.fromBytesConst 1) (if b then 1 else 0) =
        some [if b then 1 else 0] := by
      cases Target.endianness T <;> cases b <;> decide
    have hdec_u := decodeIntBytes_unsigned_of_data T (Size.fromBytesConst 1) (if b then 1 else 0)
      bs0 [if b then 1 else 0] hmap henc_u
    have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Size.fromBytesConst 1).bytes = ITree.ret bs0 := by
      rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Size.fromBytesConst 1).bytes
        (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hlen])]
      simp [Size.ZERO, Size.bytes, ← hlen, List.take_length]
    refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
    · unfold Ty.validScalars at hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hpos, by simp [Size.ZERO, hlen], bs0, (if b then 1 else 0), hsub, hdec_u,
        ⟨(0, 2), by simp, by cases b <;> decide⟩⟩
    · have hag' : AgreesOn bs1 bs0 [(Size.ZERO, Size.fromBytesConst 1)] :=
        agreesOn_mono bs1 bs0 _ _ (fun x hx => by unfold Ty.usedBytes; exact hx) hag
      rw [bs_eq_of_agreesOn_full bs1 bs0 (Size.fromBytesConst 1) hpos hbs1 hlen hag']
      exact hdec_orig
  | Int ity =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i i
    unfold ValueValid at hv
    have hsz_eq : sz = ity.size := by
      unfold Ty.layout? at hlay
      cases ha : ity.align? T <;> rw [ha] at hlay <;> cases hlay; rfl
    subst hsz_eq
    obtain ⟨hpos, _⟩ := (canRepresent_iff_bounds ity i).mp hv
    have hdec_orig := hdec
    unfold Ty.decode at hdec
    obtain ⟨i', hi_dec, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hi_eq : i' = i := Value.Int.inj (optionT_run_pure_eq _ _ hret)
    rw [hi_eq] at hi_dec
    obtain ⟨_, hdec_u, hu0, hult⟩ := decodeIntBytes_to_unsigned T ity bs0 i hpos hi_dec
    have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes ity.size.bytes = ITree.ret bs0 := by
      rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes ity.size.bytes
        (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hlen])]
      simp [Size.ZERO, Size.bytes, ← hlen, List.take_length]
    refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
    · unfold Ty.validScalars at hp; simp only [hpos, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨hpos, by simp [Size.ZERO, hlen], bs0, toUnsignedVal ity i, hsub, hdec_u,
        ⟨(0, intMod ity.size), by simp, hu0, hult⟩⟩
    · have hag' : AgreesOn bs1 bs0 [(Size.ZERO, ity.size)] :=
        agreesOn_mono bs1 bs0 _ _ (fun x hx => by unfold Ty.usedBytes; simp only [hpos, ↓reduceIte] at hx ⊢; exact hx) hag
      rw [bs_eq_of_agreesOn_full bs1 bs0 ity.size hpos hbs1 hlen hag']
      exact hdec_orig
  | Ptr ptr_type =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    have h := decode_ptr_validScalars_and_agrees T prog ptr_type _ sz al bs0 hwf hlay hv hlen hdec
    exact ⟨h.1, h.2.2⟩
  | PatternedPrim inner pat =>
    have hwf' := Ty.wf_patternedPrim T prog inner pat hwf
    have hlay' : inner.layout? T = some (.Sized sz al) := hlay
    have hv_in : ValueValid T prog v inner := by
      cases v <;> cases pat <;> unfold ValueValid at hv <;> first | exact hv.1 | exact False.elim hv
    unfold Ty.decode at hdec
    obtain ⟨v', hdec_in0, hpat⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hv_eq : v' = v := by
      cases v' <;> cases pat <;> dsimp only at hpat <;>
        try (simp only [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
          specPanic, bind, ITree.bind] at hpat; cases hpat)
      · rename_i i niches
        by_cases hany : (niches.any fun (start, «end») => decide (start ≤ i) && decide (i < «end»))
        · simp [hany, OptionT.fail, OptionT.run_mk, pure, ITree.pure] at hpat
        · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hpat
          exact optionT_run_pure_eq _ _ hpat
      · rename_i ptr
        by_cases hzero : ptr.thin_pointer.addr == 0
        · simp [hzero, OptionT.fail, OptionT.run_mk, pure, ITree.pure] at hpat
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hpat
          exact optionT_run_pure_eq _ _ hpat
    subst hv_eq
    obtain ⟨henv_in, hdec_in⟩ := ih (sizeOf inner) (by simp at hsz; omega) inner (Nat.le_refl _)
      v' sz al bs0 hwf' hlay' hv_in hlen hdec_in0
    refine ⟨?_, fun bs1 hbs1 hag => ?_⟩
    · cases pat with
      | PatternedInt niches =>
        cases inner with
        | Int ity =>
          cases v' <;> try (unfold ValueValid at hv; exact False.elim hv.2)
          rename_i i
          unfold ValueValid at hv hv_in; dsimp only at hv hv_in
          have hpos : 0 < ity.size.raw := (canRepresent_iff_bounds ity i).mp hv_in |>.1
          unfold Ty.decode at hdec_in0
          obtain ⟨i', hi_dec, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec_in0
          have hi_eq : i' = i := Value.Int.inj (optionT_run_pure_eq _ _ hret)
          rw [hi_eq] at hi_dec
          obtain ⟨_, hdec_u, _, _⟩ := decodeIntBytes_to_unsigned T ity bs0 i hpos hi_dec
          have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes ity.size.bytes = ITree.ret bs0 := by
            have hsz_eq : sz = ity.size := by
              unfold Ty.layout? at hlay'
              cases ha : ity.align? T <;> rw [ha] at hlay' <;> cases hlay'; rfl
            rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes ity.size.bytes
              (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _)
              (by simp [Size.ZERO, Size.bytes, hlen, hsz_eq])]
            simp [Size.ZERO, Size.bytes, ← hlen, ← hsz_eq, List.take_length]
          have hmem_bnd : memIvs i [intTypeBounds ity] :=
            ⟨intTypeBounds ity, by simp, (canRepresent_iff_bounds ity i).mp hv_in |>.2⟩
          have hnot_n : ¬ memIvs i niches := by
            rintro ⟨⟨s, e⟩, hm, hs, he⟩
            have hany : (List.any niches fun (s, e) => decide (s ≤ i) && decide (i < e)) = true :=
              List.any_eq_true.mpr ⟨(s, e), hm, by simp [hs, he]⟩
            rw [hany] at hv; cases hv.2
          have hmem_iv : memIvs (toUnsignedVal ity i) (toUnsignedIvs ity (subtractIvs [intTypeBounds ity] niches)) :=
            (memIvs_toUnsignedIvs ity _ i hv_in).mpr ((memIvs_subtractIvs i [intTypeBounds ity] niches).mpr ⟨hmem_bnd, hnot_n⟩)
          have hblen : bs0.length = ity.size.raw := by
            unfold Ty.layout? at hlay'
            cases ha : ity.align? T <;> rw [ha] at hlay' <;> cases hlay'; exact hlen
          intro p hp
          unfold Ty.validScalars at hp; dsimp only at hp
          simp only [hpos, ↓reduceIte, List.mem_singleton] at hp; subst hp
          exact ⟨hpos, by simp [Size.ZERO, hblen], bs0, toUnsignedVal ity i, hsub, hdec_u, hmem_iv⟩
        | _ => unfold Ty.validScalars; exact henv_in
      | PatternedPtrNonNull =>
        cases inner with
        | Ptr ptr_ty =>
          cases v' <;> try (unfold ValueValid at hv; exact False.elim hv.2)
          rename_i ptr
          unfold ValueValid at hv; dsimp only at hv
          have hpos : 0 < (Target.ptrSize T).raw :=
            ptr_pos_of_inBounds' (by unfold ValueValid at hv_in; exact hv_in.1)
          obtain ⟨henv_p, hnz, _⟩ := decode_ptr_validScalars_and_agrees T prog ptr_ty ptr sz al bs0 hwf' hlay' hv_in hlen hdec_in0
          intro p hp
          unfold Ty.validScalars at hp; dsimp only at hp
          simp only [hpos, ↓reduceIte, List.mem_cons, List.mem_filter] at hp
          rcases hp with rfl | ⟨hm, _⟩
          · exact hnz hv.2
          · exact henv_p p hm
        | _ => unfold Ty.validScalars; exact henv_in
    · have hag' : AgreesOn bs1 bs0 (inner.usedBytes T) := by unfold Ty.usedBytes at hag; exact hag
      have hdin := hdec_in bs1 hbs1 hag'
      unfold Ty.decode
      rw [opt_bind_some' _ v' _ hdin]
      cases pat with
      | PatternedInt niches =>
        cases v' <;> try (unfold ValueValid at hv; dsimp only at hv; exact False.elim hv.2)
        rename_i i
        unfold ValueValid at hv; dsimp only at hv
        have hcond : (niches.any fun (start, «end») => decide (start ≤ i) && decide (i < «end»)) = false := hv.2
        dsimp only; rw [hcond]; rfl
      | PatternedPtrNonNull =>
        cases v' <;> try (unfold ValueValid at hv; dsimp only at hv; exact False.elim hv.2)
        rename_i ptr
        unfold ValueValid at hv; dsimp only at hv
        have hne : (ptr.thin_pointer.addr == 0) = false := by
          cases h : (ptr.thin_pointer.addr == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hv.2
        dsimp only; rw [hne]; rfl
  | Tuple fields head unsized =>
    cases unsized with
    | some uf =>
      unfold Ty.layout? at hlay
      cases h : uf.layout? T <;> rw [h] at hlay <;> cases hlay
    | none =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      rename_i vals
      unfold ValueValid at hv
      have hsz_eq : sz = head.headSizeAndAlign.1 := by
        unfold Ty.layout? at hlay; dsimp only at hlay
        simp only [Option.some.injEq, LayoutStrategy.Sized.injEq] at hlay; exact hlay.1.symm
      subst hsz_eq
      unfold Ty.decode at hdec
      rw [opt_bind_some' _ () _ (opt_lift_ret' _ () (by simp [assertM, pure, ITree.pure]))] at hdec
      have hb0 : (SpecList.len bs0 != head.headSizeAndAlign.1.bytes) = false := by
        simp [SpecList.len, Size.bytes, hlen]
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hdec
      obtain ⟨vals', hdec_f, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      have hvals_eq : vals' = vals := Value.Tuple.inj (optionT_run_pure_eq _ _ hret)
      rw [hvals_eq] at hdec_f
      obtain ⟨hfwf_m, _⟩ := Ty.wf_tuple_none T prog fields head hwf
      have hle_tot : head.«end».raw ≤ head.headSizeAndAlign.1.raw := by
        unfold TupleHeadLayout.headSizeAndAlign; exact Size.le_alignTo head.«end» head.align
      have hfwf' : ∀ f ∈ fields, f.2.Wf T prog ∧ ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧
          f.1.raw + fsz.raw ≤ head.headSizeAndAlign.1.raw := by
        intro f hf
        obtain ⟨hwf_f, fsz, fal, hlay_f, hfit_f⟩ := hfwf_m f hf
        exact ⟨hwf_f, fsz, fal, hlay_f, Nat.le_trans hfit_f hle_tot⟩
      obtain ⟨henv_f, hdec_f1⟩ := decode_tupleFields_validScalars_and_agrees T prog head.headSizeAndAlign.1
        fields vals bs0 hlen hfwf' hv hdec_f (fun f hm w fsz fal sub hfw hfl hwv hsubl hwdec =>
          ih (sizeOf f.2) (by
            have hmf := List.sizeOf_lt_of_mem hm; rcases f with ⟨o, t⟩; simp at hmf hsz ⊢; omega)
            f.2 (Nat.le_refl _) w fsz fal sub hfw hfl hwv hsubl hwdec)
      refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
      · unfold Ty.validScalars at hp; simp only [Option.isNone_none, ↓reduceIte] at hp
        exact henv_f p hp
      · have hag' : AgreesOn bs1 bs0 (tupleFieldsUsedBytes T fields) := by
          unfold Ty.usedBytes at hag; simpa using hag
        have hd := hdec_f1 bs1 hbs1 hag'
        unfold Ty.decode
        rw [opt_bind_some' _ () _ (opt_lift_ret' _ () (by simp [assertM, pure, ITree.pure]))]
        have hb1 : (SpecList.len bs1 != head.headSizeAndAlign.1.bytes) = false := by
          simp [SpecList.len, Size.bytes, hbs1]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        rw [opt_bind_some' _ vals _ hd]
        rfl
  | Array elem count =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i vals
    obtain ⟨hcnt, hewf, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
    unfold ValueValid at hv
    have hvals_len : vals.length = count.toNat := by
      have h := hv.1; simp only [SpecList.len] at h
      have hc : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
      rw [hc] at h; exact Int.ofNat.inj h
    have hnotneg : ¬ count < 0 := Int.not_lt.mpr hcnt
    have hlay' := hlay; unfold Ty.layout? at hlay'
    simp only [hnotneg, ↓reduceIte, helay] at hlay'
    cases hsb : Size.fromBytes (esz.bytes * count) with
    | none => rw [hsb] at hlay'; cases hlay'
    | some tot =>
      rw [hsb] at hlay'; cases hlay'
      have hsz_eq : sz.raw = count.toNat * esz.raw := by
        simp only [Size.fromBytes] at hsb
        have hnn : ¬ (esz.bytes * count < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt)
        simp only [hnn, ↓reduceIte, Option.some.injEq] at hsb; subst hsb
        simp only [Size.bytes]
        have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
        conv => lhs; arg 1; arg 2; rw [hce]
        simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]; exact Nat.mul_comm _ _
      have hlay_ret := Ty.layout_eq_ret_of_layout? T elem (.Sized esz al) helay
      have hmul : esz.mulM count = ITree.ret sz := by simp [Size.mulM, hsb, Option.unwrapM, pure, ITree.pure]
      unfold Ty.decode at hdec
      rw [opt_bind_some' _ (LayoutStrategy.Sized esz al) _ (opt_lift_ret' _ _ hlay_ret),
          opt_bind_some' _ esz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
          opt_bind_some' _ sz _ (opt_lift_ret' _ _ hmul)] at hdec
      have hb0 : (SpecList.len bs0 != sz.bytes) = false := by simp [SpecList.len, Size.bytes, hlen]
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hdec
      obtain ⟨vals', hdec_arr, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      have hvals_eq : vals' = vals := Value.Tuple.inj (optionT_run_pure_eq _ _ hret)
      rw [hvals_eq] at hdec_arr
      obtain ⟨ih_env, ih_dec⟩ := decode_arrayElems_validScalars_and_agrees T prog elem esz al hewf helay
        bs0 count.toNat 0 vals (by simp [hlen, hsz_eq]) hv.2 hdec_arr
        (fun w sub hwv hsubl hwdec =>
          ih (sizeOf elem) (by simp at hsz; omega) elem (Nat.le_refl _) w esz al sub hewf helay hwv hsubl hwdec)
      refine ⟨?_, fun bs1 hbs1 hag => ?_⟩
      · intro p hp
        unfold Ty.validScalars at hp; dsimp only at hp
        by_cases hcond : (elem.validScalars T).isEmpty || decide (count ≤ 0)
        · simp only [hcond, ↓reduceIte] at hp; cases hp
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, helay, List.mem_flatMap, List.mem_range] at hp
          rcases hp with ⟨i, hi, hs⟩
          exact ih_env i hi p (by simpa using hs)
      · have hag_i : ∀ i < count.toNat,
            AgreesOn bs1 bs0 (shiftUsedBytes ⟨(0 + i) * esz.raw⟩ (elem.usedBytes T)) := by
          intro i hi u hu hp hf
          by_cases hmt : (elem.usedBytes T).isEmpty
          · have hem : elem.usedBytes T = [] := by cases hl : elem.usedBytes T <;> simp_all
            unfold shiftUsedBytes at hu; rw [hem] at hu; cases hu
          · have hmt_b : (elem.usedBytes T).isEmpty = false := Bool.eq_false_iff.mpr hmt
            have hcgt : decide (count ≤ 0) = false := decide_eq_false (by intro hle; omega)
            have hmem_ub : u ∈ (Ty.Array elem count).usedBytes T := by
              unfold Ty.usedBytes; dsimp only
              simp only [hmt_b, hcgt, Bool.or_self, Bool.false_eq_true, ↓reduceIte, helay,
                List.mem_flatMap, List.mem_range]
              exact ⟨i, hi, by simpa using hu⟩
            exact hag u hmem_ub hp hf
        have hdec_elems := ih_dec bs1 (hbs1.trans hlen.symm) hag_i
        unfold Ty.decode
        rw [opt_bind_some' _ (LayoutStrategy.Sized esz al) _ (opt_lift_ret' _ _ hlay_ret),
            opt_bind_some' _ esz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
            opt_bind_some' _ sz _ (opt_lift_ret' _ _ hmul)]
        have hb1 : (SpecList.len bs1 != sz.bytes) = false := by simp [SpecList.len, Size.bytes, hbs1]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        rw [opt_bind_some' _ vals _ hdec_elems]
        rfl
  | Union fields chunks size align =>
    unfold Ty.layout? at hlay; simp only [Option.some.injEq, LayoutStrategy.Sized.injEq] at hlay
    rcases hlay with ⟨rfl, rfl⟩
    refine ⟨fun p hp => by simp [Ty.validScalars] at hp, fun bs1 hbs1 hag => ?_⟩
    have hwf_c := (Ty.wf_union T prog fields chunks size align hwf).1
    have hsub_eq : ∀ c ∈ chunks, SpecList.subsliceWithLengthM bs1 c.1.bytes c.2.bytes =
        SpecList.subsliceWithLengthM bs0 c.1.bytes c.2.bytes := by
      intro ⟨off, csz⟩ hc
      by_cases hpos : 0 < csz.raw
      · have hm : (off, csz) ∈ (Ty.Union fields chunks size align).usedBytes T := by
          unfold Ty.usedBytes; exact List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩
        exact hag (off, csz) hm hpos (by rw [hlen]; exact hwf_c (off, csz) hc)
      · have hcz : csz.raw = 0 := by omega
        have hfit : off.raw ≤ size.raw := by have := hwf_c (off, csz) hc; dsimp only at this; omega
        rw [subsliceWithLengthM_eq_ret bs1 off.bytes csz.bytes (Int.natCast_nonneg _)
              (Int.natCast_nonneg _) (by simp [Size.bytes, hbs1, hcz, hfit]),
            subsliceWithLengthM_eq_ret bs0 off.bytes csz.bytes (Int.natCast_nonneg _)
              (Int.natCast_nonneg _) (by simp [Size.bytes, hlen, hcz, hfit])]
        simp [Size.bytes, hcz]
    have hcongr : OptionT.run ((Ty.Union fields chunks size align).decode T bs1) =
        OptionT.run ((Ty.Union fields chunks size align).decode T bs0) := by
      unfold Ty.decode
      have hb1 : (SpecList.len bs1 != size.bytes) = false := by simp [SpecList.len, Size.bytes, hbs1]
      have hb0 : (SpecList.len bs0 != size.bytes) = false := by simp [SpecList.len, Size.bytes, hlen]
      simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte]
      rw [list_mapM_subslice_congr' bs1 bs0 chunks (fun c bs => bs.subsliceWithLengthM c.1.bytes c.2.bytes) hsub_eq]
    rw [hcongr]; exact hdec
  | Enum variants dt disc size align =>
    cases variants with | mk entries =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i d data
    unfold Ty.layout? at hlay; simp only [Option.some.injEq, LayoutStrategy.Sized.injEq] at hlay
    rcases hlay with ⟨rfl, rfl⟩
    unfold Ty.decode at hdec
    have hb0 : (SpecList.len bs0 != size.bytes) = false := by simp [SpecList.len, Size.bytes, hlen]
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hdec
    obtain ⟨discOpt, hdisc_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hdisc := optionT_run_lift_eq_ret _ _ hdisc_opt
    obtain ⟨d', hd_opt, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    have hd_eq : discOpt = some d' := by
      have hm := optionT_run_mk_eq_ret _ _ hd_opt
      simp only [pure, ITree.pure, ITree.ret.injEq] at hm; exact hm
    subst hd_eq
    revert h2
    cases hvget : (SpecMap.mk entries).get d' with
    | none =>
      intro h2
      simp only [specPanic] at h2
      cases h2
    | some var =>
      rcases var with ⟨vty, vtag⟩
      intro h2
      dsimp only at h2
      obtain ⟨data', hvdec, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
      have hret' := Value.Variant.inj (optionT_run_pure_eq _ _ hret)
      have hd_eq2 : d' = d := hret'.1
      have hdata_eq : data' = data := hret'.2
      rw [hd_eq2] at hvget hdisc
      rw [hdata_eq] at hvdec
      unfold ValueValid at hv; dsimp only at hv; rw [hvget] at hv; dsimp only at hv
      obtain ⟨hvwf, al_v, hvlay⟩ := Ty.wf_enum T prog ⟨entries⟩ dt disc size align hwf d ⟨vty, vtag⟩ hvget
      have hlt : sizeOf vty < sizeOf (Ty.Enum ⟨entries⟩ dt disc size align) := by
        have _ := SpecMap.get_sizeOf_lt ⟨entries⟩ d hvget
        simp only [Variant.mk.sizeOf_spec, Ty.Enum.sizeOf_spec, SpecMap.mk.sizeOf_spec] at *
        omega
      obtain ⟨henv_v, hdec_v⟩ := ih (sizeOf vty) (by omega) vty (Nat.le_refl _) data size al_v bs0
        hvwf hvlay hv hlen hvdec
      obtain ⟨hdwf, htags_ok⟩ := enum_wf_discr_and_tags ⟨entries⟩ dt disc size align hwf
      have htag_keys := checkDiscrTagsLeDefined_sound T size ⟨entries⟩ bs0 d hlen disc []
        hdwf htags_ok (fun _ hm => by cases hm) hdisc
      obtain ⟨var', hvget', htag_var⟩ := htag_keys
      rw [hvget] at hvget'; cases hvget'
      have henv_var : BytesSatisfyEnv T bs0 (variantValidScalars (vty.validScalars T) vtag) := by
        intro p hp
        unfold variantValidScalars at hp; simp only [List.mem_append] at hp
        rcases hp with hkept | htags
        · simp only [List.mem_filter] at hkept
          exact henv_v p hkept.1
        · simp only [List.mem_filterMap] at htags
          rcases htags with ⟨⟨ot, ⟨it, val⟩⟩, hm_t, hsome⟩
          split at hsome
          · rename_i hpos
            simp only [Option.some.injEq] at hsome
            rcases hsome with ⟨rfl, rfl⟩
            exact htag_var (ot, (it, val)) hm_t hpos
          · cases hsome
      have hmem_e : (d, ⟨vty, vtag⟩) ∈ entries := specMap_get_mem_eq entries d ⟨vty, vtag⟩ hvget
      have hinh := valueValid_implies_isInhabited data vty hv
      have hgal := Ty.wf_implies_checkEnumGaloisWf prog (.Enum ⟨entries⟩ dt disc size align) hwf
      unfold checkEnumGaloisWf at hgal
      obtain ⟨_, hvars, _⟩ := wf_bind_ok _ _ _ hgal
      obtain ⟨_, _, hcomp_fn⟩ := checkEnumGaloisWf_enum_mem disc entries hvars d vty vtag hmem_e
      refine ⟨?_, fun bs1 hbs1 hag => ?_⟩
      · unfold Ty.validScalars
        exact bytesSatisfyEnv_merge T bs0 (enumVariantsValidScalars T entries)
          ⟨_, enumVariantsValidScalars_of_mem' T entries d ⟨vty, vtag⟩ hmem_e hinh, henv_var⟩
      · have hag_v1 : AgreesOn bs1 bs0 (vty.usedBytes T) := by
          intro u hu
          unfold Ty.usedBytes at hag
          exact hag u (enumVariantsUsedBytes_of_mem' T entries d ⟨vty, vtag⟩ hmem_e hinh u (Or.inl hu))
        have hdec_data1 := hdec_v bs1 hbs1 hag_v1
        have htag_b := wf_enum_tagger prog entries dt disc size align hwf d ⟨vty, vtag⟩ hvget
        have henv_bs1 : BytesSatisfyEnv T bs1 (variantValidScalars (vty.validScalars T) vtag) := by
          intro ⟨k, ivs⟩ hk_var
          have hk0 := henv_var (k, ivs) hk_var
          have hk_in_ub : k ∈ enumVariantsUsedBytes T entries := by
            unfold variantValidScalars at hk_var; simp only [List.mem_append] at hk_var
            rcases hk_var with hkept | htags
            · simp only [List.mem_filter] at hkept
              exact enumVariantsUsedBytes_of_mem' T entries d ⟨vty, vtag⟩ hmem_e hinh k
                (Or.inl (validScalars_mem_usedBytes T vty k ivs hkept.1))
            · simp only [List.mem_filterMap] at htags
              rcases htags with ⟨⟨ot, ⟨it, val⟩⟩, hm_t, hsome⟩
              split at hsome
              · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                rcases hsome with ⟨rfl, _⟩
                exact enumVariantsUsedBytes_of_mem' T entries d ⟨vty, vtag⟩ hmem_e hinh _
                  (Or.inr (List.mem_map.mpr ⟨(ot, (it, val)),
                    List.mem_filter.mpr ⟨hm_t, decide_eq_true (htag_b (ot, (it, val)) hm_t).1⟩, rfl⟩))
              · cases hsome
          unfold Ty.usedBytes at hag
          exact bytesSatisfyKey_of_subslice_eq T bs0 bs1 k ivs (hbs1.trans hlen.symm)
            (hag k hk_in_ub hk0.1 hk0.2.1) hk0
        have hdec_disc1 := discr_complete_sound T d bs1 disc _ (hcomp_fn hinh) henv_bs1
        unfold Ty.decode
        have hb1 : (SpecList.len bs1 != size.bytes) = false := by simp [SpecList.len, Size.bytes, hbs1]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        rw [opt_bind_some' _ (some d) _ (opt_lift_ret' _ _ hdec_disc1)]
        change OptionT.run ((OptionT.mk (pure (some d))) >>= _) = _
        rw [opt_bind_some' _ d _ (by simp [OptionT.run_mk, pure, ITree.pure])]
        split
        · rename_i hnone; rw [hvget] at hnone; cases hnone
        · rename_i vty' vtag' hvget''
          rw [hvget] at hvget''; cases hvget''
          rw [opt_bind_some' _ data _ hdec_data1]
          rfl
  | Slice elem =>
    unfold Ty.layout? at hlay
    cases h : elem.layout? T <;> rw [h] at hlay
    · cases hlay
    · rename_i lay; cases lay <;> cases hlay
  | TraitObject _ => unfold Ty.layout? at hlay; cases hlay

theorem Ty.decode_validScalars_and_agrees {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (ty : Ty) (v : Value Prov) (sz : Size) (al : Align)
    (bs0 : SpecList (AbstractByte Prov))
    (hwf : ty.Wf T prog)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hv : ValueValid T prog v ty)
    (hlen : bs0.length = sz.raw)
    (hdec : OptionT.run (ty.decode T bs0) = ITree.ret (some v)) :
    BytesSatisfyEnv T bs0 (ty.validScalars T) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (ty.usedBytes T) →
      OptionT.run (ty.decode T bs1) = ITree.ret (some v)) :=
  decode_validScalars_and_agrees_aux T prog (sizeOf ty) ty (Nat.le_refl _)
    v sz al bs0 hwf hlay hv hlen hdec

end DecodeValidScalarsAndAgrees

section EnumDecodeLemmas

theorem Ty.decode_enum_inv {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (bs : SpecList (AbstractByte Prov)) (v : Value Prov)
    (hdec : OptionT.run ((Ty.Enum variants dt disc size align).decode T bs) = ITree.ret (some v)) :
    ∃ d data var, v = .Variant d data ∧ bs.length = size.raw ∧
      decodeDiscriminant T (fun o s => bs.subsliceWithLengthM o.bytes s.bytes) disc = ITree.ret (some d) ∧
      variants.get d = some var ∧
      OptionT.run (var.ty.decode T bs) = ITree.ret (some data) := by
  unfold Ty.decode at hdec
  by_cases hlen : (SpecList.len bs != size.bytes) = true
  · simp only [hlen, ↓reduceIte, specPanic, bind] at hdec
    cases hdec
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
    have hblen : bs.length = size.raw := by
      have hbeq : (SpecList.len bs == size.bytes) = true := by
        cases h : (SpecList.len bs == size.bytes) <;> simp_all [bne]
      exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
    obtain ⟨discOpt, hdisc_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
    have hdisc := optionT_run_lift_eq_ret _ _ hdisc_opt
    obtain ⟨d, hd_opt, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    have hd_eq : discOpt = some d := by
      have hm := optionT_run_mk_eq_ret _ _ hd_opt
      simp only [pure, ITree.pure, ITree.ret.injEq] at hm; exact hm
    subst hd_eq
    revert h2
    cases hvget : variants.get d with
    | none =>
      intro h2
      simp only [specPanic] at h2
      cases h2
    | some var =>
      rcases var with ⟨vty, vtag⟩
      intro h2
      dsimp only at h2
      obtain ⟨data, hvdec, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
      have hret' := optionT_run_pure_eq _ _ hret
      subst hret'
      exact ⟨d, data, ⟨vty, vtag⟩, rfl, hblen, hdisc, hvget, hvdec⟩

theorem Ty.decode_enum_of_tagger_bytes {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (d : _root_.Int) (var : Variant) (data : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (hvget : variants.get d = some var)
    (hv : ValueValid T prog data var.ty)
    (hlen : bs.length = size.raw)
    (hdec : OptionT.run (var.ty.decode T bs) = ITree.ret (some data))
    (htag : ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
      BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)])) :
    OptionT.run ((Ty.Enum variants dt disc size align).decode T bs) = ITree.ret (some (.Variant d data)) := by
  cases variants with | mk entries =>
  rcases var with ⟨vty, vtag⟩
  obtain ⟨hvwf, al_v, hvlay⟩ := Ty.wf_enum T prog ⟨entries⟩ dt disc size align hwf d ⟨vty, vtag⟩ hvget
  obtain ⟨henv_v, _⟩ := Ty.decode_validScalars_and_agrees prog vty data size al_v bs hvwf hvlay hv hlen hdec
  have henv_var : BytesSatisfyEnv T bs (variantValidScalars (vty.validScalars T) vtag) := by
    intro p hp
    unfold variantValidScalars at hp; simp only [List.mem_append] at hp
    rcases hp with hkept | htags
    · simp only [List.mem_filter] at hkept
      exact henv_v p hkept.1
    · simp only [List.mem_filterMap] at htags
      rcases htags with ⟨⟨ot, ⟨it, val⟩⟩, hm_t, hsome⟩
      split at hsome
      · rename_i hpos
        simp only [Option.some.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact htag (ot, (it, val)) hm_t hpos
      · cases hsome
  have hmem_e := specMap_get_mem_eq entries d ⟨vty, vtag⟩ hvget
  have hinh := valueValid_implies_isInhabited data vty hv
  have hgal := Ty.wf_implies_checkEnumGaloisWf prog (.Enum ⟨entries⟩ dt disc size align) hwf
  unfold checkEnumGaloisWf at hgal
  obtain ⟨_, hvars, _⟩ := wf_bind_ok _ _ _ hgal
  obtain ⟨_, _, hcomp_fn⟩ := checkEnumGaloisWf_enum_mem disc entries hvars d vty vtag hmem_e
  have hdisc := discr_complete_sound T d bs disc _ (hcomp_fn hinh) henv_var
  unfold Ty.decode
  have hb : (SpecList.len bs != size.bytes) = false := by simp [SpecList.len, Size.bytes, hlen]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  rw [opt_bind_some' _ (some d) _ (opt_lift_ret' _ _ hdisc)]
  change OptionT.run ((OptionT.mk (pure (some d))) >>= _) = _
  rw [opt_bind_some' _ d _ (by simp [OptionT.run_mk, pure, ITree.pure])]
  split
  · rename_i hnone; rw [hvget] at hnone; cases hnone
  · rename_i vty' vtag' hvget'
    rw [hvget] at hvget'; cases hvget'
    rw [opt_bind_some' _ data _ hdec]
    rfl

theorem Ty.decode_enum_of_no_tagger {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (d : _root_.Int) (var : Variant) (data : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (hvget : variants.get d = some var)
    (hv : ValueValid T prog data var.ty)
    (hlen : bs.length = size.raw)
    (hdec : OptionT.run (var.ty.decode T bs) = ITree.ret (some data))
    (hnotag : var.tagger.entries = []) :
    OptionT.run ((Ty.Enum variants dt disc size align).decode T bs) = ITree.ret (some (.Variant d data)) :=
  Ty.decode_enum_of_tagger_bytes prog variants dt disc size align d var data bs hwf hvget hv hlen hdec
    (fun _ he => by rw [hnotag] at he; cases he)

theorem Ty.decode_enum_setDiscriminant {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (d : _root_.Int) (var : Variant) (data : Value Prov) (bytes0 bytes1 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (hvget : variants.get d = some var)
    (hv : ValueValid T prog data var.ty)
    (hlen0 : bytes0.length = size.raw)
    (hdec0 : OptionT.run (var.ty.decode T bytes0) = ITree.ret (some data))
    (hdisc : StateT.run (encodeDiscriminant T (fun offset value_bytes =>
      ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
        (liftM (SpecList.writeSubsliceAtIndexM cur offset.bytes value_bytes) : StateT _ PanicM _).bind
          fun next => set next)) var.tagger) bytes0 = ITree.ret (PUnit.unit, bytes1)) :
    bytes1.length = size.raw ∧
    OptionT.run ((Ty.Enum variants dt disc size align).decode T bytes1) = ITree.ret (some (.Variant d data)) := by
  cases variants with | mk entries =>
  rcases var with ⟨vty, vtag⟩
  obtain ⟨hvwf, al_v, hvlay⟩ := Ty.wf_enum T prog ⟨entries⟩ dt disc size align hwf d ⟨vty, vtag⟩ hvget
  obtain ⟨henv0, hdec_ag⟩ := Ty.decode_validScalars_and_agrees prog vty data size al_v bytes0 hvwf hvlay hv hlen0 hdec0
  have hmem_e := specMap_get_mem_eq entries d ⟨vty, vtag⟩ hvget
  have hinh := valueValid_implies_isInhabited data vty hv
  have hgal := Ty.wf_implies_checkEnumGaloisWf prog (.Enum ⟨entries⟩ dt disc size align) hwf
  unfold checkEnumGaloisWf at hgal
  obtain ⟨_, hvars, _⟩ := wf_bind_ok _ _ _ hgal
  obtain ⟨_, hdisj, hcomp_fn⟩ := checkEnumGaloisWf_enum_mem disc entries hvars d vty vtag hmem_e
  have htag := wf_enum_tagger prog entries dt disc size align hwf d ⟨vty, vtag⟩ hvget
  obtain ⟨hlen1, hag_vty, henv1⟩ := variantValidScalars_sound T vty vtag size bytes0 bytes1
    hlen0 henv0 hdisj htag hdisc
  have hdec_data1 := hdec_ag bytes1 hlen1 (fun u hu hpos hfit => hag_vty u hu hpos (by rw [← hlen0]; exact hfit))
  have hdec_disc1 := discr_complete_sound T d bytes1 disc _ (hcomp_fn hinh) henv1
  refine ⟨hlen1, ?_⟩
  unfold Ty.decode
  have hb1 : (SpecList.len bytes1 != size.bytes) = false := by simp [SpecList.len, Size.bytes, hlen1]
  simp only [hb1, Bool.false_eq_true, ↓reduceIte]
  rw [opt_bind_some' _ (some d) _ (opt_lift_ret' _ _ hdec_disc1)]
  change OptionT.run ((OptionT.mk (pure (some d))) >>= _) = _
  rw [opt_bind_some' _ d _ (by simp [OptionT.run_mk, pure, ITree.pure])]
  split
  · rename_i hnone; rw [hvget] at hnone; cases hnone
  · rename_i vty' vtag' hvget'
    rw [hvget] at hvget'; cases hvget'
    rw [opt_bind_some' _ data _ hdec_data1]
    rfl

theorem Ty.decode_enum_replace_variant_bytes {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (d : _root_.Int) (var : Variant) (data0 data1 : Value Prov)
    (bs0 bs1 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (hvget : variants.get d = some var)
    (hv1 : ValueValid T prog data1 var.ty)
    (hlen0 : bs0.length = size.raw)
    (hdec0 : OptionT.run ((Ty.Enum variants dt disc size align).decode T bs0) = ITree.ret (some (.Variant d data0)))
    (hlen1 : bs1.length = size.raw)
    (hdec1 : OptionT.run (var.ty.decode T bs1) = ITree.ret (some data1))
    (hag : ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw → e.1.raw + e.2.1.size.raw ≤ size.raw →
      SpecList.subsliceWithLengthM bs1 e.1.bytes e.2.1.size.bytes =
        SpecList.subsliceWithLengthM bs0 e.1.bytes e.2.1.size.bytes) :
    OptionT.run ((Ty.Enum variants dt disc size align).decode T bs1) = ITree.ret (some (.Variant d data1)) := by
  obtain ⟨d', _, var', heq, _, hdisc0, hvget', _⟩ :=
    Ty.decode_enum_inv variants dt disc size align bs0 (.Variant d data0) hdec0
  cases heq
  rw [hvget] at hvget'; cases hvget'
  obtain ⟨hdwf, htags_ok⟩ := enum_wf_discr_and_tags variants dt disc size align hwf
  obtain ⟨var'', hvget'', hkeys0⟩ := checkDiscrTagsLeDefined_sound T size variants bs0 d hlen0
    disc [] hdwf htags_ok (fun _ hm => by cases hm) hdisc0
  rw [hvget] at hvget''; cases hvget''
  have htag1 : ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
      BytesSatisfyKey T bs1 (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) := by
    intro e he hpos
    have hk0 := hkeys0 e he hpos
    exact bytesSatisfyKey_of_subslice_eq T bs0 bs1 (e.1, e.2.1.size)
      (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) (hlen1.trans hlen0.symm)
      (hag e he hpos (by rw [← hlen0]; exact hk0.2.1)) hk0
  exact Ty.decode_enum_of_tagger_bytes prog variants dt disc size align d var data1 bs1
    hwf hvget hv1 hlen1 hdec1 htag1

end EnumDecodeLemmas

section ContainerDecodeLemmas

theorem Ty.decodeTupleFields_nil {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (vals : List (Value Prov)) :
    OptionT.run (Ty.decodeTupleFields T bs []) = ITree.ret (some vals) ↔ vals = [] := by
  constructor
  · intro h
    unfold Ty.decodeTupleFields at h
    exact (optionT_run_pure_eq _ _ h).symm
  · rintro rfl
    unfold Ty.decodeTupleFields
    exact optionT_run_pure_self []

theorem Ty.decodeTupleFields_cons_iff {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (off : Offset) (fty : Ty) (rest : List (Offset × Ty))
    (fsz : Size) (fal : Align) (hlay : fty.layout? T = some (.Sized fsz fal))
    (vals : List (Value Prov)) :
    OptionT.run (Ty.decodeTupleFields T bs ((off, fty) :: rest)) = ITree.ret (some vals) ↔
      ∃ sub v vs,
        bs.subsliceWithLengthM off.bytes fsz.bytes = ITree.ret sub ∧
        OptionT.run (fty.decode T sub) = ITree.ret (some v) ∧
        OptionT.run (Ty.decodeTupleFields T bs rest) = ITree.ret (some vs) ∧
        vals = v :: vs := by
  have hlay_ret := Ty.layout_eq_ret_of_layout? T fty (.Sized fsz fal) hlay
  constructor
  · intro h
    unfold Ty.decodeTupleFields at h
    rw [opt_bind_some' _ (LayoutStrategy.Sized fsz fal) _ (opt_lift_ret' _ _ hlay_ret),
        opt_bind_some' _ fsz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))] at h
    obtain ⟨sub, hsub_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ h
    have hsub := optionT_run_lift_eq_ret _ _ hsub_opt
    obtain ⟨v, hv, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    obtain ⟨vs, hvs, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
    exact ⟨sub, v, vs, hsub, hv, hvs, (optionT_run_pure_eq _ _ hret).symm⟩
  · rintro ⟨sub, v, vs, hsub, hv, hvs, rfl⟩
    unfold Ty.decodeTupleFields
    rw [opt_bind_some' _ (LayoutStrategy.Sized fsz fal) _ (opt_lift_ret' _ _ hlay_ret),
        opt_bind_some' _ fsz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
        opt_bind_some' _ sub _ (opt_lift_ret' _ _ hsub),
        opt_bind_some' _ v _ hv,
        opt_bind_some' _ vs _ hvs]
    exact optionT_run_pure_self (v :: vs)

theorem Ty.decodeTupleFields_iff {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (hlay : ∀ f ∈ fields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal)) :
    OptionT.run (Ty.decodeTupleFields T bs fields) = ITree.ret (some vals) ↔
      ∃ (hlen : vals.length = fields.length),
        ∀ (i : Nat) (hi : i < fields.length),
          ∃ fsz fal sub, (fields[i]).2.layout? T = some (.Sized fsz fal) ∧
            bs.subsliceWithLengthM (fields[i]).1.bytes fsz.bytes = ITree.ret sub ∧
            OptionT.run ((fields[i]).2.decode T sub) = ITree.ret (some (vals[i]'(hlen ▸ hi))) := by
  induction fields generalizing vals with
  | nil =>
    rw [Ty.decodeTupleFields_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons f rest ih =>
    rcases f with ⟨off, fty⟩
    obtain ⟨fsz, fal, hflay⟩ := hlay (off, fty) (by simp)
    rw [Ty.decodeTupleFields_cons_iff bs off fty rest fsz fal hflay vals]
    constructor
    · rintro ⟨sub, v, vs, hsub, hv, hvs, rfl⟩
      obtain ⟨ih_len, ih_all⟩ := (ih vs (fun q hq => hlay q (List.mem_cons_of_mem _ hq))).mp hvs
      refine ⟨by simp [ih_len], fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨fsz, fal, sub, hflay, hsub, hv⟩
      | succ j => exact ih_all j (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hall⟩
      cases vals with
      | nil => simp at hlen
      | cons v vs =>
        have hlen' : vs.length = rest.length := by simp at hlen; exact hlen
        obtain ⟨fsz', fal', sub, hflay', hsub, hv⟩ := hall 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hflay' hsub hv
        rw [hflay] at hflay'; cases hflay'
        have hrest : OptionT.run (Ty.decodeTupleFields T bs rest) = ITree.ret (some vs) :=
          (ih vs (fun q hq => hlay q (List.mem_cons_of_mem _ hq))).mpr
            ⟨hlen', fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)⟩
        exact ⟨sub, v, vs, hsub, hv, hrest, rfl⟩

theorem Ty.decode_tuple_iff {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (bs : SpecList (AbstractByte Prov)) (v : Value Prov) :
    OptionT.run ((Ty.Tuple fields head none).decode T bs) = ITree.ret (some v) ↔
      bs.length = head.headSizeAndAlign.1.raw ∧
      ∃ vals, v = .Tuple vals ∧
        OptionT.run (Ty.decodeTupleFields T bs fields) = ITree.ret (some vals) := by
  constructor
  · intro hdec
    unfold Ty.decode at hdec
    rw [opt_bind_some' _ () _ (opt_lift_ret' _ () (by simp [assertM, pure, ITree.pure]))] at hdec
    by_cases hlen : (SpecList.len bs != head.headSizeAndAlign.1.bytes) = true
    · simp only [hlen, ↓reduceIte, specPanic, bind] at hdec
      cases hdec
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
      have hblen : bs.length = head.headSizeAndAlign.1.raw := by
        have hbeq : (SpecList.len bs == head.headSizeAndAlign.1.bytes) = true := by
          cases h : (SpecList.len bs == head.headSizeAndAlign.1.bytes) <;> simp_all [bne]
        exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
      obtain ⟨vals, hdec_f, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      exact ⟨hblen, vals, (optionT_run_pure_eq _ _ hret).symm, hdec_f⟩
  · rintro ⟨hlen, vals, rfl, hdec_f⟩
    unfold Ty.decode
    rw [opt_bind_some' _ () _ (opt_lift_ret' _ () (by simp [assertM, pure, ITree.pure]))]
    have hb : (SpecList.len bs != head.headSizeAndAlign.1.bytes) = false := by
      simp [SpecList.len, Size.bytes, hlen]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [opt_bind_some' _ vals _ hdec_f]
    exact optionT_run_pure_self (Value.Tuple vals)

theorem Ty.decodeArrayElems_length {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (idx n : Nat)
    (vals : List (Value Prov))
    (h : OptionT.run (Ty.decodeArrayElems T bs elem esz idx n) = ITree.ret (some vals)) :
    vals.length = n := by
  induction n generalizing idx vals with
  | zero =>
    unfold Ty.decodeArrayElems at h
    have h' := optionT_run_pure_eq _ _ h
    subst h'; rfl
  | succ k ih =>
    unfold Ty.decodeArrayElems at h
    obtain ⟨_, _, h1⟩ := optionT_run_bind_eq_ret _ _ _ h
    obtain ⟨_, _, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
    obtain ⟨vs, hvs, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
    have hret' := optionT_run_pure_eq _ _ hret
    subst hret'
    simp [ih (idx + 1) vs hvs]

theorem Ty.decodeArrayElems_iff_forall {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (idx n : Nat)
    (vals : List (Value Prov)) :
    OptionT.run (Ty.decodeArrayElems T bs elem esz idx n) = ITree.ret (some vals) ↔
      ∃ (hlen : vals.length = n),
        ∀ (k : Nat) (hk : k < n),
          ∃ sub, bs.subsliceWithLengthM (Int.ofNat (idx + k) * esz.bytes) esz.bytes = ITree.ret sub ∧
            OptionT.run (elem.decode T sub) = ITree.ret (some (vals[k]'(hlen ▸ hk))) := by
  induction n generalizing idx vals with
  | zero =>
    unfold Ty.decodeArrayElems
    constructor
    · intro h
      have h' := optionT_run_pure_eq _ _ h
      subst h'
      exact ⟨rfl, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
    · rintro ⟨hlen, _⟩
      have : vals = [] := List.eq_nil_of_length_eq_zero hlen
      subst this
      exact optionT_run_pure_self []
  | succ m ih =>
    constructor
    · intro h
      unfold Ty.decodeArrayElems at h
      obtain ⟨sub, hsub_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ h
      have hsub := optionT_run_lift_eq_ret _ _ hsub_opt
      obtain ⟨v, hv, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
      obtain ⟨vs, hvs, hret⟩ := optionT_run_bind_eq_ret _ _ _ h2
      have hret' := optionT_run_pure_eq _ _ hret
      subst hret'
      obtain ⟨ih_len, ih_all⟩ := (ih (idx + 1) vs).mp hvs
      refine ⟨by simp [ih_len], fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨sub, by simpa using hsub, hv⟩
      | succ j =>
        have ihj := ih_all j (Nat.lt_of_succ_lt_succ hk)
        rw [Nat.add_assoc, Nat.add_comm 1 j] at ihj
        exact ihj
    · rintro ⟨hlen, hall⟩
      cases vals with
      | nil => simp at hlen
      | cons v vs =>
        have hlen' : vs.length = m := by simp at hlen; exact hlen
        obtain ⟨sub, hsub, hv⟩ := hall 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hsub hv
        have hvs : OptionT.run (Ty.decodeArrayElems T bs elem esz (idx + 1) m) = ITree.ret (some vs) :=
          (ih (idx + 1) vs).mpr ⟨hlen', fun j hj => by
            have h := hall (j + 1) (Nat.succ_lt_succ hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using h⟩
        unfold Ty.decodeArrayElems
        rw [opt_bind_some' _ sub _ (opt_lift_ret' _ _ (by simpa using hsub)),
            opt_bind_some' _ v _ hv,
            opt_bind_some' _ vs _ hvs]
        exact optionT_run_pure_self (v :: vs)

theorem Ty.decodeArrayElems_add {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (idx n1 n2 : Nat)
    (vals : List (Value Prov)) :
    OptionT.run (Ty.decodeArrayElems T bs elem esz idx (n1 + n2)) = ITree.ret (some vals) ↔
      ∃ vals1 vals2, vals = vals1 ++ vals2 ∧
        OptionT.run (Ty.decodeArrayElems T bs elem esz idx n1) = ITree.ret (some vals1) ∧
        OptionT.run (Ty.decodeArrayElems T bs elem esz (idx + n1) n2) = ITree.ret (some vals2) := by
  rw [Ty.decodeArrayElems_iff_forall]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨vals.take n1, vals.drop n1, (List.take_append_drop n1 vals).symm, ?_, ?_⟩
    · rw [Ty.decodeArrayElems_iff_forall]
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      obtain ⟨sub, hsub, hv⟩ := hall k (by omega)
      exact ⟨sub, hsub, by simpa [List.getElem_take] using hv⟩
    · rw [Ty.decodeArrayElems_iff_forall]
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      obtain ⟨sub, hsub, hv⟩ := hall (n1 + k) (by omega)
      rw [← Nat.add_assoc] at hsub
      exact ⟨sub, hsub, by
        have hdrop : (vals.drop n1)[k]'(by simp [hlen]; omega) = vals[n1 + k]'(by omega) :=
          List.getElem_drop
        rw [hdrop]; exact hv⟩
  · rintro ⟨vals1, vals2, rfl, h1, h2⟩
    obtain ⟨hl1, hall1⟩ := (Ty.decodeArrayElems_iff_forall bs elem esz idx n1 vals1).mp h1
    obtain ⟨hl2, hall2⟩ := (Ty.decodeArrayElems_iff_forall bs elem esz (idx + n1) n2 vals2).mp h2
    refine ⟨by simp [hl1, hl2], fun k hk => ?_⟩
    by_cases hlt : k < n1
    · obtain ⟨sub, hsub, hv⟩ := hall1 k hlt
      exact ⟨sub, hsub, by
        have happ : (vals1 ++ vals2)[k]'(by simp [hl1, hl2]; omega) = vals1[k]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [happ]; exact hv⟩
    · have hk2 : k - n1 < n2 := by omega
      obtain ⟨sub, hsub, hv⟩ := hall2 (k - n1) hk2
      have hidx : idx + n1 + (k - n1) = idx + k := by omega
      rw [hidx] at hsub
      exact ⟨sub, hsub, by
        have happ : (vals1 ++ vals2)[k]'(by simp [hl1, hl2]; omega) = vals2[k - n1]'(by omega) := by
          rw [List.getElem_append_right (by omega)]; simp [hl1]
        rw [happ]; exact hv⟩

theorem Ty.decodeArrayElems_split {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs1 bs2 : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (n1 n2 : Nat)
    (hlen1 : bs1.length = n1 * esz.raw) (vals : List (Value Prov)) :
    OptionT.run (Ty.decodeArrayElems T (bs1 ++ bs2) elem esz 0 (n1 + n2)) = ITree.ret (some vals) ↔
      ∃ vals1 vals2, vals = vals1 ++ vals2 ∧
        OptionT.run (Ty.decodeArrayElems T bs1 elem esz 0 n1) = ITree.ret (some vals1) ∧
        OptionT.run (Ty.decodeArrayElems T bs2 elem esz 0 n2) = ITree.ret (some vals2) := by
  rw [Ty.decodeArrayElems_add]
  have hleft : ∀ vals1,
      OptionT.run (Ty.decodeArrayElems T (bs1 ++ bs2) elem esz 0 n1) = ITree.ret (some vals1) ↔
      OptionT.run (Ty.decodeArrayElems T bs1 elem esz 0 n1) = ITree.ret (some vals1) := by
    intro vals1
    rw [Ty.decodeArrayElems_iff_forall, Ty.decodeArrayElems_iff_forall]
    constructor <;> rintro ⟨hl, hall⟩ <;> refine ⟨hl, fun k hk => ?_⟩
    · obtain ⟨sub, hsub, hv⟩ := hall k hk
      have hfit : k * esz.raw + esz.raw ≤ bs1.length := by
        rw [hlen1]
        have : (k + 1) * esz.raw ≤ n1 * esz.raw := Nat.mul_le_mul_right esz.raw hk
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have heq_sub : SpecList.subsliceWithLengthM (bs1 ++ bs2) (Int.ofNat (0 + k) * esz.bytes) esz.bytes =
          SpecList.subsliceWithLengthM bs1 (Int.ofNat (0 + k) * esz.bytes) esz.bytes := by
        have hmul : Int.ofNat (0 + k) * esz.bytes = Int.ofNat (k * esz.raw) := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [hmul]
        exact subsliceWithLengthM_append_left bs1 bs2 (Int.ofNat (k * esz.raw)) esz.bytes
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Size.bytes]; exact hfit)
      rw [heq_sub] at hsub
      exact ⟨sub, hsub, hv⟩
    · obtain ⟨sub, hsub, hv⟩ := hall k hk
      have hfit : k * esz.raw + esz.raw ≤ bs1.length := by
        rw [hlen1]
        have : (k + 1) * esz.raw ≤ n1 * esz.raw := Nat.mul_le_mul_right esz.raw hk
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have heq_sub : SpecList.subsliceWithLengthM (bs1 ++ bs2) (Int.ofNat (0 + k) * esz.bytes) esz.bytes =
          SpecList.subsliceWithLengthM bs1 (Int.ofNat (0 + k) * esz.bytes) esz.bytes := by
        have hmul : Int.ofNat (0 + k) * esz.bytes = Int.ofNat (k * esz.raw) := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [hmul]
        exact subsliceWithLengthM_append_left bs1 bs2 (Int.ofNat (k * esz.raw)) esz.bytes
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Size.bytes]; exact hfit)
      rw [← heq_sub] at hsub
      exact ⟨sub, hsub, hv⟩
  have hright : ∀ vals2,
      OptionT.run (Ty.decodeArrayElems T (bs1 ++ bs2) elem esz (0 + n1) n2) = ITree.ret (some vals2) ↔
      OptionT.run (Ty.decodeArrayElems T bs2 elem esz 0 n2) = ITree.ret (some vals2) := by
    intro vals2
    rw [Ty.decodeArrayElems_iff_forall, Ty.decodeArrayElems_iff_forall]
    constructor <;> rintro ⟨hl, hall⟩ <;> refine ⟨hl, fun k hk => ?_⟩
    · obtain ⟨sub, hsub, hv⟩ := hall k hk
      have heq_sub : SpecList.subsliceWithLengthM (bs1 ++ bs2) (Int.ofNat (0 + n1 + k) * esz.bytes) esz.bytes =
          SpecList.subsliceWithLengthM bs2 (Int.ofNat (0 + k) * esz.bytes) esz.bytes := by
        have h1 : Int.ofNat (0 + n1 + k) * esz.bytes = Int.ofNat (bs1.length + k * esz.raw) := by
          rw [hlen1, Nat.zero_add, ← Nat.add_mul]
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        have h2 : Int.ofNat (0 + k) * esz.bytes = Int.ofNat (k * esz.raw) := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1, h2]
        exact subsliceWithLengthM_append_right bs1 bs2 (k * esz.raw) esz.raw
      rw [heq_sub] at hsub
      exact ⟨sub, hsub, hv⟩
    · obtain ⟨sub, hsub, hv⟩ := hall k hk
      have heq_sub : SpecList.subsliceWithLengthM (bs1 ++ bs2) (Int.ofNat (0 + n1 + k) * esz.bytes) esz.bytes =
          SpecList.subsliceWithLengthM bs2 (Int.ofNat (0 + k) * esz.bytes) esz.bytes := by
        have h1 : Int.ofNat (0 + n1 + k) * esz.bytes = Int.ofNat (bs1.length + k * esz.raw) := by
          rw [hlen1, Nat.zero_add, ← Nat.add_mul]
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        have h2 : Int.ofNat (0 + k) * esz.bytes = Int.ofNat (k * esz.raw) := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1, h2]
        exact subsliceWithLengthM_append_right bs1 bs2 (k * esz.raw) esz.raw
      rw [← heq_sub] at hsub
      exact ⟨sub, hsub, hv⟩
  constructor <;> rintro ⟨v1, v2, rfl, hv1, hv2⟩
  · exact ⟨v1, v2, rfl, (hleft v1).mp hv1, (hright v2).mp hv2⟩
  · exact ⟨v1, v2, rfl, (hleft v1).mpr hv1, (hright v2).mpr hv2⟩

theorem Ty.decodeArrayElems_append {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs1 bs2 : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (n1 n2 : Nat)
    (hlen1 : bs1.length = n1 * esz.raw) (vals1 vals2 : List (Value Prov))
    (h1 : OptionT.run (Ty.decodeArrayElems T bs1 elem esz 0 n1) = ITree.ret (some vals1))
    (h2 : OptionT.run (Ty.decodeArrayElems T bs2 elem esz 0 n2) = ITree.ret (some vals2)) :
    OptionT.run (Ty.decodeArrayElems T (bs1 ++ bs2) elem esz 0 (n1 + n2)) = ITree.ret (some (vals1 ++ vals2)) :=
  (Ty.decodeArrayElems_split bs1 bs2 elem esz n1 n2 hlen1 (vals1 ++ vals2)).mpr
    ⟨vals1, vals2, rfl, h1, h2⟩

theorem Ty.decodeArrayElems_one_iff {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (bs : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (idx : Nat) (vals : List (Value Prov)) :
    OptionT.run (Ty.decodeArrayElems T bs elem esz idx 1) = ITree.ret (some vals) ↔
      ∃ sub v, bs.subsliceWithLengthM (Int.ofNat idx * esz.bytes) esz.bytes = ITree.ret sub ∧
        OptionT.run (elem.decode T sub) = ITree.ret (some v) ∧ vals = [v] := by
  rw [Ty.decodeArrayElems_iff_forall]
  constructor
  · rintro ⟨hlen, hall⟩
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨sub, hsub, hv⟩ := hall 0 (Nat.zero_lt_one)
    exact ⟨sub, v, by simpa using hsub, hv, rfl⟩
  · rintro ⟨sub, v, hsub, hv, rfl⟩
    refine ⟨rfl, fun k hk => ?_⟩
    have : k = 0 := by omega
    subst this
    exact ⟨sub, by simpa using hsub, hv⟩

theorem Ty.decode_array_inv {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (prog : Program) (elem : Ty) (count : _root_.Int)
    (bs : SpecList (AbstractByte Prov)) (v : Value Prov)
    (hcnt : 0 ≤ count) (hewf : elem.Wf T prog)
    (hdec : OptionT.run ((Ty.Array elem count).decode T bs) = ITree.ret (some v)) :
    ∃ esz eal vals, elem.layout? T = some (.Sized esz eal) ∧
      bs.length = count.toNat * esz.raw ∧ v = .Tuple vals ∧
      OptionT.run (Ty.decodeArrayElems T bs elem esz 0 count.toNat) = ITree.ret (some vals) := by
  unfold Ty.decode at hdec
  obtain ⟨lay, hlay_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ hdec
  have hlay_ret := optionT_run_lift_eq_ret _ _ hlay_opt
  have hlay? := Ty.layout_ret_of_wf hewf hlay_ret
  obtain ⟨esz, hesz_opt, h2⟩ := optionT_run_bind_eq_ret _ _ _ h1
  have hesz_ret := optionT_run_lift_eq_ret _ _ hesz_opt
  cases lay with
  | Sized s a =>
    simp only [LayoutStrategy.expectSize, pure, ITree.pure, ITree.ret.injEq] at hesz_ret
    subst hesz_ret
    obtain ⟨fsz, hfsz_opt, h3⟩ := optionT_run_bind_eq_ret _ _ _ h2
    have hfsz_ret := optionT_run_lift_eq_ret _ _ hfsz_opt
    simp only [Size.mulM] at hfsz_ret
    have hsb := unwrapM_eq_ret _ _ _ hfsz_ret
    have hsz_eq : fsz.raw = count.toNat * s.raw := by
      simp only [Size.fromBytes] at hsb
      have hnn : ¬ (s.bytes * count < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt)
      simp only [hnn, ↓reduceIte, Option.some.injEq] at hsb; subst hsb
      simp only [Size.bytes]
      have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
      conv => lhs; arg 1; arg 2; rw [hce]
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]; exact Nat.mul_comm _ _
    by_cases hlen : (SpecList.len bs != fsz.bytes) = true
    · simp only [hlen, ↓reduceIte, specPanic, bind] at h3
      cases h3
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h3
      have hblen : bs.length = count.toNat * s.raw := by
        have hbeq : (SpecList.len bs == fsz.bytes) = true := by
          cases h : (SpecList.len bs == fsz.bytes) <;> simp_all [bne]
        have := Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
        omega
      obtain ⟨vals, hdec_arr, hret⟩ := optionT_run_bind_eq_ret _ _ _ h3
      exact ⟨s, a, vals, hlay?, hblen, (optionT_run_pure_eq _ _ hret).symm, hdec_arr⟩
  | _ => simp [LayoutStrategy.expectSize, specPanic] at hesz_ret

theorem Ty.decode_array_iff {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (elem : Ty) (count : _root_.Int) (esz : Size) (eal : Align)
    (bs : SpecList (AbstractByte Prov)) (v : Value Prov)
    (hcnt : 0 ≤ count)
    (helay : elem.layout? T = some (.Sized esz eal)) :
    OptionT.run ((Ty.Array elem count).decode T bs) = ITree.ret (some v) ↔
      bs.length = count.toNat * esz.raw ∧
      ∃ vals, v = .Tuple vals ∧
        OptionT.run (Ty.decodeArrayElems T bs elem esz 0 count.toNat) = ITree.ret (some vals) := by
  have hlay_ret := Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) helay
  have hnn : ¬ (esz.bytes * count < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt)
  let fsz : Size := ⟨(esz.bytes * count).toNat⟩
  have hsb : Size.fromBytes (esz.bytes * count) = some fsz := by simp [Size.fromBytes, hnn, fsz]
  have hmul : esz.mulM count = ITree.ret fsz := by simp [Size.mulM, hsb, Option.unwrapM, pure, ITree.pure]
  have hsz_eq : fsz.raw = count.toNat * esz.raw := by
    simp only [fsz, Size.bytes]
    have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
    conv => lhs; arg 1; arg 2; rw [hce]
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]; exact Nat.mul_comm _ _
  constructor
  · intro hdec
    unfold Ty.decode at hdec
    rw [opt_bind_some' _ (LayoutStrategy.Sized esz eal) _ (opt_lift_ret' _ _ hlay_ret),
        opt_bind_some' _ esz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
        opt_bind_some' _ fsz _ (opt_lift_ret' _ _ hmul)] at hdec
    by_cases hlen : (SpecList.len bs != fsz.bytes) = true
    · simp only [hlen, ↓reduceIte, specPanic, bind] at hdec
      cases hdec
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
      have hblen : bs.length = count.toNat * esz.raw := by
        have hbeq : (SpecList.len bs == fsz.bytes) = true := by
          cases h : (SpecList.len bs == fsz.bytes) <;> simp_all [bne]
        have := Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
        omega
      obtain ⟨vals, hdec_arr, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      exact ⟨hblen, vals, (optionT_run_pure_eq _ _ hret).symm, hdec_arr⟩
  · rintro ⟨hlen, vals, rfl, hdec_arr⟩
    unfold Ty.decode
    rw [opt_bind_some' _ (LayoutStrategy.Sized esz eal) _ (opt_lift_ret' _ _ hlay_ret),
        opt_bind_some' _ esz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
        opt_bind_some' _ fsz _ (opt_lift_ret' _ _ hmul)]
    have hb : (SpecList.len bs != fsz.bytes) = false := by simp [SpecList.len, Size.bytes, hlen, hsz_eq]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [opt_bind_some' _ vals _ hdec_arr]
    exact optionT_run_pure_self (Value.Tuple vals)

private theorem list_mapM_subslice_iff {Prov : Type}
    (bs : SpecList (AbstractByte Prov)) :
    ∀ (l : List (Offset × Size)) (res : List (SpecList (AbstractByte Prov))),
      OptionT.run (l.mapM fun (offset, csize) =>
        (liftM (bs.subsliceWithLengthM offset.bytes csize.bytes) : OptionM PanicSig _)) =
        ITree.ret (some res) ↔
      ∃ (hlen : res.length = l.length),
        ∀ (i : Nat) (hi : i < l.length),
          bs.subsliceWithLengthM (l[i]).1.bytes (l[i]).2.bytes = ITree.ret (res[i]'(hlen ▸ hi))
  | [], res => by
    constructor
    · intro h
      simp only [List.mapM_nil] at h
      have h' := optionT_run_pure_eq _ _ h
      subst h'
      exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · rintro ⟨hlen, _⟩
      have : res = [] := List.eq_nil_of_length_eq_zero hlen
      subst this
      simp only [List.mapM_nil]
      exact optionT_run_pure_self []
  | (off, csz) :: rest, res => by
    constructor
    · intro h
      simp only [List.mapM_cons] at h
      obtain ⟨sub, hsub_opt, h1⟩ := optionT_run_bind_eq_ret _ _ _ h
      have hsub := optionT_run_lift_eq_ret _ _ hsub_opt
      obtain ⟨subs, hsubs, hret⟩ := optionT_run_bind_eq_ret _ _ _ h1
      have hret' := optionT_run_pure_eq _ _ hret
      subst hret'
      obtain ⟨ih_len, ih_all⟩ := (list_mapM_subslice_iff bs rest subs).mp hsubs
      refine ⟨by simp [ih_len], fun i hi => ?_⟩
      cases i with
      | zero => exact hsub
      | succ j => exact ih_all j (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hall⟩
      cases res with
      | nil => simp at hlen
      | cons sub subs =>
        have hlen' : subs.length = rest.length := by simp at hlen; exact hlen
        have hsub := hall 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hsub
        have hsubs := (list_mapM_subslice_iff bs rest subs).mpr ⟨hlen', fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)⟩
        simp only [List.mapM_cons]
        rw [opt_bind_some' _ sub _ (opt_lift_ret' _ _ hsub),
            opt_bind_some' _ subs _ hsubs]
        exact optionT_run_pure_self (sub :: subs)

theorem Ty.decode_union_iff {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (fields : List (Offset × Ty)) (chunks : SpecList (Offset × Size))
    (size : Size) (align : Align)
    (bs : SpecList (AbstractByte Prov)) (v : Value Prov) :
    OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some v) ↔
      bs.length = size.raw ∧
      ∃ chunkData, v = .Union chunkData ∧ ∃ (hlen : chunkData.length = chunks.length),
        ∀ (i : Nat) (hi : i < chunks.length),
          bs.subsliceWithLengthM (chunks[i]).1.bytes (chunks[i]).2.bytes =
            ITree.ret (chunkData[i]'(hlen ▸ hi)) := by
  constructor
  · intro hdec
    unfold Ty.decode at hdec
    by_cases hlen : (SpecList.len bs != size.bytes) = true
    · simp only [hlen, ↓reduceIte, specPanic, bind] at hdec
      cases hdec
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
      have hblen : bs.length = size.raw := by
        have hbeq : (SpecList.len bs == size.bytes) = true := by
          cases h : (SpecList.len bs == size.bytes) <;> simp_all [bne]
        exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
      obtain ⟨chunkData, hmap_dec, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      obtain ⟨hclen, hchunks⟩ := (list_mapM_subslice_iff bs chunks chunkData).mp hmap_dec
      exact ⟨hblen, chunkData, (optionT_run_pure_eq _ _ hret).symm, hclen, hchunks⟩
  · rintro ⟨hlen, chunkData, rfl, hclen, hchunks⟩
    unfold Ty.decode
    have hb : (SpecList.len bs != size.bytes) = false := by simp [SpecList.len, Size.bytes, hlen]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hmap_dec := (list_mapM_subslice_iff bs chunks chunkData).mpr ⟨hclen, hchunks⟩
    rw [opt_bind_some' _ chunkData _ hmap_dec]
    exact optionT_run_pure_self (Value.Union chunkData)

end ContainerDecodeLemmas

end MiniRust
