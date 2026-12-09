import Proofs.LLBC.Poly.ReprInversion
import Proofs.LLBC.Poly.MonoSound

/-!
# Soundness & Well-Formedness of Polymorphic Type Resolution (`resolvePoly?`)

Proves well-formedness (`Ty.Wf`, `Ty.layout?`, `PointeeInfo.checkWf`, `Program.traits.containsKey`)
for `resolveMetaKind?`, `resolveTraitRef?`, `resolvePoly?`, and `resolvePointee?`, and provides
the ADT oracle inversion bridge (`resolvePoly?_adt_oracle_repr`, `buildEntryEnv?_eq_of_matchesKey`,
`resolvePoly?_struct_inv`, `resolvePoly?_union_inv`, `resolvePoly?_enum_inv`) for `LLBC.InstCtx`
and `LLBC.ValOwn`.
-/

namespace LLBC.Poly

open Specr MiniRust MiniRust.Poly

/-! ## Section 1: Well-Formedness Predicates -/

section WfPredicates

/-- Target-level basic size and alignment well-formedness required by `Ty.checkWf` on scalars,
    pointers, unit, and never types. -/
def TargetBasicWf (T : Type) [Target T] : Bool :=
  Target.validSize T Size.ZERO &&
  Target.validSize T (Size.fromBytesConst 1) &&
  Target.validSize T (Size.fromBytesConst 4) &&
  Target.validSize T (Target.ptrSize T) &&
  Target.validSize T ((Target.ptrSize T).mulNat 2) &&
  ((Target.ptrSize T).bytes % (Target.ptrAlign T).bytes == 0)

/-- Pattern compatibility check matching the inner primitive check of `Ty.checkWf` on
    `.PatternedPrim ty pat`. -/
def checkPatternCompat (ty : Ty) (pat : PrimPattern) : WfM Unit :=
  match ty, pat with
  | .Int int_ty, .PatternedInt niches =>
    for (start, «end») in niches do
      ensureWfPure (start < «end») "Type::PatternedPrim: Niches must be non-empty intervals!"
      ensureWfPure (int_ty.canRepresent start) "Type::PatternedPrim: Niches must be contained in possible values of type!"
      ensureWfPure (int_ty.canRepresent («end» - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!"
  | .Ptr (.Raw _), .PatternedPtrNonNull => .ok ()
  | _, _ => throwWf "Type::PatternedPrim: pattern does not match inner type"

/-- Core well-formedness (without recursive `dynAssocs`) of a `ResolvedTy`. -/
structure ResolvedTyCoreWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  ty_wf : r.ty.Wf T prog
  layout_eq : r.ty.layout? T = some r.pointee.layout
  pointee_wf : r.pointee.checkWf T prog = .ok ()

/-- Core pointee-safe well-formedness (without recursive `dynAssocs`) of a `ResolvedTy`. -/
structure ResolvedTyMetaCoreWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  pointee_wf : r.pointee.checkWf T prog = .ok ()
  full_of : (r.isPointeeOnly = false ∨ r.pointee.layout.isSized = true) → ResolvedTyCoreWf T prog r

mutual
  /-- Recursive lifting of a `ResolvedTy` predicate over `DynAssocVal`. -/
  def DynAssocValAll (P : ResolvedTy → Prop) : DynAssocVal → Prop
    | .val ty pointee isPointeeOnly nicheTree poTree dynAssocs dynAssocDestructs
        dynAssocArgKeys dynAssocValKeys nominalKey rawUnpin? rawUnsafeUnpin? =>
      P { ty, pointee, isPointeeOnly, nicheTree, poTree, dynAssocs, dynAssocDestructs,
          dynAssocArgKeys, dynAssocValKeys, nominalKey, rawUnpin?, rawUnsafeUnpin? } ∧
      DynAssocListAll P dynAssocs

  def DynAssocOptAll (P : ResolvedTy → Prop) : Option DynAssocVal → Prop
    | none => True
    | some v => DynAssocValAll P v

  def DynAssocListAll (P : ResolvedTy → Prop) :
      List (Nat × Nat × List Nat × Option DynAssocVal) → Prop
    | [] => True
    | (_, _, _, v?) :: rest => DynAssocOptAll P v? ∧ DynAssocListAll P rest
end

mutual
  theorem DynAssocValAll.mono {P Q : ResolvedTy → Prop} (hPQ : ∀ r, P r → Q r) :
      ∀ {v}, DynAssocValAll P v → DynAssocValAll Q v
    | .val _ _ _ _ _ _ _ _ _ _ _ _, h => ⟨hPQ _ h.1, DynAssocListAll.mono hPQ h.2⟩

  theorem DynAssocOptAll.mono {P Q : ResolvedTy → Prop} (hPQ : ∀ r, P r → Q r) :
      ∀ {o}, DynAssocOptAll P o → DynAssocOptAll Q o
    | none, _ => trivial
    | some _, h => DynAssocValAll.mono hPQ h

  theorem DynAssocListAll.mono {P Q : ResolvedTy → Prop} (hPQ : ∀ r, P r → Q r) :
      ∀ {xs}, DynAssocListAll P xs → DynAssocListAll Q xs
    | [], _ => trivial
    | (_, _, _, _) :: _, h => ⟨DynAssocOptAll.mono hPQ h.1, DynAssocListAll.mono hPQ h.2⟩
end

theorem dynAssocListAll_mem {P : ResolvedTy → Prop} :
    ∀ {xs : List (Nat × Nat × List Nat × Option DynAssocVal)},
      DynAssocListAll P xs →
      ∀ p ∈ xs, ∀ v, p.2.2.2 = some v → P v.toResolvedTy ∧ DynAssocListAll P v.toResolvedTy.dynAssocs
  | (_, _, _, v?) :: _, h, p, hp, v, hv => by
    cases hp with
    | head =>
      simp only at hv
      subst hv
      cases v with
      | val _ _ _ _ _ _ _ _ _ _ _ _ => exact h.1
    | tail _ hp => exact dynAssocListAll_mem h.2 p hp v hv

theorem dynAssocListAll_of_forall {P : ResolvedTy → Prop} :
    ∀ {xs : List (Nat × Nat × List Nat × Option DynAssocVal)},
      (∀ p ∈ xs, ∀ v, p.2.2.2 = some v → P v.toResolvedTy ∧ DynAssocListAll P v.toResolvedTy.dynAssocs) →
      DynAssocListAll P xs
  | [], _ => trivial
  | (a, b, sp, v?) :: rest, h => by
    refine ⟨?_, dynAssocListAll_of_forall (fun p hp => h p (List.Mem.tail _ hp))⟩
    cases v? with
    | none => trivial
    | some v =>
      have hv := h (a, b, sp, some v) (List.Mem.head _) v rfl
      cases v with
      | val _ _ _ _ _ _ _ _ _ _ _ _ => exact hv

/-- Full well-formedness of a resolved type `r` under `[Target T]` and `prog`. -/
structure ResolvedTyWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  ty_wf : r.ty.Wf T prog
  layout_eq : r.ty.layout? T = some r.pointee.layout
  pointee_wf : r.pointee.checkWf T prog = .ok ()
  dynAssocs_wf : DynAssocListAll (ResolvedTyCoreWf T prog) r.dynAssocs

theorem ResolvedTyWf.toCoreWf {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyWf T prog r) : ResolvedTyCoreWf T prog r :=
  ⟨h.ty_wf, h.layout_eq, h.pointee_wf⟩

theorem ResolvedTyWf.dynAssoc_mem {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyWf T prog r) {p} (hp : p ∈ r.dynAssocs) {v} (hv : p.2.2.2 = some v) :
    ResolvedTyWf T prog v.toResolvedTy := by
  obtain ⟨hc, hda⟩ := dynAssocListAll_mem h.dynAssocs_wf p hp v hv
  exact ⟨hc.ty_wf, hc.layout_eq, hc.pointee_wf, hda⟩

/-- Pointee-safe well-formedness of a resolved type `r`, allowing temporary unsized
    `isPointeeOnly := true` placeholders constructed inside `resolveMetaKind?`. -/
structure ResolvedTyMetaWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  pointee_wf : r.pointee.checkWf T prog = .ok ()
  full_of : (r.isPointeeOnly = false ∨ r.pointee.layout.isSized = true) → ResolvedTyCoreWf T prog r
  dynAssocs_meta_wf : DynAssocListAll (ResolvedTyMetaCoreWf T prog) r.dynAssocs

theorem ResolvedTyMetaWf.toMetaCoreWf {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyMetaWf T prog r) : ResolvedTyMetaCoreWf T prog r :=
  ⟨h.pointee_wf, h.full_of⟩

theorem ResolvedTyMetaWf.dynAssoc_mem {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyMetaWf T prog r) {p} (hp : p ∈ r.dynAssocs) {v} (hv : p.2.2.2 = some v) :
    ResolvedTyMetaWf T prog v.toResolvedTy := by
  obtain ⟨hc, hda⟩ := dynAssocListAll_mem h.dynAssocs_meta_wf p hp v hv
  exact ⟨hc.pointee_wf, hc.full_of, hda⟩

theorem ResolvedTyWf.toMetaWf {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyWf T prog r) : ResolvedTyMetaWf T prog r where
  pointee_wf := h.pointee_wf
  full_of _ := h.toCoreWf
  dynAssocs_meta_wf := DynAssocListAll.mono (fun _ hc => ⟨hc.pointee_wf, fun _ => hc⟩) h.dynAssocs_wf

/-- Generic lifting of a `ResolvedTy` predicate over `ResolvedTraitRef`. -/
def ResolvedTraitRefAll (P : ResolvedTy → Prop) : ResolvedTraitRef → Prop
  | .Impl _ tys _ trs =>
    (∀ r ∈ tys, P r) ∧ (∀ tr ∈ trs, ResolvedTraitRefAll P tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, P p.2
  | .Dyn _ tys _ dynAssocs _ _ _ _ _ =>
    (∀ r ∈ tys, P r) ∧ (∀ p ∈ dynAssocs, ∀ r, p.2.2.2 = some r → P r)
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

/-- Well-formedness of a `ResolvedTraitRef` under `[Target T]` and `prog`. -/
abbrev ResolvedTraitRefWf (T : Type) [Target T] (prog : Program) : ResolvedTraitRef → Prop :=
  ResolvedTraitRefAll (ResolvedTyWf T prog)

/-- Pointee-safe well-formedness of a `ResolvedTraitRef` (for `resolveMetaKind?`). -/
abbrev ResolvedTraitRefMetaWf (T : Type) [Target T] (prog : Program) : ResolvedTraitRef → Prop :=
  ResolvedTraitRefAll (ResolvedTyMetaWf T prog)

/-- Generic lifting of a `ResolvedTy` predicate over `MonoEnv`. -/
def MonoEnvAll (P : ResolvedTy → Prop) (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, P r) ∧
  (∀ tr ∈ env.traitArgs, ResolvedTraitRefAll P tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → ResolvedTraitRefAll P tr)

/-- Well-formedness of a monomorphization environment `env`. -/
abbrev MonoEnvWf (T : Type) [Target T] (prog : Program) : MonoEnv → Prop :=
  MonoEnvAll (ResolvedTyWf T prog)

/-- Pointee-safe well-formedness of `env` (for `resolveMetaKind?`). -/
abbrev MonoEnvMetaWf (T : Type) [Target T] (prog : Program) : MonoEnv → Prop :=
  MonoEnvAll (ResolvedTyMetaWf T prog)

theorem ResolvedTraitRefAll.mono {P Q : ResolvedTy → Prop} (hPQ : ∀ r, P r → Q r) :
    ∀ {tr}, ResolvedTraitRefAll P tr → ResolvedTraitRefAll Q tr
  | .Impl _ _ _ _, h => by
    simp only [ResolvedTraitRefAll] at h ⊢
    exact ⟨fun r hr => hPQ r (h.1 r hr), fun tr htr => ResolvedTraitRefAll.mono hPQ (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simp only [ResolvedTraitRefAll] at h ⊢
    exact fun p hp => hPQ p.2 (h p hp)
  | .Dyn _ _ _ _ _ _ _ _ _, h => by
    simp only [ResolvedTraitRefAll] at h ⊢
    exact ⟨fun r hr => hPQ r (h.1 r hr), fun p hp r hr => hPQ r (h.2 p hp r hr)⟩
  | .NoopDestruct, _ => by simp [ResolvedTraitRefAll]
  | .UnknownDestruct, _ => by simp [ResolvedTraitRefAll]
  | .UnsupportedDynAssocBound _, _ => by simp [ResolvedTraitRefAll]
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

theorem MonoEnvAll.mono {P Q : ResolvedTy → Prop} (hPQ : ∀ r, P r → Q r)
    {env : MonoEnv} (h : MonoEnvAll P env) : MonoEnvAll Q env :=
  ⟨fun r hr => hPQ r (h.1 r hr),
   fun tr htr => ResolvedTraitRefAll.mono hPQ (h.2.1 tr htr),
   fun tr htr => ResolvedTraitRefAll.mono hPQ (h.2.2 tr htr)⟩

theorem MonoEnvWf.toMetaWf {T : Type} [Target T] {prog : Program} {env : MonoEnv}
    (h : MonoEnvWf T prog env) : MonoEnvMetaWf T prog env :=
  MonoEnvAll.mono (fun _ => ResolvedTyWf.toMetaWf) h

/-- Minimal well-formedness conditions on `bundle.polyTypes`, `bundle.adts`, and `[Target T]`
    required by `Ty.checkWf` that `resolvePoly?` does not check dynamically. -/
structure BundlePolyTysWf (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Prop where
  target_wf : TargetBasicWf T = true
  int_wf : ∀ it, PolyTyDef.Int it ∈ bundle.polyTypes.toList → Target.validSize T it.size = true
  dyn_trait_wf : ∀ tid assocs isFreeze isUnpin {assocTraitArgs},
    PolyTyDef.DynTrait tid assocs isFreeze isUnpin assocTraitArgs ∈ bundle.polyTypes.toList →
    prog.traits.containsKey ⟨mkName tid⟩ = true
  vtable_ptr_wf : ∀ tid, PolyTyDef.VTablePtr tid ∈ bundle.polyTypes.toList →
    prog.traits.containsKey ⟨mkName tid⟩ = true
  adt_vtable_wf : ∀ adt tid, adt ∈ bundle.adts.toList →
    adt.ptrMetadata = some (.VTable tid) → prog.traits.containsKey ⟨mkName tid⟩ = true
  pattern_wf : ∀ base pat, PolyTyDef.Pattern base (some pat) ∈ bundle.polyTypes.toList →
    ∀ env allowPo fuel needSelfTrees r, MonoEnvMetaWf T prog env →
      resolvePoly? T bundle env base allowPo fuel needSelfTrees = .ok r →
      ResolvedTyCoreWf T prog r →
      checkPatternCompat r.ty pat = .ok ()

end WfPredicates

/-! ## Helpers: `TargetBasicWf`, `IntType.align?`, `CellsBounded`, `Ty.checkWf`, `Oracle` -/

section Helpers

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem wf_isOk_unit_iff {x : Except String Unit} :
    x.isOk = true ↔ x = .ok () := by
  cases x with
  | error _ => simp [Except.isOk, Except.toBool]
  | ok u => cases u; simp [Except.isOk, Except.toBool]

private theorem ensureWfPure_of_true (msg : String) :
    MiniRust.ensureWfPure true msg = .ok () := rfl

private theorem targetBasicWf_elim {T : Type} [Target T] (h : TargetBasicWf T = true) :
    Target.validSize T Size.ZERO = true ∧
    Target.validSize T (Size.fromBytesConst 1) = true ∧
    Target.validSize T (Size.fromBytesConst 4) = true ∧
    Target.validSize T (Target.ptrSize T) = true ∧
    Target.validSize T ((Target.ptrSize T).mulNat 2) = true ∧
    (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0 := by
  unfold TargetBasicWf at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem ptrSize2_mod_ptrAlign {T : Type} [Target T]
    (hmod : (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0) :
    ((Target.ptrSize T).mulNat 2).bytes % (Target.ptrAlign T).bytes = 0 := by
  have hm : ((Target.ptrSize T).mulNat 2).bytes = (Target.ptrSize T).bytes * 2 := by
    simp [Size.mulNat, Size.bytes, Int.natCast_mul]
  rw [hm, Int.mul_emod, hmod]
  simp

private theorem pow2_of_and_sub_one (n : Nat) (hpos : 0 < n) (hand : n &&& (n - 1) = 0) :
    n = 2 ^ n.log2 := by
  rcases Nat.eq_zero_or_pos (n % 2) with heven | hodd
  · have hm2_pos : 0 < n / 2 := by omega
    have hland2 : (n / 2) &&& (n / 2 - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
      rw [show (n - 1) / 2 = n / 2 - 1 by omega] at hbit
      simpa [Nat.testBit_and, Nat.zero_testBit] using hbit
    have ih2 := pow2_of_and_sub_one (n / 2) hm2_pos hland2
    have hlog : n.log2 = (n / 2).log2 + 1 := by
      rw [Nat.log2_def]
      have hge2 : n ≥ 2 := by omega
      simp [hge2]
    rw [hlog, Nat.pow_succ, Nat.mul_comm, ← ih2]
    omega
  · have hq0 : n / 2 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
      rw [show (n - 1) / 2 = n / 2 by omega] at hbit
      simpa using hbit
    have hm1 : n = 1 := by omega
    subst hm1; simp
termination_by n

private theorem intType_align?_spec {T : Type} [Target T] {it : IntType} {al : Align}
    (hal : it.align? T = some al) :
    SpecInt.isPowerOfTwo it.size.bytes = true ∧ it.size.bytes % al.bytes = 0 := by
  unfold IntType.align? at hal
  cases hab : Align.fromBytes it.size.bytes with
  | none => simp [hab] at hal
  | some natAl =>
    simp only [hab, Option.some.injEq] at hal
    subst hal
    unfold Align.fromBytes at hab
    cases hpow : SpecInt.isPowerOfTwo it.size.bytes with
    | false => simp [hpow] at hab
    | true =>
      simp only [hpow, ↓reduceIte, Option.some.injEq] at hab
      refine ⟨rfl, ?_⟩
      have hpow' := hpow
      unfold SpecInt.isPowerOfTwo at hpow'
      have hnotle : ¬ it.size.bytes ≤ 0 := by
        intro hle
        simp [hle] at hpow'
      simp only [hnotle, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpow'
      have h2 := pow2_of_and_sub_one it.size.bytes.toNat hpow'.1 hpow'.2
      have hlog : natAl.log2 = it.size.bytes.toNat.log2 := by
        have := congrArg Align.log2 hab; exact this.symm
      have hle_log : (min natAl (Target.intMaxAlign T)).log2 ≤ it.size.bytes.toNat.log2 := by
        rw [← hlog]
        change (if natAl ≤ Target.intMaxAlign T then natAl else Target.intMaxAlign T).log2 ≤ natAl.log2
        split
        · exact Nat.le_refl _
        · rename_i hnot
          have hlt : Target.intMaxAlign T < natAl := by
            cases Nat.lt_or_ge (Target.intMaxAlign T).log2 natAl.log2 with
            | inl hlt => exact hlt
            | inr hge => exact absurd hge hnot
          exact Nat.le_of_lt hlt
      have hdvd : 2 ^ (min natAl (Target.intMaxAlign T)).log2 ∣ it.size.bytes.toNat := by
        rw [h2]
        exact Nat.pow_dvd_pow 2 hle_log
      have hbytes : it.size.bytes = Int.ofNat it.size.bytes.toNat := by
        cases it.size with | mk r => rfl
      have halbytes : (min natAl (Target.intMaxAlign T)).bytes =
          Int.ofNat (2 ^ (min natAl (Target.intMaxAlign T)).log2) := rfl
      rw [hbytes, halbytes]
      exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hdvd)

private def CellsBounded (init bound : Size) : List (Offset × Size) → Prop
  | [] => init ≤ bound
  | (start, csz) :: rest => init ≤ start ∧ CellsBounded (start + csz) bound rest

private theorem forIn_checkCells_iff (cells : List (Offset × Size)) (init bound : Size) :
    ((do
      let mut last_end := init
      for (start, cell_size) in cells do
        ensureWfPure (start ≥ last_end) "LayoutStrategy: invalid cells"
        last_end := start + cell_size
      ensureWfPure (last_end ≤ bound) "LayoutStrategy: invalid cells") : WfM Unit) = .ok () ↔
    CellsBounded init bound cells := by
  induction cells generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, bind, Except.bind,
      ensureWfPure, ge_iff_le]
    cases h : decide (init ≤ bound) with
    | true => simp [of_decide_eq_true h, CellsBounded]
    | false => simp [of_decide_eq_false h, CellsBounded]
  | cons hd tl ih =>
    rcases hd with ⟨start, csz⟩
    simp only [List.forIn_cons, bind, Except.bind, ensureWfPure, ge_iff_le]
    cases h : decide (init ≤ start) with
    | false =>
      have hlt : ¬ init ≤ start := of_decide_eq_false h
      simp [hlt, CellsBounded]
    | true =>
      have hle : init ≤ start := of_decide_eq_true h
      simp only [hle, pure, Except.pure, CellsBounded, true_and]
      exact ih (start + csz)

private theorem checkCells_iff_cellsBounded {cells : List (Offset × Size)} {bound : Size} :
    UnsafeCellStrategy.checkCells cells bound = .ok () ↔ CellsBounded Size.ZERO bound cells :=
  forIn_checkCells_iff cells Size.ZERO bound

private def SortedCellStarts (lo : Nat) : List (Offset × Size) → Prop
  | [] => True
  | x :: xs => lo ≤ x.1.raw ∧ SortedCellStarts x.1.raw xs

private theorem cellsBounded_lo_le :
    ∀ {lo hi : Size} {xs : List (Offset × Size)}, CellsBounded lo hi xs → lo.raw ≤ hi.raw
  | _, _, [], h => h
  | _, _, _ :: _, h =>
    Nat.le_trans h.1 (Nat.le_trans (Nat.le_add_right _ _) (cellsBounded_lo_le h.2))

private theorem cellsBounded_all_le :
    ∀ {lo hi : Size} {xs : List (Offset × Size)},
      CellsBounded lo hi xs → ∀ p ∈ xs, p.1.raw + p.2.raw ≤ hi.raw
  | _, _, [], _, _, hp => by cases hp
  | _, _, hd :: tl, h, p, hp => by
    cases hp with
    | head => exact cellsBounded_lo_le h.2
    | tail _ hp => exact cellsBounded_all_le h.2 p hp

private theorem insertMonoCellInterval_mem (c : Offset × Size) (xs : List (Offset × Size))
    (p : Offset × Size) (hp : p ∈ insertMonoCellInterval c xs) :
    p = c ∨ p ∈ xs := by
  induction xs with
  | nil =>
    simp only [insertMonoCellInterval, List.mem_singleton] at hp
    exact Or.inl hp
  | cons x xs ih =>
    simp only [insertMonoCellInterval] at hp
    split at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact Or.inl rfl
      · exact Or.inr (List.Mem.head _)
      · exact Or.inr (List.Mem.tail _ hp)
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr (List.Mem.head _)
      · rcases ih hp with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.Mem.tail _ hmem)

private theorem insertMonoCellInterval_sorted (c : Offset × Size) (xs : List (Offset × Size)) :
    ∀ lo, lo ≤ c.1.raw → SortedCellStarts lo xs → SortedCellStarts lo (insertMonoCellInterval c xs) := by
  induction xs with
  | nil =>
    intro lo hle _
    exact ⟨hle, trivial⟩
  | cons x xs ih =>
    intro lo hle hs
    simp only [insertMonoCellInterval]
    split
    · rename_i hlt
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlt
      have hcx : c.1.raw ≤ x.1.raw := by omega
      exact ⟨hle, hcx, hs.2⟩
    · rename_i hge
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hge
      have hxc : x.1.raw ≤ c.1.raw := by omega
      exact ⟨hs.1, ih x.1.raw hxc hs.2⟩

private theorem foldr_insertMonoCellInterval_prop (xs : List (Offset × Size)) :
    SortedCellStarts 0 (xs.foldr insertMonoCellInterval []) ∧
    ∀ p ∈ xs.foldr insertMonoCellInterval [], p ∈ xs := by
  induction xs with
  | nil => exact ⟨trivial, fun _ hp => hp⟩
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    refine ⟨insertMonoCellInterval_sorted hd _ 0 (Nat.zero_le _) ih.1, ?_⟩
    intro p hp
    rcases insertMonoCellInterval_mem hd _ p hp with rfl | hmem
    · exact List.Mem.head _
    · exact List.Mem.tail _ (ih.2 p hmem)

private theorem coalesceMonoCellIntervals_cellsBounded :
    ∀ (n : Nat) (l : List (Offset × Size)) (lo : Nat) (bound : Size),
      l.length ≤ n →
      lo ≤ bound.raw →
      SortedCellStarts lo l →
      (∀ p ∈ l, p.1.raw + p.2.raw ≤ bound.raw) →
      CellsBounded ⟨lo⟩ bound (coalesceMonoCellIntervals l)
  | 0, l, lo, bound, hlen, hlo, _, _ => by
    cases l with
    | nil => simp only [coalesceMonoCellIntervals, CellsBounded, LE.le]; exact hlo
    | cons _ _ => simp at hlen
  | n + 1, l, lo, bound, hlen, hlo, hs, hbdd => by
    cases l with
    | nil => simp only [coalesceMonoCellIntervals, CellsBounded, LE.le]; exact hlo
    | cons c1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [coalesceMonoCellIntervals, CellsBounded, LE.le]
        exact ⟨hs.1, hbdd c1 (List.Mem.head _)⟩
      | cons c2 rest =>
        rw [coalesceMonoCellIntervals]
        dsimp only
        split
        · rename_i hmerge
          let merged : Offset × Size :=
            (⟨c1.1.raw⟩, ⟨max (c1.1.raw + c1.2.raw) (c2.1.raw + c2.2.raw) - c1.1.raw⟩)
          have hlen' : (merged :: rest).length ≤ n := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hs' : SortedCellStarts lo (merged :: rest) := by
            cases rest with
            | nil => exact ⟨hs.1, trivial⟩
            | cons c3 rest' =>
              exact ⟨hs.1, Nat.le_trans hs.2.1 hs.2.2.1, hs.2.2.2⟩
          have hbdd' : ∀ p ∈ merged :: rest, p.1.raw + p.2.raw ≤ bound.raw := by
            intro p hp
            cases hp with
            | head =>
              have hc1 := hbdd c1 (List.Mem.head _)
              have hc2 := hbdd c2 (List.Mem.tail _ (List.Mem.head _))
              change c1.1.raw + (max (c1.1.raw + c1.2.raw) (c2.1.raw + c2.2.raw) - c1.1.raw) ≤ bound.raw
              omega
            | tail _ hp => exact hbdd p (List.Mem.tail _ (List.Mem.tail _ hp))
          exact coalesceMonoCellIntervals_cellsBounded n (merged :: rest) lo bound hlen' hlo hs' hbdd'
        · rename_i hnomerge
          have hle_next : c1.1.raw + c1.2.raw ≤ c2.1.raw := by omega
          have hc1 : c1.1.raw + c1.2.raw ≤ bound.raw := hbdd c1 (List.Mem.head _)
          have hlen' : (c2 :: rest).length ≤ n := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hrest := coalesceMonoCellIntervals_cellsBounded n (c2 :: rest)
            (c1.1.raw + c1.2.raw) bound hlen' hc1 ⟨hle_next, hs.2.2⟩
            (fun p hp => hbdd p (List.Mem.tail _ hp))
          exact ⟨hs.1, hrest⟩

private theorem arrayUnsafeCells_forIn_ecells_bounded (base : Size) (bound : Nat)
    (ecells : List (Offset × Size)) (he_bdd : ∀ q ∈ ecells, base.raw + q.1.raw + q.2.raw ≤ bound) :
    ∀ out : List (Offset × Size),
      (∀ p ∈ out, p.1.raw + p.2.raw ≤ bound) →
      ∀ p ∈ (forIn ecells out (fun (co, cs) acc =>
        if cs.raw != 0 then pure (ForInStep.yield (acc ++ [(base + co, cs)]))
        else pure (ForInStep.yield acc)) : Id (List (Offset × Size))).run,
        p.1.raw + p.2.raw ≤ bound := by
  induction ecells with
  | nil =>
    intro out hout p hp
    simp only [List.forIn_nil, Id.run, pure] at hp
    exact hout p hp
  | cons hd tl ih =>
    intro out hout p hp
    rcases hd with ⟨co, cs⟩
    simp only [List.forIn_cons] at hp
    have htl := ih (fun q hq => he_bdd q (List.Mem.tail _ hq))
    cases hnz : (cs.raw != 0)
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte, bind, pure, Id.run] at hp
      exact htl out hout p hp
    · simp only [hnz, ↓reduceIte, bind, pure, Id.run] at hp
      refine htl (out ++ [(base + co, cs)]) ?_ p hp
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hout q hq
      · change base.raw + co.raw + cs.raw ≤ bound
        exact he_bdd (co, cs) (List.Mem.head _)

private theorem arrayUnsafeCells_range'_bounded (esz : Size) (ecells : List (Offset × Size))
    (hec : ∀ q ∈ ecells, q.1.raw + q.2.raw ≤ esz.raw) :
    ∀ (k baseIdx : Nat) (acc : List (Offset × Size)),
      (∀ p ∈ acc, p.1.raw + p.2.raw ≤ (baseIdx + k) * esz.raw) →
      ∀ p ∈ (forIn (List.range' baseIdx k) acc (fun i out => do
        let base : Size := ⟨i * esz.raw⟩
        let out' ← forIn ecells out (fun (co, cs) acc' =>
          if cs.raw != 0 then pure (ForInStep.yield (acc' ++ [(base + co, cs)]))
          else pure (ForInStep.yield acc'))
        pure (ForInStep.yield out')) : Id (List (Offset × Size))).run,
        p.1.raw + p.2.raw ≤ (baseIdx + k) * esz.raw := by
  intro k
  induction k with
  | zero =>
    intro baseIdx acc hacc p hp
    simp only [List.range', List.forIn_nil, pure, Id.run] at hp
    exact hacc p hp
  | succ k ih =>
    intro baseIdx acc hacc p hp
    rw [List.range'_succ] at hp
    simp only [List.forIn_cons, bind, pure, Id.run] at hp
    have hmul : baseIdx * esz.raw + esz.raw ≤ (baseIdx + (k + 1)) * esz.raw := by
      have h1 : (baseIdx + 1) * esz.raw ≤ (baseIdx + (k + 1)) * esz.raw :=
        Nat.mul_le_mul_right esz.raw (by omega)
      have h2 : baseIdx * esz.raw + esz.raw = (baseIdx + 1) * esz.raw := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hstep_bdd : ∀ q ∈ ecells, baseIdx * esz.raw + q.1.raw + q.2.raw ≤ (baseIdx + (k + 1)) * esz.raw := by
      intro q hq
      have hq' := hec q hq
      omega
    have hinner := arrayUnsafeCells_forIn_ecells_bounded ⟨baseIdx * esz.raw⟩
      ((baseIdx + (k + 1)) * esz.raw) ecells hstep_bdd acc hacc
    have heq_mul : (baseIdx + 1 + k) * esz.raw = (baseIdx + (k + 1)) * esz.raw := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    have hacc' : ∀ p ∈ (forIn ecells acc (fun (co, cs) acc' =>
        if cs.raw != 0 then pure (ForInStep.yield (acc' ++ [((⟨baseIdx * esz.raw⟩ : Size) + co, cs)]))
        else pure (ForInStep.yield acc')) : Id (List (Offset × Size))).run,
        p.1.raw + p.2.raw ≤ (baseIdx + 1 + k) * esz.raw := by
      rw [heq_mul]
      exact hinner
    have hih := ih (baseIdx + 1) _ hacc' p hp
    rw [heq_mul] at hih
    exact hih

private theorem arrayUnsafeCells_checkCells (esz : Size) (count : Nat) (ecells : List (Offset × Size))
    (hec : UnsafeCellStrategy.checkCells ecells esz = .ok ()) :
    UnsafeCellStrategy.checkCells (arrayUnsafeCells esz count ecells) ⟨count * esz.raw⟩ = .ok () := by
  rw [checkCells_iff_cellsBounded] at hec ⊢
  have hec_bdd : ∀ q ∈ ecells, q.1.raw + q.2.raw ≤ esz.raw := cellsBounded_all_le hec
  have hloop_bdd := arrayUnsafeCells_range'_bounded esz ecells hec_bdd count 0 [] (fun _ h0 => by cases h0)
  simp only [Nat.zero_add] at hloop_bdd
  have hraw_eq : (Id.run do
      let mut out : List (Offset × Size) := []
      for i in [0:count] do
        let base : Size := ⟨i * esz.raw⟩
        for (co, cs) in ecells do
          if cs.raw != 0 then
            out := out ++ [(base + co, cs)]
      return out) =
      (forIn (List.range' 0 count) ([] : List (Offset × Size)) (fun i out => do
        let base : Size := ⟨i * esz.raw⟩
        let out' ← forIn ecells out (fun (co, cs) acc' =>
          if cs.raw != 0 then pure (ForInStep.yield (acc' ++ [(base + co, cs)]))
          else pure (ForInStep.yield acc'))
        pure (ForInStep.yield out')) : Id (List (Offset × Size))).run := by
    simp only [Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [Std.Legacy.Range.size, bind, pure]
  unfold arrayUnsafeCells
  have hsorted := foldr_insertMonoCellInterval_prop
    (Id.run do
      let mut out : List (Offset × Size) := []
      for i in [0:count] do
        let base : Size := ⟨i * esz.raw⟩
        for (co, cs) in ecells do
          if cs.raw != 0 then
            out := out ++ [(base + co, cs)]
      return out)
  have hfold_bdd : ∀ p ∈ (Id.run do
      let mut out : List (Offset × Size) := []
      for i in [0:count] do
        let base : Size := ⟨i * esz.raw⟩
        for (co, cs) in ecells do
          if cs.raw != 0 then
            out := out ++ [(base + co, cs)]
      return out).foldr insertMonoCellInterval [],
      p.1.raw + p.2.raw ≤ count * esz.raw := by
    intro p hp
    exact hloop_bdd p (hraw_eq ▸ hsorted.2 p hp)
  exact coalesceMonoCellIntervals_cellsBounded _ _ 0 ⟨count * esz.raw⟩ (Nat.le_refl _) (Nat.zero_le _)
    hsorted.1 hfold_bdd

private theorem ensureWfPure_eq_ok_true {b : Bool} {msg : String}
    (h : MiniRust.ensureWfPure b msg = .ok ()) : b = true := by
  unfold MiniRust.ensureWfPure at h
  cases b <;> simp_all

private theorem ensureWfPure_true_eq (msg : String) :
    MiniRust.ensureWfPure true msg = .ok () := rfl

private theorem layout_checkWf_vtable {T : Type} [Target T] {prog : Program} {lay : LayoutStrategy}
    {tn : TraitName} (hwf : lay.checkWf T prog = .ok ()) (hmk : lay.metaKind = .VTablePointer tn) :
    prog.traits.containsKey tn = true := by
  induction lay with
  | Sized _ _ => cases hmk
  | Slice _ _ => cases hmk
  | TraitObject tn' =>
    simp only [LayoutStrategy.metaKind, PointerMetaKind.VTablePointer.injEq] at hmk
    subst hmk
    unfold LayoutStrategy.checkWf at hwf
    exact ensureWfPure_eq_ok_true hwf
  | Tuple _ tail ih =>
    unfold LayoutStrategy.checkWf at hwf
    obtain ⟨_, _, hrest⟩ := except_bind_ok hwf
    obtain ⟨_, htail, _⟩ := except_bind_ok hrest
    exact ih htail hmk

private theorem ty_metaKind_none_of_int {it : IntType} :
    (Ty.Int it).metaKind = .None := rfl

private theorem ty_metaKind_none_of_ptr {pt : PtrType} :
    (Ty.Ptr pt).metaKind = .None := rfl

private theorem except_bind_unit_ok {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : x = .ok () ∧ f () = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => cases a; simp [hx, bind, Except.bind] at h; exact ⟨rfl, h⟩

private theorem ty_wf_layout_spec {T : Type} [Target T] {prog : Program} (ty : Ty)
    (hwf : ty.Wf T prog) {lay : LayoutStrategy} (hlay : ty.layout? T = some lay) :
    lay.checkWf T prog = .ok () ∧ lay.checkAligned = .ok () ∧ lay.metaKind = ty.metaKind := by
  have heq : ty.checkWf T prog = .ok () := wf_isOk_unit_iff.mp hwf
  have hcl : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit) = .ok () := by
    cases hty : ty <;> rw [hty] at heq <;> unfold Ty.checkWf at heq
    · exact (except_bind_unit_ok heq).2
    · exact heq
    · exact (except_bind_unit_ok heq).2
    · have h2 := (except_bind_unit_ok heq).2
      dsimp only at h2
      split at h2
      · exact (except_bind_unit_ok h2).2
      · exact h2
      · simp [throwWf, bind, Except.bind] at h2
    · obtain ⟨_, _, h2⟩ := except_bind_ok heq
      have h3 := (except_bind_unit_ok h2).2
      have h4 := (except_bind_unit_ok h3).2
      have h5 := (except_bind_unit_ok h4).2
      dsimp only at h5
      split at h5
      · exact (except_bind_unit_ok h5).2
      · exact h5
    · have h2 := (except_bind_unit_ok heq).2
      have h3 := (except_bind_unit_ok h2).2
      dsimp only at h3
      split at h3
      · exact h3
      · simp [throwWf, bind, Except.bind] at h3
    · have h2 := (except_bind_unit_ok heq).2
      dsimp only at h2
      split at h2
      · exact h2
      · simp [throwWf, bind, Except.bind] at h2
    · have h2 := (except_bind_unit_ok heq).2
      obtain ⟨_, _, h3⟩ := except_bind_ok h2
      exact (except_bind_unit_ok h3).2
    · have h2 := (except_bind_unit_ok heq).2
      have h3 := (except_bind_unit_ok h2).2
      have h4 := (except_bind_unit_ok h3).2
      have h5 := (except_bind_unit_ok h4).2
      have h6 := (except_bind_unit_ok h5).2
      exact h6
    · exact (except_bind_unit_ok heq).2
  simp only [hlay, bind, Except.bind] at hcl
  obtain ⟨h1, hrest⟩ := except_bind_unit_ok hcl
  obtain ⟨h2, h3⟩ := except_bind_unit_ok hrest
  exact ⟨h1, h2, beq_iff_eq.mp (ensureWfPure_eq_ok_true h3)⟩

private theorem checkTyLayoutWf_sized_wf {T : Type} [Target T] {prog : Program} {ty : Ty}
    {sz : Size} {al : Align}
    (hlay : ty.layout? T = some (.Sized sz al))
    (hmk : ty.metaKind = .None)
    (hvsz : Target.validSize T sz = true)
    (hmod : sz.bytes % al.bytes = 0) :
    (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit) = .ok () := by
  have h1 : LayoutStrategy.checkWf T prog (.Sized sz al) = .ok () := by
    unfold LayoutStrategy.checkWf; rw [hvsz]; rfl
  have h2 : LayoutStrategy.checkAligned (.Sized sz al) = .ok () := by
    unfold LayoutStrategy.checkAligned
    simp only [hmod, beq_self_eq_true]; rfl
  have h3 : ensureWfPure ((LayoutStrategy.Sized sz al).metaKind == ty.metaKind)
      "Type::meta_kind() must match the Type::layout()'s kind" = .ok () := by
    simp [LayoutStrategy.metaKind, hmk, ensureWfPure]
  simp only [hlay, h1, h2, h3, bind, Except.bind]

private theorem scalarPointee_checkWf_sized {T : Type} [Target T] {prog : Program}
    {sz : Size} {al : Align} {inh : Bool}
    (hvsz : Target.validSize T sz = true) :
    PointeeInfo.checkWf T prog
      { layout := .Sized sz al, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } = .ok () := by
  unfold PointeeInfo.checkWf
  have h1 : LayoutStrategy.checkWf T prog (.Sized sz al) = .ok () := by
    unfold LayoutStrategy.checkWf; rw [hvsz]; rfl
  have h2 : UnsafeCellStrategy.checkWf (.Sized []) (.Sized sz al) = .ok () := by
    unfold UnsafeCellStrategy.checkWf
    rw [checkCells_iff_cellsBounded]
    simp only [CellsBounded, Size.ZERO, LE.le]
    exact Nat.zero_le _
  simp only [h1, h2, bind, Except.bind]

private theorem resolvedTyWf_int {T : Type} [Target T] {prog : Program} {it : IntType}
    {r : ResolvedTy} (hvsz : Target.validSize T it.size = true)
    (hr : (do
      let some layout := Ty.layout? T (.Int it) | throw s!"cannot compute layout for {repr (Ty.Int it)}"
      return { ty := Ty.Int it, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  cases hl : Ty.layout? T (.Int it) with
  | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay =>
    simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    have hl' := hl
    unfold Ty.layout? at hl'
    cases hal : it.align? T with
    | none => simp [hal] at hl'
    | some al =>
      simp only [hal, Option.some.injEq] at hl'
      subst hl'
      obtain ⟨hpow, hmod⟩ := intType_align?_spec hal
      refine ⟨?_, hl, scalarPointee_checkWf_sized hvsz, trivial⟩
      rw [Ty.Wf, wf_isOk_unit_iff]
      unfold Ty.checkWf
      have hiw : it.checkWf = .ok () := by
        unfold IntType.checkWf; rw [hpow]; rfl
      simp only [hiw, bind, Except.bind]
      exact checkTyLayoutWf_sized_wf hl ty_metaKind_none_of_int hvsz hmod

private theorem resolvedTyWf_bool {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) {r : ResolvedTy}
    (hr : (do
      let some layout := Ty.layout? T .Bool | throw s!"cannot compute layout for {repr Ty.Bool}"
      return { ty := Ty.Bool, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  have hv1 := (targetBasicWf_elim ht).2.1
  have hl : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  refine ⟨?_, hl, scalarPointee_checkWf_sized hv1, trivial⟩
  rw [Ty.Wf, wf_isOk_unit_iff]
  unfold Ty.checkWf
  exact checkTyLayoutWf_sized_wf hl rfl hv1 rfl

private theorem resolvedTyWf_char {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) {r : ResolvedTy}
    (hr : (do
      let some layout := Ty.layout? T IntType.charType | throw s!"cannot compute layout for {repr IntType.charType}"
      return { ty := IntType.charType, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  have hv4 := (targetBasicWf_elim ht).2.2.1
  cases hl : Ty.layout? T IntType.charType with
  | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay =>
    simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    have hl' : Ty.layout? T (.Int IntType.U32) = some lay := hl
    unfold Ty.layout? at hl'
    cases hal : IntType.U32.align? T with
    | none => simp [hal] at hl'
    | some al =>
      simp only [hal, Option.some.injEq] at hl'
      subst hl'
      obtain ⟨hpow, hmod⟩ := intType_align?_spec hal
      refine ⟨?_, hl, scalarPointee_checkWf_sized hv4, trivial⟩
      rw [Ty.Wf, wf_isOk_unit_iff]
      unfold Ty.checkWf
      have hinner : Ty.checkWf T prog (.Int IntType.U32) = .ok () := by
        unfold Ty.checkWf
        have hiw : IntType.U32.checkWf = .ok () := by
          unfold IntType.checkWf; rw [hpow]; rfl
        have hl_u32 : Ty.layout? T (.Int IntType.U32) = some (.Sized (Size.fromBytesConst 4) al) := by
          simp [Ty.layout?, hal]; rfl
        simp only [hiw, bind, Except.bind]
        exact checkTyLayoutWf_sized_wf hl_u32 ty_metaKind_none_of_int hv4 hmod
      have hpat : (for x in [(0xD800, 0xE000), (0x110000, 0x100000000)] do
          ensureWfPure (x.1 < x.2) "Type::PatternedPrim: Niches must be non-empty intervals!"
          ensureWfPure (IntType.U32.canRepresent x.1) "Type::PatternedPrim: Niches must be contained in possible values of type!"
          ensureWfPure (IntType.U32.canRepresent (x.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!" : WfM Unit) = .ok () := rfl
      change (do
        Ty.checkWf T prog (.Int IntType.U32)
        for x in [(0xD800, 0xE000), (0x110000, 0x100000000)] do
          ensureWfPure (x.1 < x.2) "Type::PatternedPrim: Niches must be non-empty intervals!"
          ensureWfPure (IntType.U32.canRepresent x.1) "Type::PatternedPrim: Niches must be contained in possible values of type!"
          ensureWfPure (IntType.U32.canRepresent (x.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!"
        let some layout := IntType.charType.layout? T | throwWf "Type: invalid layout"
        layout.checkWf T prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == IntType.charType.metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
      simp only [hinner, bind, Except.bind]
      exact checkTyLayoutWf_sized_wf hl rfl hv4 hmod

private theorem resolvedTyWf_rawByte {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) {r : ResolvedTy}
    (hr : (do
      let some layout := Ty.layout? T rawByteTy | throw s!"cannot compute layout for {repr rawByteTy}"
      return { ty := rawByteTy, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  have hv1 := (targetBasicWf_elim ht).2.1
  have hl : Ty.layout? T rawByteTy = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  refine ⟨?_, hl, scalarPointee_checkWf_sized hv1, trivial⟩
  rw [Ty.Wf, wf_isOk_unit_iff]
  unfold Ty.checkWf
  have huf : Ty.checkUnionFieldsWf T prog [] (Size.fromBytesConst 1) = .ok () := rfl
  have hchunks : (do
      let mut last_end := Size.ZERO
      for (offset, csize) in [(Size.ZERO, Size.fromBytesConst 1)] do
        ensureWfPure (offset ≥ last_end) "Type::Union: chunks are not stored in ascending order"
        last_end := offset + csize
      ensureWfPure (Size.fromBytesConst 1 ≥ last_end) "Type::Union: chunks do not fit union" : WfM Unit) = .ok () := rfl
  change (do
    Ty.checkUnionFieldsWf T prog [] (Size.fromBytesConst 1)
    let mut last_end := Size.ZERO
    for (offset, csize) in [(Size.ZERO, Size.fromBytesConst 1)] do
      ensureWfPure (offset ≥ last_end) "Type::Union: chunks are not stored in ascending order"
      last_end := offset + csize
    ensureWfPure (Size.fromBytesConst 1 ≥ last_end) "Type::Union: chunks do not fit union"
    let some layout := rawByteTy.layout? T | throwWf "Type: invalid layout"
    layout.checkWf T prog
    layout.checkAligned
    ensureWfPure (layout.metaKind == rawByteTy.metaKind)
      "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
  simp only [huf, bind, Except.bind]
  exact checkTyLayoutWf_sized_wf hl rfl hv1 rfl

private theorem resolvedTyWf_unit {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) {inh : Bool} {r : ResolvedTy}
    (hr : (do
      let some layout := Ty.layout? T Poly.unitTy | throw s!"cannot compute layout for {repr Poly.unitTy}"
      return { ty := Poly.unitTy, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  have hv0 := (targetBasicWf_elim ht).1
  have hl : Ty.layout? T Poly.unitTy = some (.Sized Size.ZERO Align.ONE) := rfl
  simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  refine ⟨?_, hl, scalarPointee_checkWf_sized hv0, trivial⟩
  rw [Ty.Wf, wf_isOk_unit_iff]
  unfold Ty.checkWf
  have hhead : TupleHeadLayout.checkWf T { «end» := Size.ZERO, align := Align.ONE, packed_align := none } = .ok () := by
    unfold TupleHeadLayout.checkWf
    simp only [ensureWfPure, hv0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rfl
  have hlay : (do
      let some layout := Poly.unitTy.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == Poly.unitTy.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit) = .ok () :=
    checkTyLayoutWf_sized_wf hl rfl hv0 rfl
  change (do
    let attached := Ty.attachTupleFieldsWf T prog []
    let sorted := SpecList.sortByKey attached (fun (offset, ty, _) =>
      let sz := match ty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO
      (offset, sz))
    let mut last_end := Size.ZERO
    for (offset, ty, wfAction) in sorted do
      wfAction
      ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
      let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
      let .Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
      last_end := offset + sz
    Ty.checkUnsizedFieldWf T prog none
    TupleHeadLayout.checkWf T { «end» := Size.ZERO, align := Align.ONE, packed_align := none }
    ensureWfPure (Size.ZERO ≥ last_end) "Type::Tuple: size of fields is bigger than the end of the sized head"
    if (Option.none : Option Align).isSome then
      ensureWfPure (Option.none : Option Ty).isSome "Type::Tuple: meaningless packed align for sized tuple"
    else pure ()
    let some layout := Poly.unitTy.layout? T | throwWf "Type: invalid layout"
    layout.checkWf T prog
    layout.checkAligned
    ensureWfPure (layout.metaKind == Poly.unitTy.metaKind)
      "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
  simp only [Ty.attachTupleFieldsWf, SpecList.sortByKey, List.foldr_nil, List.forIn_nil,
    Ty.checkUnsizedFieldWf, hhead, bind, Except.bind, pure, Except.pure,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have h00 : ensureWfPure (decide (Size.ZERO ≥ Size.ZERO))
      "Type::Tuple: size of fields is bigger than the end of the sized head" = .ok () := rfl
  rw [h00]
  exact hlay

private theorem resolvedTyWf_never {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) {r : ResolvedTy}
    (hr : (do
      let some layout := Ty.layout? T neverTy | throw s!"cannot compute layout for {repr neverTy}"
      return { ty := neverTy, pointee := { layout := layout, inhabited := false, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  have hv0 := (targetBasicWf_elim ht).1
  have hl : Ty.layout? T neverTy = some (.Sized Size.ZERO Align.ONE) := rfl
  simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  refine ⟨?_, hl, scalarPointee_checkWf_sized hv0, trivial⟩
  rw [Ty.Wf, wf_isOk_unit_iff]
  unfold Ty.checkWf
  have hdisc : IntType.checkWf { signed := .Unsigned, size := Size.fromBytesConst 1 } = .ok () := rfl
  have hev : Ty.checkEnumVariantsWf T prog [] { signed := .Unsigned, size := Size.fromBytesConst 1 } Size.ZERO Align.ONE = .ok () := rfl
  have hd : Discriminator.checkWf Size.ZERO SpecMap.empty .Invalid = .ok () := rfl
  have hgal : checkEnumVariantsLocalGaloisWf T .Invalid [] = .ok () := rfl
  have htags : checkDiscrTagsLeDefined SpecMap.empty [] .Invalid = .ok () := by
    simp [checkDiscrTagsLeDefined]
  simp only [neverTy, hdisc, hd, htags, bind, Except.bind]
  exact checkTyLayoutWf_sized_wf hl rfl hv0 rfl

private theorem resolvedTyWf_ptr {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) {pt : PtrType} {inh : Bool}
    (hpt : pt.checkWf T prog = .ok ()) {r : ResolvedTy}
    (hr : (do
      let some layout := Ty.layout? T (.Ptr pt) | throw s!"cannot compute layout for {repr (Ty.Ptr pt)}"
      return { ty := .Ptr pt, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    ResolvedTyWf T prog r := by
  obtain ⟨_, _, _, hvptr, hvptr2, hmod⟩ := targetBasicWf_elim ht
  have hmod2 := ptrSize2_mod_ptrAlign hmod
  cases hl : Ty.layout? T (.Ptr pt) with
  | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay =>
    simp only [hl, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    have hl' := hl
    unfold Ty.layout? at hl'
    cases hmk : (pt.metaKind == .None) with
    | true =>
      simp only [hmk, ↓reduceIte, Option.some.injEq] at hl'
      subst hl'
      refine ⟨?_, hl, scalarPointee_checkWf_sized hvptr, trivial⟩
      rw [Ty.Wf, wf_isOk_unit_iff]
      unfold Ty.checkWf
      simp only [hpt, bind, Except.bind]
      exact checkTyLayoutWf_sized_wf hl ty_metaKind_none_of_ptr hvptr hmod
    | false =>
      simp only [hmk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hl'
      subst hl'
      refine ⟨?_, hl, scalarPointee_checkWf_sized hvptr2, trivial⟩
      rw [Ty.Wf, wf_isOk_unit_iff]
      unfold Ty.checkWf
      simp only [hpt, bind, Except.bind]
      exact checkTyLayoutWf_sized_wf hl ty_metaKind_none_of_ptr hvptr2 hmod2

private theorem resolvedTyCoreWf_dynTrait {T : Type} [Target T] {prog : Program} {tid : Nat}
    {isFreeze isUnpin : Bool}
    {dynAssocs : List (Nat × Nat × List Nat × Option DynAssocVal)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    (htr : prog.traits.containsKey ⟨mkName tid⟩ = true) :
    let tn : TraitName := ⟨mkName tid⟩
    ResolvedTyCoreWf T prog {
      ty := .TraitObject tn
      pointee := {
        layout := .TraitObject tn
        inhabited := true
        unsafe_cells := .TraitObject
        freeze := isFreeze
        unpin := isUnpin
      }
      dynAssocs := dynAssocs
      dynAssocDestructs := dynAssocDestructs
    } := by
  intro tn
  have ht1 : ensureWfPure (prog.traits.containsKey tn) "Type::TraitObject: trait name doesn't exist" = .ok () := by
    unfold ensureWfPure; rw [htr]; rfl
  have ht2 : ensureWfPure (prog.traits.containsKey tn) "LayoutStrategy: trait name doesn't exist" = .ok () := by
    unfold ensureWfPure; rw [htr]; rfl
  refine ⟨?_, rfl, ?_⟩
  · rw [Ty.Wf, wf_isOk_unit_iff]
    unfold Ty.checkWf
    simp only [ht1, bind, Except.bind]
    change (do
      let some layout := (Ty.TraitObject tn).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.TraitObject tn).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    have hlwf : LayoutStrategy.checkWf T prog (.TraitObject tn) = .ok () := ht2
    simp only [Ty.layout?, hlwf, LayoutStrategy.checkAligned, LayoutStrategy.metaKind,
      Ty.metaKind, beq_self_eq_true, ensureWfPure_true_eq, bind, Except.bind]
  · unfold PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf
    simp only [ht2, bind, Except.bind]

private theorem forIn_niches_ok_all (int_ty : IntType) (niches : List (Int × Int))
    (h : (forIn niches PUnit.unit (fun x _ => do
        ensureWfPure (decide (x.1 < x.2)) "Type::PatternedPrim: Niches must be non-empty intervals!"
        ensureWfPure (int_ty.canRepresent x.1) "Type::PatternedPrim: Niches must be contained in possible values of type!"
        ensureWfPure (int_ty.canRepresent (x.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!"
        pure (ForInStep.yield PUnit.unit)) : WfM PUnit) = .ok PUnit.unit) :
    ∀ p ∈ niches, p.1 < p.2 ∧ int_ty.canRepresent p.1 = true ∧ int_ty.canRepresent (p.2 - 1) = true := by
  induction niches with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    intro p hp
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases h1 : decide (hd.1 < hd.2) with
    | false => simp [ensureWfPure, h1] at h
    | true =>
      cases h2 : int_ty.canRepresent hd.1 with
      | false => simp [ensureWfPure, h1, h2] at h
      | true =>
        cases h3 : int_ty.canRepresent (hd.2 - 1) with
        | false => simp [ensureWfPure, h1, h2, h3] at h
        | true =>
          simp only [ensureWfPure, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            pure, Except.pure] at h
          cases hp with
          | head => exact ⟨of_decide_eq_true h1, h2, h3⟩
          | tail _ htl => exact ih h p htl

private theorem forIn_niches_of_all_gen (int_ty : IntType) (niches : List (Int × Int))
    (f : (Int × Int) → PUnit → WfM (ForInStep PUnit))
    (hf : ∀ hd : Int × Int, hd.1 < hd.2 → int_ty.canRepresent hd.1 = true →
      int_ty.canRepresent (hd.2 - 1) = true → f hd PUnit.unit = .ok (ForInStep.yield PUnit.unit))
    (hall : ∀ p ∈ niches, p.1 < p.2 ∧ int_ty.canRepresent p.1 = true ∧ int_ty.canRepresent (p.2 - 1) = true) :
    forIn niches PUnit.unit f = .ok PUnit.unit := by
  induction niches with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hall hd (List.Mem.head _)
    simp only [List.forIn_cons]
    rw [hf hd hhd.1 hhd.2.1 hhd.2.2]
    exact ih (fun p hp => hall p (List.Mem.tail _ hp))

private theorem resolvedTyCoreWf_pattern {T : Type} [Target T] {prog : Program}
    {rBase : ResolvedTy} {pat : PrimPattern} {inh : Bool}
    (hbase : ResolvedTyCoreWf T prog rBase) (hcompat : checkPatternCompat rBase.ty pat = .ok ()) :
    ResolvedTyCoreWf T prog { rBase with
      ty := .PatternedPrim rBase.ty pat
      pointee := { rBase.pointee with inhabited := inh } } := by
  have hmk_eq : (Ty.PatternedPrim rBase.ty pat).metaKind = rBase.ty.metaKind := by
    unfold checkPatternCompat at hcompat
    cases hty : rBase.ty <;> cases pat <;> simp [hty] at hcompat ⊢
    all_goals first | rfl | exact absurd hcompat (by simp [throwWf])
  refine ⟨?_, ?_, hbase.pointee_wf⟩
  · rw [Ty.Wf, wf_isOk_unit_iff]
    unfold Ty.checkWf
    have hbwf : rBase.ty.checkWf T prog = .ok () := wf_isOk_unit_iff.mp hbase.ty_wf
    simp only [hbwf, bind, Except.bind]
    obtain ⟨hl_wf, hl_al, hl_mk⟩ := ty_wf_layout_spec rBase.ty hbase.ty_wf hbase.layout_eq
    have hlay_eq : (Ty.PatternedPrim rBase.ty pat).layout? T = some rBase.pointee.layout := hbase.layout_eq
    have hlay_ok : (do
        let some layout := (Ty.PatternedPrim rBase.ty pat).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.PatternedPrim rBase.ty pat).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit) = .ok () := by
      simp only [hlay_eq, hl_wf, hl_al, hmk_eq, hl_mk, beq_self_eq_true, ensureWfPure_true_eq,
        bind, Except.bind]
    unfold checkPatternCompat at hcompat
    cases hty : rBase.ty with
    | Int int_ty =>
      cases pat with
      | PatternedPtrNonNull => simp [hty, throwWf] at hcompat
      | PatternedInt niches =>
        simp only [hty] at hcompat
        obtain ⟨_, hfor, _⟩ := except_bind_ok hcompat
        have hall := forIn_niches_ok_all int_ty niches hfor
        dsimp only
        split
        · rename_i err herr
          rw [forIn_niches_of_all_gen int_ty niches _ (fun hd h1 h2 h3 => by
            have e1 : ensureWfPure (decide (hd.1 < hd.2)) "Type::PatternedPrim: Niches must be non-empty intervals!" = .ok () := by
              unfold ensureWfPure; simp [h1]
            have e2 : ensureWfPure (int_ty.canRepresent hd.1) "Type::PatternedPrim: Niches must be contained in possible values of type!" = .ok () := by
              unfold ensureWfPure; simp [h2]
            have e3 : ensureWfPure (int_ty.canRepresent (hd.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!" = .ok () := by
              unfold ensureWfPure; simp [h3]
            rw [e1, e2, e3]
            rfl) hall] at herr
          cases herr
        · have hlay_ok' : (do
              let some layout := ((Ty.Int int_ty).PatternedPrim (.PatternedInt niches)).layout? T | throwWf "Type: invalid layout"
              layout.checkWf T prog
              layout.checkAligned
              ensureWfPure (layout.metaKind == ((Ty.Int int_ty).PatternedPrim (.PatternedInt niches)).metaKind)
                "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit) = Except.ok () := by
            simpa [hty] using hlay_ok
          exact hlay_ok'
    | Ptr pt =>
      cases pat with
      | PatternedInt _ => simp [hty, throwWf] at hcompat
      | PatternedPtrNonNull =>
        cases hpt : pt <;> simp only [hty, hpt] at hcompat
        · cases hcompat
        · cases hcompat
        · rename_i meta_kind
          dsimp only
          have hlay_ok' : (do
              let some layout := ((Ty.Ptr (.Raw meta_kind)).PatternedPrim .PatternedPtrNonNull).layout? T | throwWf "Type: invalid layout"
              layout.checkWf T prog
              layout.checkAligned
              ensureWfPure (layout.metaKind == ((Ty.Ptr (.Raw meta_kind)).PatternedPrim .PatternedPtrNonNull).metaKind)
                "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit) = Except.ok () := by
            simpa [hty, hpt] using hlay_ok
          exact hlay_ok'
        · cases hcompat
        · cases hcompat
    | _ =>
      cases pat <;> simp [hty, throwWf] at hcompat
  · exact hbase.layout_eq

private theorem resolvedTyWf_pattern {T : Type} [Target T] {prog : Program}
    {rBase : ResolvedTy} {pat : PrimPattern} {inh : Bool}
    (hbase : ResolvedTyWf T prog rBase) (hcompat : checkPatternCompat rBase.ty pat = .ok ()) :
    ResolvedTyWf T prog { rBase with
      ty := .PatternedPrim rBase.ty pat
      pointee := { rBase.pointee with inhabited := inh } } :=
  let hc := resolvedTyCoreWf_pattern hbase.toCoreWf hcompat
  ⟨hc.ty_wf, hc.layout_eq, hc.pointee_wf, hbase.dynAssocs_wf⟩

private theorem resolvedTyWf_slice {T : Type} [Target T] {prog : Program}
    {rElem : ResolvedTy} {layout : LayoutStrategy} {ecells : List (Offset × Size)}
    (helem : ResolvedTyCoreWf T prog rElem)
    (hlay : (Ty.Slice rElem.ty).layout? T = some layout)
    (huc : rElem.pointee.unsafe_cells = .Sized ecells) :
    ResolvedTyWf T prog {
      ty := .Slice rElem.ty
      pointee := {
        layout := layout
        inhabited := true
        unsafe_cells := .Slice ecells
        freeze := rElem.pointee.freeze
        unpin := rElem.pointee.unpin
      }
      isPointeeOnly := rElem.isPointeeOnly
    } := by
  have hlay' := hlay
  unfold Ty.layout? at hlay'
  cases helay : rElem.ty.layout? T with
  | none => simp [helay] at hlay'
  | some elay =>
    cases elay with
    | Sized esz eal =>
      simp only [helay, Option.some.injEq] at hlay'
      subst hlay'
      have he_lay_eq : rElem.pointee.layout = .Sized esz eal := by
        rw [helem.layout_eq] at helay; exact Option.some.inj helay
      have hep := helem.pointee_wf
      unfold PointeeInfo.checkWf at hep
      rw [he_lay_eq, huc] at hep
      obtain ⟨_, _, huc_wf⟩ := except_bind_ok hep
      obtain ⟨hl_wf, hl_al, _⟩ := ty_wf_layout_spec rElem.ty helem.ty_wf helay
      have hvsz : Target.validSize T esz = true := by
        unfold LayoutStrategy.checkWf at hl_wf; exact ensureWfPure_eq_ok_true hl_wf
      have hmod : (esz.bytes % eal.bytes == 0) = true := by
        unfold LayoutStrategy.checkAligned at hl_al; exact ensureWfPure_eq_ok_true hl_al
      have hewf : rElem.ty.checkWf T prog = .ok () := wf_isOk_unit_iff.mp helem.ty_wf
      have hlay_wf_slice : LayoutStrategy.checkWf T prog (.Slice esz eal) = .ok () := by
        unfold LayoutStrategy.checkWf; rw [hvsz]; rfl
      have hlay_al_slice : LayoutStrategy.checkAligned (.Slice esz eal) = .ok () := by
        unfold LayoutStrategy.checkAligned; simp [hmod]; rfl
      refine ⟨?_, hlay, ?_, trivial⟩
      · rw [Ty.Wf, wf_isOk_unit_iff]
        unfold Ty.checkWf
        simp only [hewf, helay, bind, Except.bind]
        change (do
          let some layout := (Ty.Slice rElem.ty).layout? T | throwWf "Type: invalid layout"
          layout.checkWf T prog
          layout.checkAligned
          ensureWfPure (layout.metaKind == (Ty.Slice rElem.ty).metaKind)
            "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
        simp only [hlay, hlay_wf_slice, hlay_al_slice, LayoutStrategy.metaKind, Ty.metaKind,
          beq_self_eq_true, ensureWfPure_true_eq, bind, Except.bind]
      · unfold PointeeInfo.checkWf UnsafeCellStrategy.checkWf
        simp only [hlay_wf_slice, bind, Except.bind]
        exact huc_wf
    | _ => simp [helay] at hlay'

private theorem resolvedTyWf_array {T : Type} [Target T] {prog : Program}
    {rElem : ResolvedTy} {mCount : Int} {layout : LayoutStrategy}
    {esz : Size} {eal : Align} {ecells : List (Offset × Size)}
    (helem : ResolvedTyCoreWf T prog rElem)
    (hnn : 0 ≤ mCount)
    (hlay : (Ty.Array rElem.ty mCount).layout? T = some layout)
    (hpl : rElem.pointee.layout = .Sized esz eal)
    (huc : rElem.pointee.unsafe_cells = .Sized ecells)
    (hvsz : ∀ sz al, layout = .Sized sz al → Target.validSize T sz = true) :
    ResolvedTyWf T prog {
      ty := .Array rElem.ty mCount
      pointee := {
        layout := layout
        inhabited := rElem.pointee.inhabited || mCount == 0
        unsafe_cells := .Sized (arrayUnsafeCells esz mCount.toNat ecells)
        freeze := rElem.pointee.freeze
        unpin := rElem.pointee.unpin
      }
      isPointeeOnly := rElem.isPointeeOnly
    } := by
  have helay : rElem.ty.layout? T = some (.Sized esz eal) := by
    rw [helem.layout_eq, hpl]
  have hlay' := hlay
  unfold Ty.layout? at hlay'
  have hnotlt : ¬ mCount < 0 := Int.not_lt.mpr hnn
  simp only [hnotlt, ↓reduceIte, helay] at hlay'
  have hmul_nn : ¬ esz.bytes * mCount < 0 :=
    Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hnn)
  have hfrom : Size.fromBytes (esz.bytes * mCount) = some ⟨mCount.toNat * esz.raw⟩ := by
    unfold Size.fromBytes
    simp only [hmul_nn, ↓reduceIte, Option.some.injEq]
    congr 1
    have hbytes : esz.bytes = Int.ofNat esz.raw := rfl
    have hm : mCount = Int.ofNat mCount.toNat := (Int.toNat_of_nonneg hnn).symm
    rw [hbytes, hm]
    exact Nat.mul_comm _ _
  rw [hfrom] at hlay'
  simp only [Option.some.injEq] at hlay'
  subst hlay'
  have hvsz' := hvsz ⟨mCount.toNat * esz.raw⟩ eal rfl
  have hep := helem.pointee_wf
  unfold PointeeInfo.checkWf at hep
  rw [hpl, huc] at hep
  obtain ⟨_, _, huc_wf⟩ := except_bind_ok hep
  obtain ⟨_, hl_al, _⟩ := ty_wf_layout_spec rElem.ty helem.ty_wf helay
  have hmod_e : esz.bytes % eal.bytes = 0 := by
    unfold LayoutStrategy.checkAligned at hl_al
    exact beq_iff_eq.mp (ensureWfPure_eq_ok_true hl_al)
  have hmod_tot : (⟨mCount.toNat * esz.raw⟩ : Size).bytes % eal.bytes = 0 := by
    have hb : (⟨mCount.toNat * esz.raw⟩ : Size).bytes = Int.ofNat mCount.toNat * esz.bytes := by
      simp [Size.bytes, Int.natCast_mul]
    rw [hb, Int.mul_emod, hmod_e]
    simp
  have hlay_wf_arr : LayoutStrategy.checkWf T prog (.Sized ⟨mCount.toNat * esz.raw⟩ eal) = .ok () := by
    unfold LayoutStrategy.checkWf; rw [hvsz']; rfl
  have hlay_al_arr : LayoutStrategy.checkAligned (.Sized ⟨mCount.toNat * esz.raw⟩ eal) = .ok () := by
    unfold LayoutStrategy.checkAligned; simp [hmod_tot]; rfl
  have hewf : rElem.ty.checkWf T prog = .ok () := wf_isOk_unit_iff.mp helem.ty_wf
  refine ⟨?_, hlay, ?_, trivial⟩
  · rw [Ty.Wf, wf_isOk_unit_iff]
    unfold Ty.checkWf
    have hnn_ok : ensureWfPure (decide (mCount ≥ 0)) "Type::Array: negative amount of elements" = .ok () := by
      unfold ensureWfPure; simp [hnn]
    simp only [hnn_ok, hewf, helay, bind, Except.bind]
    change (do
      let some layout := (Ty.Array rElem.ty mCount).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Array rElem.ty mCount).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    simp only [hlay, hlay_wf_arr, hlay_al_arr, LayoutStrategy.metaKind, Ty.metaKind,
      beq_self_eq_true, ensureWfPure_true_eq, bind, Except.bind]
  · unfold PointeeInfo.checkWf UnsafeCellStrategy.checkWf
    simp only [hlay_wf_arr, bind, Except.bind]
    exact arrayUnsafeCells_checkCells esz mCount.toNat ecells huc_wf

private theorem forIn_list_append_all {α β : Type} (xs : List α)
    (f : α → Except String β) (P : β → Prop)
    (hstep : ∀ x ∈ xs, ∀ b, f x = .ok b → P b)
    (acc0 : List β) (hacc0 : ∀ b ∈ acc0, P b) (res : List β)
    (h : forIn xs acc0 (fun x acc => do
      let b ← f x
      pure (.yield (acc ++ [b]))) = .ok res) :
    ∀ b ∈ res, P b := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hacc0
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hf : f hd with
    | error e => simp [hf] at h
    | ok b =>
      simp only [hf, pure, Except.pure] at h
      refine ih (fun x hx => hstep x (List.Mem.tail _ hx)) (acc0 ++ [b]) ?_ h
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hacc0 y hy
      · exact hstep hd (List.Mem.head _) _ hf

private theorem forIn_list_append_zipIdx_all {α β : Type} (xs : List (α × Nat))
    (f : α → Nat → Except String β) (P : β → Prop)
    (hstep : ∀ x idx, (x, idx) ∈ xs → ∀ b, f x idx = .ok b → P b)
    (acc0 : List β) (hacc0 : ∀ b ∈ acc0, P b) (res : List β)
    (h : forIn xs acc0 (fun (x, idx) acc => do
      let b ← f x idx
      pure (ForInStep.yield (acc ++ [b]))) = .ok res) :
    ∀ b ∈ res, P b := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hacc0
  | cons hd tl ih =>
    rcases hd with ⟨x, idx⟩
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hf : f x idx with
    | error e => simp [hf] at h
    | ok b =>
      simp only [hf, pure, Except.pure] at h
      refine ih (fun y j hy => hstep y j (List.Mem.tail _ hy)) (acc0 ++ [b]) ?_ h
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hacc0 z hz
      · exact hstep x idx (List.Mem.head _) _ hf

mutual
  private theorem destructCompat_of_beq :
      ∀ (a b : ResolvedTraitRef), (a == b) = true → a.destructCompat b = true
    | .NoopDestruct, .NoopDestruct, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _ => rfl
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, h => by
      have h' : (tid1 == tid2 && as1 == as2 && cc1 == cc2) = true := h
      simp only [Bool.and_eq_true] at h'
      cases as1 <;> cases as2 <;>
        simp [ResolvedTraitRef.destructCompat, h'.1.1, h'.1.2]
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2, h => by
      have h' : (id1 == id2 && ts1 == ts2 && cs1 == cs2 && ResolvedTraitRef.beqList trs1 trs2) = true := h
      simp only [Bool.and_eq_true] at h'
      simp only [ResolvedTraitRef.destructCompat, h'.1.1.1, h'.1.1.2, h'.1.2, Bool.true_and]
      exact destructCompatList_of_beq trs1 trs2 h'.2
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 vk1 nsk1, .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 vk2 nsk2, h => by
      simpa [ResolvedTraitRef.destructCompat] using h
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, h => by
      simpa [ResolvedTraitRef.destructCompat] using h
    | .NoopDestruct, .Impl _ _ _ _, _ | .NoopDestruct, .UnknownDestruct, _
    | .Impl _ _ _ _, .NoopDestruct, _ | .Impl _ _ _ _, .UnknownDestruct, _
    | .UnknownDestruct, .NoopDestruct, _ | .UnknownDestruct, .Impl _ _ _ _, _ => by
      simp [ResolvedTraitRef.destructCompat]
    | .NoopDestruct, .Builtin _ _ _, h | .NoopDestruct, .Dyn _ _ _ _ _ _ _ _ _, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, h
    | .Impl _ _ _ _, .Builtin _ _ _, h | .Impl _ _ _ _, .Dyn _ _ _ _ _ _ _ _ _, h
    | .Impl _ _ _ _, .UnsupportedDynAssocBound _, h
    | .UnknownDestruct, .Builtin _ _ _, h | .UnknownDestruct, .Dyn _ _ _ _ _ _ _ _ _, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, h
    | .Builtin _ _ _, .NoopDestruct, h | .Builtin _ _ _, .Impl _ _ _ _, h
    | .Builtin _ _ _, .UnknownDestruct, h | .Builtin _ _ _, .Dyn _ _ _ _ _ _ _ _ _, h
    | .Builtin _ _ _, .UnsupportedDynAssocBound _, h
    | .Dyn _ _ _ _ _ _ _ _ _, .NoopDestruct, h | .Dyn _ _ _ _ _ _ _ _ _, .Impl _ _ _ _, h
    | .Dyn _ _ _ _ _ _ _ _ _, .UnknownDestruct, h | .Dyn _ _ _ _ _ _ _ _ _, .Builtin _ _ _, h
    | .Dyn _ _ _ _ _ _ _ _ _, .UnsupportedDynAssocBound _, h
    | .UnsupportedDynAssocBound _, .NoopDestruct, h | .UnsupportedDynAssocBound _, .Impl _ _ _ _, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, h | .UnsupportedDynAssocBound _, .Builtin _ _ _, h
    | .UnsupportedDynAssocBound _, .Dyn _ _ _ _ _ _ _ _ _, h =>
      by cases h

  private theorem destructCompatList_of_beq :
      ∀ (xs ys : List ResolvedTraitRef), ResolvedTraitRef.beqList xs ys = true →
        ResolvedTraitRef.destructCompatList xs ys = true
    | [], [], _ => rfl
    | a :: as, b :: bs, h => by
      simp only [ResolvedTraitRef.beqList, Bool.and_eq_true] at h
      simp only [ResolvedTraitRef.destructCompatList, Bool.and_eq_true]
      exact ⟨destructCompat_of_beq a b h.1, destructCompatList_of_beq as bs h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

private theorem list_destructCompat_of_beq :
    ∀ (xs ys : List ResolvedTraitRef), (xs == ys) = true →
      xs.length = ys.length ∧ (xs.zip ys).all (fun p => p.1.destructCompat p.2) = true
  | [], [], _ => ⟨rfl, rfl⟩
  | a :: as, b :: bs, h => by
    simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
    have ih := list_destructCompat_of_beq as bs h.2
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨congrArg Nat.succ ih.1, destructCompat_of_beq a b h.1, ih.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem matchesKey_to_destructCompat (e : OracleEntry) (declId : Nat)
    (mTys : List Ty) (mConsts : List Int) (mPts : List PointeeInfo)
    (rTraits : List ResolvedTraitRef) (mPo : List Bool)
    (mNt : List ReprCNicheTree := [])
    (mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := [])
    (mDaArgKeys : List (List (Option DynTraitArgKey)) := [])
    (mDaValKeys : List (List NominalTyKey) := [])
    (mNomKeys : List NominalTyKey := [])
    (mRawMarkers : List (Option (Bool × Bool)) := [])
    (h : e.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true) :
    e.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true := by
  unfold OracleEntry.matchesKey at h
  unfold OracleEntry.matchesKeyDestructCompat
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  simp only [beq_iff_eq] at h5 ⊢
  exact list_destructCompat_of_beq e.resolvedTraitArgs rTraits h5

private theorem resolvedTyCoreWf_with_meta {T : Type} [Target T] {prog : Program}
    {r r' : ResolvedTy}
    (hwf : ResolvedTyCoreWf T prog r)
    (hty : r'.ty = r.ty) (hpt : r'.pointee = r.pointee) :
    ResolvedTyCoreWf T prog r' :=
  ⟨hty ▸ hwf.ty_wf, hty ▸ hpt ▸ hwf.layout_eq, hpt ▸ hwf.pointee_wf⟩

private theorem resolvedTyWf_with_meta {T : Type} [Target T] {prog : Program}
    {r r' : ResolvedTy}
    (hwf : ResolvedTyWf T prog r)
    (hty : r'.ty = r.ty) (hpt : r'.pointee = r.pointee)
    (hda : DynAssocListAll (ResolvedTyCoreWf T prog) r'.dynAssocs) :
    ResolvedTyWf T prog r' :=
  ⟨hty ▸ hwf.ty_wf, hty ▸ hpt ▸ hwf.layout_eq, hpt ▸ hwf.pointee_wf, hda⟩

private theorem lookupDynAssoc?_mem {α : Type} {eq : α → α → Bool}
    {entries : List (Nat × Nat × List Nat × Option α)} {tid aid : Nat} {sp : List Nat} {v : α}
    (h : lookupDynAssoc? eq entries tid aid sp = some v) :
    ∃ p ∈ entries, p.2.2.2 = some v := by
  unfold lookupDynAssoc? at h
  have hgrp : ∀ grp : List (Nat × Nat × List Nat × Option α),
      (∀ p ∈ grp, p ∈ entries) →
      (match grp with
       | [(_, _, _, v?)] => v?
       | (_, _, _, some v) :: rest =>
         if rest.all (fun p => match p.2.2.2 with | some w => eq w v | none => false) then some v else none
       | _ => none) = some v →
      ∃ p ∈ entries, p.2.2.2 = some v := by
    intro grp hsub hm
    cases grp with
    | nil => cases hm
    | cons p rest =>
      rcases p with ⟨a1, b1, sp1, v1⟩
      cases rest with
      | nil =>
        dsimp only at hm
        exact ⟨(a1, b1, sp1, v1), hsub _ (List.Mem.head _), hm⟩
      | cons q rest' =>
        cases v1 with
        | none => cases hm
        | some w =>
          dsimp only at hm
          split at hm
          · simp only [Option.some.injEq] at hm
            subst hm
            exact ⟨(a1, b1, sp1, some w), hsub _ (List.Mem.head _), rfl⟩
          · cases hm
  dsimp only at h
  split at h
  · exact hgrp _ (fun p hp => (List.mem_filter.mp hp).1) h
  · exact hgrp _ (fun p hp => (List.mem_filter.mp hp).1) h

private theorem lookupDynAssocWithArgsKey?_mem {α : Type} {eq : α → α → Bool}
    {entries : List (Nat × Nat × List Nat × Option α)}
    {argKeys : List (Option DynTraitArgKey)} {valKeys : List NominalTyKey}
    {tid aid : Nat} {sp : List Nat} {qk : Option DynTraitArgKey}
    {v : α} {vk : NominalTyKey}
    (h : lookupDynAssocWithArgsKey? eq entries argKeys valKeys tid aid sp qk = some (v, vk)) :
    ∃ p ∈ entries, p.2.2.2 = some v := by
  unfold lookupDynAssocWithArgsKey? at h
  have hgrp : ∀ req (grp : List ((Nat × Nat × List Nat × Option α) × Nat)),
      (∀ q ∈ grp, q.1 ∈ entries) →
      (match grp with
       | [((_, _, _, some w), i0)] => some (w, valKeys.getD i0 .unknown)
       | ((_, _, _, some w), i0) :: rest =>
         let k0 := valKeys.getD i0 .unknown
         let nomOk (i : Nat) : Bool := !req || (k0.isConcrete && valKeys.getD i .unknown == k0)
         if rest.all (fun ((_, _, _, w?), i) =>
           match w? with | some x => eq x w && nomOk i | none => false) then
           some (w, k0)
         else none
       | _ => none) = some (v, vk) →
      ∃ p ∈ entries, p.2.2.2 = some v := by
    intro req grp hsub hm
    cases grp with
    | nil => cases hm
    | cons hd tl =>
      rcases hd with ⟨⟨a1, b1, sp1, v1⟩, i0⟩
      cases v1 with
      | none => cases tl <;> cases hm
      | some w =>
        cases tl with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          exact ⟨(a1, b1, sp1, some w), hsub _ (List.Mem.head _), by simp [hm.1]⟩
        | cons hd2 tl2 =>
          dsimp only at hm
          split at hm
          · simp only [Option.some.injEq, Prod.mk.injEq] at hm
            exact ⟨(a1, b1, sp1, some w), hsub _ (List.Mem.head _), by simp [hm.1]⟩
          · cases hm
  have hmem_idx : ∀ q ∈ entries.zipIdx, q.1 ∈ entries := fun q hq => by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_zipIdx] at hi
    rw [← heq, List.getElem_zipIdx]
    exact List.getElem_mem hi
  dsimp only at h
  split at h
  · exact hgrp false _ (fun q hq => hmem_idx q (List.mem_filter.mp hq).1) h
  · cases qk with
    | none => exact hgrp true _ (fun q hq => hmem_idx q (List.mem_filter.mp hq).1) h
    | some _ =>
      dsimp only at h
      split at h
      · exact hgrp true _ (fun q hq => hmem_idx q (List.mem_filter.mp (List.mem_filter.mp hq).1).1) h
      · exact hgrp true _ (fun q hq => hmem_idx q (List.mem_filter.mp hq).1) h

private theorem lookupDynAssocWithArgs?_mem {α : Type} {eq : α → α → Bool}
    {entries : List (Nat × Nat × List Nat × Option α)}
    {argKeys : List (Option DynTraitArgKey)} {valKeys : List NominalTyKey}
    {tid aid : Nat} {sp : List Nat} {qk : Option DynTraitArgKey} {v : α}
    (h : lookupDynAssocWithArgs? eq entries argKeys valKeys tid aid sp qk = some v) :
    ∃ p ∈ entries, p.2.2.2 = some v := by
  unfold lookupDynAssocWithArgs? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨w, vk⟩, hw, rfl⟩ := h
  exact lookupDynAssocWithArgsKey?_mem hw

end Helpers

/-! ## Section 2: Mutual Soundness for `resolveMetaKind?`, `resolveTraitRef?`, `resolvePoly?`, `resolvePointee?` -/

section MutualWf

private theorem except_ite_throw_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : (if c = true then match (throw msg : Except String Unit) with
            | .error err => .error err
            | .ok _ => k
          else k) = .ok x) : k = .ok x := by
  cases c
  · simpa using h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem except_letFun_ok {α β : Type} {v : α} {f : α → Except String β} {res : β}
    (h : (have x := v; f x) = .ok res) : f v = .ok res := h

private theorem except_app_unit_letFun_ok {α β : Type} {v : α} {f : α → Except String β} {res : β}
    (h : (fun _ : Unit => have x := v; f x) () = .ok res) : f v = .ok res := h

private theorem except_have_jp_ite_throw_ok {β : Type} {c : Bool} {msg : String}
    {k : Unit → Except String β} {res : β}
    (h : (have __do_jp : Unit → Except String β := k
          if c = true then (do let __r ← throw msg; __do_jp __r) else __do_jp ()) = .ok res) :
    k () = .ok res := by
  cases c
  · exact h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem except_ite_false_ok {β : Type} {c : Bool} {t f : Except String β}
    {res : β}
    (hc : c = false)
    (h : (if c = true then t else f) = .ok res) :
    f = .ok res := by
  subst hc; exact h

private theorem except_ite_true_ok {β : Type} {c : Bool} {t f : Except String β}
    {res : β}
    (hc : c = true)
    (h : (if c = true then t else f) = .ok res) :
    t = .ok res := by
  subst hc; exact h

private theorem except_app_unit_ite_false_ok {β : Type} {c : Bool} {t f : Except String β}
    {res : β}
    (hc : c = false)
    (h : (fun _ : Unit => if c = true then t else f) () = .ok res) :
    f = .ok res := by
  subst hc; exact h

private theorem except_app_unit_ite_true_ok {β : Type} {c : Bool} {t f : Except String β}
    {res : β}
    (hc : c = true)
    (h : (fun _ : Unit => if c = true then t else f) () = .ok res) :
    t = .ok res := by
  subst hc; exact h

private theorem except_have_jp_ite_false_ok {β : Type} {c : Bool} {t : Except String β}
    {k : Unit → Except String β} {res : β}
    (hc : c = false)
    (h : (have __do_jp : Unit → Except String β := k
          if c = true then t else __do_jp ()) = .ok res) :
    k () = .ok res := by
  subst hc; exact h

private theorem except_have_jp_ite_true_ok {β : Type} {c : Bool} {t : Except String β}
    {k : Unit → Except String β} {res : β}
    (hc : c = true)
    (h : (have __do_jp : Unit → Except String β := k
          if c = true then t else __do_jp ()) = .ok res) :
    t = .ok res := by
  subst hc; exact h

private theorem except_app_unit_bind_ok {ε α β : Type} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : (fun _ : Unit => x >>= f) () = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b :=
  except_bind_ok h

private theorem except_prod_match_ok {α β γ : Type} {p : α × β}
    {f : α → β → Except String γ} {res : γ}
    (h : (match p with | (a, b) => f a b) = .ok res) :
    f p.1 p.2 = .ok res := by
  rcases p with ⟨a, b⟩; exact h

private theorem except_app_unit_prod_match_ok {α β γ : Type} {p : α × β}
    {f : α → β → Except String γ} {res : γ}
    (h : (fun _ : Unit => match p with | (a, b) => f a b) () = .ok res) :
    f p.1 p.2 = .ok res := by
  rcases p with ⟨a, b⟩; exact h

private theorem except_app_unit_have_jp_ite_throw_ok {β : Type} {c : Bool} {msg : String}
    {k : Unit → Except String β} {res : β}
    (h : (fun _ : Unit =>
          have __do_jp : Unit → Except String β := k
          if c = true then (do let __r ← throw msg; __do_jp __r) else __do_jp ()) () = .ok res) :
    k () = .ok res := by
  cases c
  · exact h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem except_box_match_ok {β : Type} {ty : Ty} {arg0? : Option ResolvedTy}
    {f : PointeeInfo → ResolvedTy → Except String β} {m1 : String} {m2 : Ty → String} {res : β}
    (h : (match ty, arg0? with
          | .Ptr (.Box innerPi), some rInner => f innerPi rInner
          | .Ptr (.Box _), none => throw m1
          | other, _ => throw (m2 other)) = .ok res) :
    ∃ innerPi rInner, ty = .Ptr (.Box innerPi) ∧ arg0? = some rInner ∧ f innerPi rInner = .ok res := by
  cases ty with
  | Ptr pt => cases pt with
    | Box innerPi => cases arg0? with
      | none => simp [throw, throwThe, MonadExceptOf.throw] at h
      | some rInner => exact ⟨innerPi, rInner, rfl, rfl, h⟩
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem except_ite_split_ok {β : Type} {c : Bool} {t f : Except String β} {res : β}
    (h : (if c = true then t else f) = .ok res) :
    (c = true ∧ t = .ok res) ∨ (c = false ∧ f = .ok res) := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

private theorem except_have_jp_ite_ite_throw_ok {β : Type} {c1 c2 : Bool} {msg : String}
    {k : Unit → Except String β} {res : β}
    (h : (have __do_jp : Unit → Except String β := k
          if c1 = true then
            (if c2 = true then (do let __r ← throw msg; __do_jp __r) else __do_jp ())
          else __do_jp ()) = .ok res) :
    k () = .ok res := by
  cases c1
  · exact h
  · cases c2
    · exact h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem option_match_some_error {β : Type} (o : Option String) (msg : String) (r : β)
    (h : (match o with | some boxErr => Except.error boxErr | _ => Except.error msg) = (.ok r : Except String β)) :
    False := by
  cases o <;> cases h

/-- Membership and key-match extraction from `LayoutOracle.lookup?`. -/
theorem oracle_lookup?_mem {oracle : LayoutOracle} {declId : Nat}
    {mTys : List Ty} {mConsts : List Int} {mPts : List PointeeInfo}
    {rTraits : List ResolvedTraitRef} {mPo : List Bool} {mNt : List ReprCNicheTree}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDaArgKeys : List (List (Option DynTraitArgKey))}
    {mDaValKeys : List (List NominalTyKey)}
    {mNomKeys : List NominalTyKey}
    {mRawMarkers : List (Option (Bool × Bool))} {entry : OracleEntry}
    (h : oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = some entry) :
    entry ∈ oracle.entries ∧
    entry.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true := by
  unfold LayoutOracle.lookup? at h
  cases hfind : oracle.entries.find? (fun e => e.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers) with
  | some e =>
    simp only [hfind, Option.some.injEq] at h
    subst h
    exact ⟨List.mem_of_find?_eq_some hfind,
      matchesKey_to_destructCompat _ _ _ _ _ _ _ _ _ _ _ _ _
        (List.find?_some (p := fun e : OracleEntry => e.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers) hfind)⟩
  | none =>
    simp only [hfind] at h
    cases hfilt : oracle.entries.filter (fun e => e.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers) with
    | nil => simp [hfilt] at h
    | cons hd tl =>
      simp only [hfilt] at h
      simp at h
      obtain ⟨_, rfl⟩ := h
      have hmem : hd ∈ oracle.entries.filter (fun e => e.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers) := by
        rw [hfilt]; exact List.Mem.head _
      exact List.mem_filter.mp hmem

/-- Exact `matchesKey` extraction from `LayoutOracle.lookup?` when exact `find?` succeeded. -/
theorem oracle_lookup?_mem_exact {oracle : LayoutOracle} {declId : Nat}
    {mTys : List Ty} {mConsts : List Int} {mPts : List PointeeInfo}
    {rTraits : List ResolvedTraitRef} {mPo : List Bool} {mNt : List ReprCNicheTree}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDaArgKeys : List (List (Option DynTraitArgKey))}
    {mDaValKeys : List (List NominalTyKey)}
    {mNomKeys : List NominalTyKey}
    {mRawMarkers : List (Option (Bool × Bool))} {entry : OracleEntry}
    (hfind : oracle.entries.find? (fun e => e.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers) = some entry) :
    entry ∈ oracle.entries ∧
    entry.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true :=
  ⟨List.mem_of_find?_eq_some hfind,
    List.find?_some (p := fun e : OracleEntry => e.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers) hfind⟩

local macro "po_finish_layout_r_eq" h:term : tactic =>
  `(tactic| (
    obtain ⟨⟨⟩, _, hs⟩ := except_app_unit_bind_ok $h
    obtain ⟨_, _, hret⟩ := except_bind_ok hs
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    exact hret.2.symm))

local macro "po_kind_struct_r_eq" h:term : tactic =>
  `(tactic| (
    have hs := except_app_unit_letFun_ok $h
    replace hs := except_letFun_ok hs
    replace hs := except_letFun_ok hs
    replace hs := except_letFun_ok hs
    replace hs := except_have_jp_ite_throw_ok hs
    replace hs := except_app_unit_have_jp_ite_throw_ok hs
    replace hs := except_app_unit_have_jp_ite_throw_ok hs
    cases except_ite_split_ok hs with
    | inl hp =>
      have hs1 := except_have_jp_ite_ite_throw_ok hp.2
      replace hs1 := except_app_unit_have_jp_ite_throw_ok hs1
      po_finish_layout_r_eq hs1
    | inr hp =>
      po_finish_layout_r_eq hp.2))

local macro "po_kind_union_r_eq" h:term : tactic =>
  `(tactic| (
    have hs := except_app_unit_letFun_ok $h
    replace hs := except_letFun_ok hs
    replace hs := except_letFun_ok hs
    replace hs := except_letFun_ok hs
    replace hs := except_have_jp_ite_throw_ok hs
    cases except_ite_split_ok hs with
    | inl hp =>
      have hs1 := except_have_jp_ite_ite_throw_ok hp.2
      replace hs1 := except_app_unit_have_jp_ite_throw_ok hs1
      po_finish_layout_r_eq hs1
    | inr hp =>
      po_finish_layout_r_eq hp.2))

local macro "po_kind_enum_nonunsafe_r_eq" h:term : tactic =>
  `(tactic| (
    cases except_ite_split_ok $h with
    | inl hp1 =>
      have hs2 := except_letFun_ok hp1.2
      replace hs2 := except_have_jp_ite_ite_throw_ok hs2
      cases except_ite_split_ok hs2 with
      | inl hp2 =>
        have hs3 := except_letFun_ok hp2.2
        replace hs3 := except_have_jp_ite_throw_ok hs3
        po_finish_layout_r_eq hs3
      | inr hp2 =>
        po_finish_layout_r_eq hp2.2
    | inr hp1 =>
      po_finish_layout_r_eq hp1.2))

local macro "po_kind_enum_r_eq" h:term : tactic =>
  `(tactic| (
    have hs := except_app_unit_letFun_ok $h
    replace hs := except_letFun_ok hs
    replace hs := except_letFun_ok hs
    cases except_ite_split_ok hs with
    | inl hp =>
      have hs1 := except_letFun_ok hp.2
      replace hs1 := except_have_jp_ite_throw_ok hs1
      po_kind_enum_nonunsafe_r_eq hs1
    | inr hp =>
      have hs1 := except_have_jp_ite_throw_ok hp.2
      replace hs1 := except_app_unit_have_jp_ite_throw_ok hs1
      po_kind_enum_nonunsafe_r_eq hs1))

local macro "po_kind_opaque_r_eq" h:term : tactic =>
  `(tactic| (
    obtain ⟨_, _, hret⟩ := except_bind_ok $h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    exact hret.2.symm))

local macro "po_cond2_and_kind_r_eq" h:term "," adt:term : tactic =>
  `(tactic| (
    have hs := except_app_unit_letFun_ok $h
    cases except_ite_split_ok hs with
    | inl hp =>
      cases hk : ($adt).kind with
      | Struct fs =>
        have hs1 := except_letFun_ok hp.2
        rw [hk] at hs1
        have hs2 := except_app_unit_have_jp_ite_throw_ok (except_have_jp_ite_throw_ok
          (except_letFun_ok (except_letFun_ok (except_letFun_ok hs1))))
        po_kind_struct_r_eq hs2
      | Union fs =>
        have hs1 := except_letFun_ok hp.2
        rw [hk] at hs1
        have hs2 := except_app_unit_have_jp_ite_throw_ok (except_have_jp_ite_throw_ok
          (except_letFun_ok (except_letFun_ok (except_letFun_ok hs1))))
        po_kind_union_r_eq hs2
      | Enum vs =>
        have hs1 := except_letFun_ok hp.2
        rw [hk] at hs1
        have hs2 := except_app_unit_have_jp_ite_throw_ok (except_have_jp_ite_throw_ok
          (except_letFun_ok (except_letFun_ok (except_letFun_ok hs1))))
        po_kind_enum_r_eq hs2
      | Opaque =>
        have hs1 := except_letFun_ok hp.2
        conv at hs1 => lhs; arg 3; rw [hk]
        rw [hk] at hs1
        po_kind_opaque_r_eq hs1
      | Alias inner =>
        have hs1 := except_letFun_ok hp.2
        conv at hs1 => lhs; arg 3; rw [hk]
        rw [hk] at hs1
        po_kind_opaque_r_eq hs1
    | inr hp =>
      cases hk : ($adt).kind with
      | Struct fs =>
        have hs1 := hp.2
        rw [hk] at hs1
        po_kind_struct_r_eq hs1
      | Union fs =>
        have hs1 := hp.2
        rw [hk] at hs1
        po_kind_union_r_eq hs1
      | Enum vs =>
        have hs1 := hp.2
        rw [hk] at hs1
        po_kind_enum_r_eq hs1
      | Opaque =>
        have hs1 := hp.2
        rw [hk] at hs1
        po_kind_opaque_r_eq hs1
      | Alias inner =>
        have hs1 := hp.2
        rw [hk] at hs1
        po_kind_opaque_r_eq hs1))

private theorem buildEntrySpec?_r_eq {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {spec : AdtReprSpec} {r : ResolvedTy} {pi : PointeeInfo}
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r))
    (hpi : entry.pointeeInfo = some pi) :
    r = { ty := entry.monoTy, pointee := pi, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? } := by
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_ite_throw_ok hspec
  cases hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) with
  | none =>
    rw [hfind] at hspec
    have hthrow : (throw s!"oracle entry references missing PolyAdtDecl #{entry.declId} ({entry.name})" :
        Except String (AdtReprSpec × ResolvedTy)) = .ok (spec, r) := hspec
    simp [throw, throwThe, MonadExceptOf.throw] at hthrow
  | some adt =>
    rw [hfind] at hspec
    replace hspec := except_have_jp_ite_throw_ok hspec
    rw [hpi] at hspec
    replace hspec := except_letFun_ok hspec
    replace hspec := except_have_jp_ite_throw_ok hspec
    replace hspec := except_app_unit_letFun_ok hspec
    replace hspec := except_letFun_ok hspec
    cases hbox : adt.isBox with
    | true =>
      replace hspec := except_ite_true_ok hbox hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      obtain ⟨env, _, hspec⟩ := except_app_unit_bind_ok hspec
      obtain ⟨innerPi, rInner, _, _, hspec⟩ := except_box_match_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_letFun_ok hspec
      cases harg1 : env.tyArgs[1]? with
      | none =>
        rw [harg1] at hspec
        replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
        replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hspec
        exact hspec.2.symm
      | some rAlloc =>
        rw [harg1] at hspec
        dsimp only at hspec
        replace hspec := except_letFun_ok hspec
        replace hspec := except_have_jp_ite_throw_ok hspec
        replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
        replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
        replace hspec := except_app_unit_have_jp_ite_throw_ok hspec
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hspec
        exact hspec.2.symm
    | false =>
      replace hspec := except_ite_false_ok hbox hspec
      replace hspec := except_app_unit_letFun_ok hspec
      replace hspec := except_letFun_ok hspec
      replace hspec := except_letFun_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_app_unit_letFun_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      replace hspec := except_have_jp_ite_throw_ok hspec
      cases hpo : entry.pointeeOnly with
      | false =>
        replace hspec := except_app_unit_ite_false_ok hpo hspec
        obtain ⟨env, _, hrest⟩ := except_bind_ok hspec
        cases hk : adt.kind with
        | Struct fields =>
          rw [hk] at hrest
          replace hrest := except_letFun_ok hrest
          obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
          replace hrest := except_letFun_ok hrest
          obtain ⟨w, hw, hret⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hw
          subst hw
          dsimp only at hret
          obtain ⟨_, _, hret2⟩ := except_bind_ok hret
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
          exact hret2.2.symm
        | Union fields =>
          rw [hk] at hrest
          replace hrest := except_letFun_ok hrest
          obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
          replace hrest := except_letFun_ok hrest
          obtain ⟨w, hw, hret⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hw
          subst hw
          dsimp only at hret
          obtain ⟨_, _, hret2⟩ := except_bind_ok hret
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
          exact hret2.2.symm
        | Enum variants =>
          rw [hk] at hrest
          replace hrest := except_letFun_ok hrest
          replace hrest := except_letFun_ok hrest
          replace hrest := except_letFun_ok hrest
          obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
          replace hrest := except_letFun_ok hrest
          replace hrest := except_letFun_ok hrest
          obtain ⟨w, hw, hret⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hw
          subst hw
          dsimp only at hret
          obtain ⟨_, _, hret2⟩ := except_bind_ok hret
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
          exact hret2.2.symm
        | Opaque =>
          rw [hk] at hrest
          replace hrest := except_letFun_ok hrest
          rcases except_ite_split_ok hrest with ⟨_, hrest⟩ | ⟨_, hrest⟩
          · cases harg0 : env.tyArgs[0]? with
            | none =>
              rw [harg0] at hrest
              simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
            | some inner =>
              rw [harg0] at hrest
              dsimp only at hrest
              replace hrest := except_have_jp_ite_throw_ok hrest
              replace hrest := except_app_unit_letFun_ok hrest
              obtain ⟨w, hw, hret⟩ := except_bind_ok hrest
              simp only [pure, Except.pure, Except.ok.injEq] at hw
              subst hw
              obtain ⟨_, _, hret2⟩ := except_bind_ok hret
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
              exact hret2.2.symm
          · cases hpp : adt.isPhantomPinned with
            | false =>
              simp [hpp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
            | true =>
              rw [hpp] at hrest
              dsimp only at hrest
              obtain ⟨w, hw, hret⟩ := except_bind_ok hrest
              simp only [pure, Except.pure, Except.ok.injEq] at hw
              subst hw
              obtain ⟨_, _, hret2⟩ := except_bind_ok hret
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret2
              exact hret2.2.symm
        | Alias inner =>
          rw [hk] at hrest
          replace hrest := except_letFun_ok hrest
          simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
      | true =>
        replace hspec := except_app_unit_ite_true_ok hpo hspec
        obtain ⟨env, _, hspec⟩ := except_bind_ok hspec
        replace hspec := except_letFun_ok hspec
        obtain ⟨_, _, hspec⟩ := except_bind_ok hspec
        replace hspec := except_letFun_ok hspec
        rcases except_ite_split_ok hspec with ⟨hcond1, hspec⟩ | ⟨_, hspec⟩
        · rw [Bool.and_eq_true] at hcond1
          cases harg0 : env.tyArgs[0]? with
          | none =>
            rw [harg0] at hspec
            simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hspec
          | some inner =>
            rw [harg0] at hspec
            replace hspec := except_have_jp_ite_throw_ok hspec
            replace hspec := except_app_unit_letFun_ok hspec
            replace hspec := except_have_jp_ite_throw_ok hspec
            have hnotuw : (!(adt.isUnsafeCell || adt.isUnsafePinned) && (adt.freezeRule == .Structural)) = false := by
              simp [hcond1.1]
            replace hspec := except_app_unit_letFun_ok hspec
            replace hspec := except_ite_false_ok hnotuw hspec
            cases hk : adt.kind with
            | Opaque =>
              rw [hk] at hspec
              po_kind_opaque_r_eq hspec
            | Struct _ => have hc := hcond1.2; rw [hk] at hc; cases hc
            | Union _ => have hc := hcond1.2; rw [hk] at hc; cases hc
            | Enum _ => have hc := hcond1.2; rw [hk] at hc; cases hc
            | Alias _ => have hc := hcond1.2; rw [hk] at hc; cases hc
        · po_cond2_and_kind_r_eq hspec, adt

private theorem oracle_entry_resolvedTyWf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} (hOracle : OracleValid T prog bundle)
    {entry : OracleEntry} (hmem : entry ∈ bundle.oracle.entries)
    {pi : PointeeInfo} (hpi : entry.pointeeInfo = some pi) {po : Bool} :
    ResolvedTyWf T prog { ty := entry.monoTy, pointee := pi, isPointeeOnly := po } := by
  obtain ⟨spec, r0, hspec, hrepr⟩ := hOracle.2 entry hmem
  have hr0 := buildEntrySpec?_r_eq hspec hpi
  subst hr0
  have hwf0 : entry.monoTy.Wf T prog := hrepr.ty_wf
  have hlay0 : entry.monoTy.layout? T = some pi.layout := AdtHasRepr.layout_eq hrepr
  have hpt0 : pi.checkWf T prog = .ok () := AdtHasRepr.pointee_wf hrepr
  exact ⟨hwf0, hlay0, hpt0, trivial⟩

private theorem metaPlaceholder_wf {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) (mk : PointerMetaKind)
    (hmk : match mk with | .VTablePointer tn => prog.traits.containsKey tn = true | _ => True) :
    ResolvedTyMetaWf T prog {
      ty := Poly.unitTy
      pointee := {
        layout := match mk with
          | .None => .Sized Size.ZERO Align.ONE
          | .ElementCount => .Slice Size.ZERO Align.ONE
          | .VTablePointer tn => .TraitObject tn
        inhabited := true
        unsafe_cells := match mk with
          | .None => .Sized []
          | .ElementCount => .Slice []
          | .VTablePointer _ => .TraitObject
        freeze := true
        unpin := true
      }
      isPointeeOnly := true
    } := by
  have hv0 := (targetBasicWf_elim ht).1
  cases mk with
  | None =>
    have hfull : ResolvedTyWf T prog {
        ty := Poly.unitTy
        pointee := { layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
        isPointeeOnly := true } := by
      have hr := resolvedTyWf_unit ht (prog := prog) (inh := true)
        (r := { ty := Poly.unitTy, pointee := { layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } })
        rfl
      exact ⟨hr.ty_wf, hr.layout_eq, hr.pointee_wf, trivial⟩
    exact hfull.toMetaWf
  | ElementCount =>
    refine ⟨?_, fun h => by simp [LayoutStrategy.isSized] at h, trivial⟩
    unfold PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf
    simp only [ensureWfPure, hv0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rw [checkCells_iff_cellsBounded]
    simp only [CellsBounded, Size.ZERO, LE.le]
    exact Nat.zero_le _
  | VTablePointer tn =>
    dsimp only at hmk
    refine ⟨?_, fun h => by simp [LayoutStrategy.isSized] at h, trivial⟩
    unfold PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf ensureWfPure
    simp [hmk, bind, Except.bind]

private theorem forIn_dyn_assocs_all {T : Type} [Target T] {prog : Program}
    (bundle : PolyBundle) (env : MonoEnv) (fuel' : Nat)
    (hPoly : ∀ id allowPo r, resolvePoly? T bundle env id allowPo fuel' = .ok r → ResolvedTyMetaWf T prog r)
    (polyAssocs : List (Nat × Nat × PolyTyId)) (acc0 : List (Nat × Nat × ResolvedTy))
    (hacc0 : ∀ p ∈ acc0, ResolvedTyMetaWf T prog p.2.2) :
    ∀ p ∈ (Id.run (forIn polyAssocs acc0 (fun (trTid, aid, pty) acc =>
      match resolvePoly? T bundle env pty false fuel' with
      | .ok r => pure (ForInStep.yield (acc ++ [(trTid, aid, r)]))
      | .error _ =>
        match resolvePoly? T bundle env pty true fuel' with
        | .ok r => pure (ForInStep.yield (acc ++ [(trTid, aid, r)]))
        | .error _ => pure (ForInStep.yield acc)))),
      ResolvedTyMetaWf T prog p.2.2 := by
  induction polyAssocs generalizing acc0 with
  | nil => simpa using hacc0
  | cons hd tl ih =>
    rcases hd with ⟨trTid, aid, pty⟩
    simp only [List.forIn_cons, Id.run]
    cases h1 : resolvePoly? T bundle env pty false fuel' with
    | ok r =>
      simp only [bind, pure]
      refine ih (acc0 ++ [(trTid, aid, r)]) (fun p hp => ?_)
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hacc0 p hp
      · exact hPoly pty false r h1
    | error _ =>
      cases h2 : resolvePoly? T bundle env pty true fuel' with
      | ok r =>
        simp only [bind, pure]
        refine ih (acc0 ++ [(trTid, aid, r)]) (fun p hp => ?_)
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hacc0 p hp
        · exact hPoly pty true r h2
      | error _ =>
        simp only [bind, pure]
        exact ih acc0 hacc0

private theorem findAdt?_mem {bundle : PolyBundle} {id : Nat} {adt : PolyAdtDecl}
    (h : findAdt? bundle id = .ok adt) : adt ∈ bundle.adts.toList := by
  unfold findAdt? at h
  cases hf : bundle.adts.find? (·.id == id) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some a =>
    simp only [hf, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [← Array.find?_toList] at hf
    exact List.mem_of_find?_eq_some hf

private theorem getPolyTy?_mem {bundle : PolyBundle} {id : PolyTyId} {pty : PolyTyDef}
    (h : getPolyTy? bundle id = .ok pty) : pty ∈ bundle.polyTypes.toList := by
  unfold getPolyTy? at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Array.getElem_mem_toList (by assumption)
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem getPolyTy?_getElem? {bundle : PolyBundle} {id : PolyTyId} {pty : PolyTyDef}
    (h : getPolyTy? bundle id = .ok pty) : bundle.polyTypes[id]? = some pty := by
  unfold getPolyTy? at h
  split at h
  · next hlt =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [hlt]
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem isSized_of_unsafeCells_sized {T : Type} [Target T] {prog : Program}
    {pi : PointeeInfo} {cells : List (Offset × Size)}
    (hwf : pi.checkWf T prog = .ok ()) (huc : pi.unsafe_cells = .Sized cells) :
    pi.layout.isSized = true := by
  unfold PointeeInfo.checkWf at hwf
  obtain ⟨_, _, huc_wf⟩ := except_bind_ok hwf
  unfold UnsafeCellStrategy.checkWf at huc_wf
  rw [huc] at huc_wf
  cases hlay : pi.layout with
  | Sized _ _ => rfl
  | Slice _ _ => simp [hlay, ensureWfPure] at huc_wf
  | TraitObject _ => simp [hlay, ensureWfPure] at huc_wf
  | Tuple _ _ => simp [hlay, ensureWfPure] at huc_wf

/-- Well-formedness of a resolved pointer metadata kind: any vtable trait must exist in `prog`. -/
def MetaKindWf (prog : Program) : PointerMetaKind → Prop
  | .VTablePointer tn => prog.traits.containsKey tn = true
  | _ => True

private theorem forIn_array_except_option_impl_empty (P : ResolvedTy → Prop)
    {α : Type} (xs : Array α)
    (step : α → Option ResolvedTraitRef → Except String (ForInStep (Option ResolvedTraitRef)))
    (hstep : ∀ x cur res, step x cur = .ok (ForInStep.yield res) →
      res = cur ∨ ∃ id, res = some (.Impl id [] [] []))
    (hdone : ∀ x cur res, step x cur = .ok (ForInStep.done res) →
      res = cur ∨ ∃ id, res = some (.Impl id [] [] []))
    (acc0 : Option ResolvedTraitRef)
    (hacc0 : ∀ r, acc0 = some r → ResolvedTraitRefAll P r)
    {r : ResolvedTraitRef}
    (h : forIn xs acc0 step = .ok (some r)) :
    ResolvedTraitRefAll P r := by
  rw [← Array.forIn_toList] at h
  have hlist : ∀ (l : List α) (acc : Option ResolvedTraitRef),
      (∀ r0, acc = some r0 → ResolvedTraitRefAll P r0) →
      forIn l acc step = .ok (some r) →
      ResolvedTraitRefAll P r := by
    intro l
    induction l with
    | nil =>
      intro acc hacc hl
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hl
      exact hacc r hl
    | cons hd tl ih =>
      intro acc hacc hl
      simp only [List.forIn_cons, bind, Except.bind] at hl
      cases hs : step hd acc with
      | error e => simp [hs] at hl
      | ok st =>
        rw [hs] at hl
        cases st with
        | done res =>
          simp only [pure, Except.pure, Except.ok.injEq] at hl
          rcases hdone hd acc res hs with heq | ⟨id, hid⟩
          · rw [heq] at hl; exact hacc r hl
          · rw [hid] at hl; cases hl
            simp only [ResolvedTraitRefAll]
            exact ⟨fun _ hx => absurd hx (by simp), fun _ hx => absurd hx (by simp)⟩
        | yield res =>
          refine ih res ?_ hl
          intro r0 hr0
          rcases hstep hd acc res hs with heq | ⟨id, hid⟩
          · rw [heq] at hr0; exact hacc r0 hr0
          · rw [hid] at hr0; cases hr0
            simp only [ResolvedTraitRefAll]
            exact ⟨fun _ hx => absurd hx (by simp), fun _ hx => absurd hx (by simp)⟩
  exact hlist xs.toList acc0 hacc0 h

private theorem layoutStrategy_checkWf_metaKindWf {T : Type} [Target T] {prog : Program}
    (lay : LayoutStrategy) (h : lay.checkWf T prog = .ok ()) :
    MetaKindWf prog lay.metaKind := by
  induction lay with
  | Sized _ _ | Slice _ _ => simp [LayoutStrategy.metaKind, MetaKindWf]
  | TraitObject tn =>
    unfold LayoutStrategy.checkWf ensureWfPure at h
    simp only [LayoutStrategy.metaKind, MetaKindWf]
    split at h
    · cases h
    · rename_i hn
      simpa using hn
  | Tuple head tail ih =>
    unfold LayoutStrategy.checkWf at h
    obtain ⟨_, _, h1⟩ := except_bind_ok h
    obtain ⟨_, htail, _⟩ := except_bind_ok h1
    exact ih htail

private theorem pointeeInfo_metaKindWf {T : Type} [Target T] {prog : Program}
    {pi : PointeeInfo} (h : pi.checkWf T prog = .ok ()) :
    MetaKindWf prog pi.layout.metaKind := by
  unfold PointeeInfo.checkWf at h
  obtain ⟨_, hlay, _⟩ := except_bind_ok h
  exact layoutStrategy_checkWf_metaKindWf pi.layout hlay

private theorem forIn_list_except_all {α β : Type} (xs : List α) (P : β → Prop)
    (step : α → List β → Except String (ForInStep (List β)))
    (hstep : ∀ x ∈ xs, ∀ acc, (∀ b ∈ acc, P b) →
      ∀ acc', step x acc = .ok (ForInStep.yield acc') → ∀ b ∈ acc', P b)
    (hdone : ∀ x ∈ xs, ∀ acc, (∀ b ∈ acc, P b) →
      ∀ acc', step x acc = .ok (ForInStep.done acc') → ∀ b ∈ acc', P b)
    (acc0 : List β) (hacc0 : ∀ b ∈ acc0, P b) (res : List β)
    (h : forIn xs acc0 step = .ok res) : ∀ b ∈ res, P b := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hacc0
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hs : step hd acc0 with
    | error e => simp [hs] at h
    | ok st =>
      rw [hs] at h
      cases st with
      | done acc' =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact hdone hd (List.Mem.head _) acc0 hacc0 acc' hs
      | yield acc' =>
        exact ih (fun x hx => hstep x (List.Mem.tail _ hx))
          (fun x hx => hdone x (List.Mem.tail _ hx))
          acc' (hstep hd (List.Mem.head _) acc0 hacc0 acc' hs) h

private theorem forIn_except_pair_all {α β γ : Type} (xs : List α)
    (P : β → Prop) (Q : γ → Prop)
    (step : α → List β × List γ → Except String (ForInStep (List β × List γ)))
    (hstep : ∀ x ∈ xs, ∀ a b acc', step x (a, b) = .ok (.yield acc') →
      (∀ y ∈ a, P y) → (∀ z ∈ b, Q z) → (∀ y ∈ acc'.1, P y) ∧ (∀ z ∈ acc'.2, Q z))
    (hdone : ∀ x ∈ xs, ∀ a b acc', step x (a, b) = .ok (.done acc') →
      (∀ y ∈ a, P y) → (∀ z ∈ b, Q z) → (∀ y ∈ acc'.1, P y) ∧ (∀ z ∈ acc'.2, Q z))
    (a0 : List β) (b0 : List γ) (ha0 : ∀ y ∈ a0, P y) (hb0 : ∀ z ∈ b0, Q z)
    (res : List β × List γ)
    (h : forIn xs (a0, b0) step = .ok res) :
    (∀ y ∈ res.1, P y) ∧ (∀ z ∈ res.2, Q z) := by
  induction xs generalizing a0 b0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨ha0, hb0⟩
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hs : step hd (a0, b0) with
    | error e => simp [hs] at h
    | ok st =>
      rw [hs] at h
      cases st with
      | done acc' =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact hdone hd (List.Mem.head _) a0 b0 acc' hs ha0 hb0
      | yield acc' =>
        obtain ⟨ha1, hb1⟩ := hstep hd (List.Mem.head _) a0 b0 acc' hs ha0 hb0
        exact ih (fun x hx => hstep x (List.Mem.tail _ hx))
          (fun x hx => hdone x (List.Mem.tail _ hx)) acc'.1 acc'.2 ha1 hb1 h

private theorem findSome?_mem {α β : Type} (xs : List α) (f : α → Option β) (b : β)
    (h : xs.findSome? f = some b) : ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.findSome?] at h
    cases hhd : f hd with
    | some v =>
      rw [hhd] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hd, List.Mem.head _, hhd⟩
    | none =>
      rw [hhd] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.Mem.tail _ hx, hfx⟩

private theorem metaTy_resolvedTyWf {T : Type} [Target T] {prog : Program}
    (ht : TargetBasicWf T = true) (mk : PointerMetaKind)
    (hmk : match mk with | .VTablePointer tn => prog.traits.containsKey tn = true | _ => True)
    {r : ResolvedTy} :
    let metaTy : Ty := match mk with
      | .None => Poly.unitTy
      | .ElementCount => .Int (IntType.usizeTy T)
      | .VTablePointer vtId => .Ptr (.VTablePtr vtId)
    (do
      let some layout := Ty.layout? T metaTy | throw s!"cannot compute layout for {repr metaTy}"
      return { ty := metaTy, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r →
    ResolvedTyWf T prog r := by
  intro metaTy hr
  cases mk with
  | None => exact resolvedTyWf_unit ht hr
  | ElementCount =>
    have hvptr := (targetBasicWf_elim ht).2.2.2.1
    exact resolvedTyWf_int hvptr hr
  | VTablePointer vtId =>
    dsimp only at hmk
    have hpt : PtrType.checkWf T prog (.VTablePtr vtId) = .ok () := by
      unfold PtrType.checkWf ensureWfPure
      simp [hmk]
    exact resolvedTyWf_ptr ht hpt hr

private theorem resolveMetaKind?_step {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hBundle : BundlePolyTysWf T prog bundle) (fuel' : Nat)
    (ihMeta : ∀ env id mk, MonoEnvMetaWf T prog env →
      resolveMetaKind? T bundle env id fuel' = .ok mk →
      MetaKindWf prog mk)
    (ihTrait : ∀ env id tr, MonoEnvMetaWf T prog env →
      resolveTraitRef? T bundle env id fuel' = .ok tr →
      ResolvedTraitRefMetaWf T prog tr)
    (ihPoly : ∀ env id allowPo r, MonoEnvMetaWf T prog env →
      resolvePoly? T bundle env id allowPo fuel' = .ok r →
      ResolvedTyMetaWf T prog r)
    {env : MonoEnv} (henv : MonoEnvMetaWf T prog env) {id : PolyTyId} {mk : PointerMetaKind}
    (h : resolveMetaKind? T bundle env id (fuel' + 1) = .ok mk) :
    MetaKindWf prog mk := by
  have hunder : ∀ (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (inner : PolyTyId),
      (do
        match ← getPolyTy? bundle inner with
        | .TypeVar 0 vid =>
          match tArgs[vid]? with
          | some argId => resolveMetaKind? T bundle env argId fuel'
          | none => throw s!"missing type arg {vid} while resolving pointer metadata"
        | .Slice _ => return .ElementCount
        | .DynTrait tid _ _ _ _ => return .VTablePointer ⟨mkName tid⟩
        | _ =>
          let mut rTys : List ResolvedTy := []
          for t in tArgs do
            match resolvePoly? T bundle env t true fuel' with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              let mk0 ← resolveMetaKind? T bundle env t fuel'
              let lay : LayoutStrategy := match mk0 with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk0 with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              rTys := rTys ++ [({
                ty := Poly.unitTy
                pointee := {
                  layout := lay
                  inhabited := true
                  unsafe_cells := cells
                  freeze := true
                  unpin := true
                }
                isPointeeOnly := true
              } : ResolvedTy)]
          let mut mConsts : List Int := []
          for c in cArgs do
            mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rTraits : List ResolvedTraitRef := []
          for tr in trArgs do
            rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr fuel']
          resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel') = .ok mk →
      MetaKindWf prog mk := by
    intro tArgs cArgs trArgs inner hu
    cases hg : getPolyTy? bundle inner with
    | error e => simp [hg, bind, Except.bind] at hu
    | ok pinner =>
      have hp_mem := getPolyTy?_mem hg
      rw [hg] at hu
      dsimp only [bind, Except.bind] at hu
      have hgeneric : (do
          let mut rTys : List ResolvedTy := []
          for t in tArgs do
            match resolvePoly? T bundle env t true fuel' with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              let mk0 ← resolveMetaKind? T bundle env t fuel'
              let lay : LayoutStrategy := match mk0 with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk0 with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              rTys := rTys ++ [({
                ty := Poly.unitTy
                pointee := {
                  layout := lay
                  inhabited := true
                  unsafe_cells := cells
                  freeze := true
                  unpin := true
                }
                isPointeeOnly := true
              } : ResolvedTy)]
          let mut mConsts : List Int := []
          for c in cArgs do
            mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rTraits : List ResolvedTraitRef := []
          for tr in trArgs do
            rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr fuel']
          resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel') = .ok mk →
          MetaKindWf prog mk := by
        intro hgen
        obtain ⟨rTys, hforT, hrest1⟩ := except_bind_ok hgen
        obtain ⟨mConsts, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨rTraits, hforTr, hrec⟩ := except_bind_ok hrest2
        have hrTys_wf : ∀ r ∈ rTys, ResolvedTyMetaWf T prog r := by
          refine forIn_list_except_all tArgs (ResolvedTyMetaWf T prog) _ ?_ ?_ [] (fun _ h0 => by cases h0) rTys hforT
          · intro t _ acc hacc acc' hstep r hr
            dsimp only at hstep
            cases hpt : resolvePoly? T bundle env t true fuel' with
            | ok r1 =>
              simp only [hpt, pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep
              subst hstep
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with hr | rfl
              · exact hacc r hr
              · exact ihPoly env t true r henv hpt
            | error _ =>
              simp only [hpt] at hstep
              obtain ⟨mk0, hmk0, hstep_eq⟩ := except_bind_ok hstep
              simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep_eq
              subst hstep_eq
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with hr | rfl
              · exact hacc r hr
              · have hmk0' := ihMeta env t mk0 henv hmk0
                cases mk0 with
                | None => exact metaPlaceholder_wf hBundle.target_wf .None trivial
                | ElementCount => exact metaPlaceholder_wf hBundle.target_wf .ElementCount trivial
                | VTablePointer tn => exact metaPlaceholder_wf hBundle.target_wf (.VTablePointer tn) hmk0'
          · intro t _ acc _ acc' hstep
            dsimp only at hstep
            cases hpt : resolvePoly? T bundle env t true fuel' with
            | ok r1 => simp [hpt, pure, Except.pure] at hstep
            | error _ =>
              simp only [hpt] at hstep
              obtain ⟨_, _, hstep_eq⟩ := except_bind_ok hstep
              simp [pure, Except.pure] at hstep_eq
        have hrTraits_wf : ∀ tr ∈ rTraits, ResolvedTraitRefMetaWf T prog tr := by
          refine forIn_list_append_all trArgs _ (ResolvedTraitRefMetaWf T prog) ?_ [] (fun _ h0 => by cases h0) rTraits hforTr
          intro tr _ b hb
          exact ihTrait env tr b henv hb
        exact ihMeta { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner mk
          ⟨hrTys_wf, hrTraits_wf, fun _ h0 => by cases h0⟩ hrec
      cases pinner with
      | TypeVar d vid =>
        cases d with
        | zero =>
          split at hu
          · rename_i vid' heq
            cases heq
            split at hu
            · exact ihMeta env _ mk henv hu
            · simp [throw, throwThe, MonadExceptOf.throw] at hu
          · rename_i heq; cases heq
          · rename_i heq; cases heq
          · rename_i hne _ _; exact absurd rfl (hne vid)
        | succ _ => exact hgeneric hu
      | Slice _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at hu
        subst hu; trivial
      | DynTrait tid assocs isFreeze isUnpin _ =>
        dsimp only at hu
        simp only [pure, Except.pure, Except.ok.injEq] at hu
        subst hu
        exact hBundle.dyn_trait_wf tid assocs isFreeze isUnpin hp_mem
      | _ => exact hgeneric hu
  unfold resolveMetaKind? at h
  cases hg : getPolyTy? bundle id with
  | error e => simp [hg, bind, Except.bind] at h
  | ok pty =>
    have hp_mem := getPolyTy?_mem hg
    rw [hg] at h
    dsimp only [bind, Except.bind] at h
    cases pty with
    | Slice _ =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; trivial
    | DynTrait tid assocs isFreeze isUnpin _ =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hBundle.dyn_trait_wf tid assocs isFreeze isUnpin hp_mem
    | Pattern base _ => exact ihMeta env base mk henv h
    | TypeVar depth vid =>
      dsimp only [bind, Except.bind] at h
      cases hdz : (depth != 0) with
      | true => simp [hdz, throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at h
        cases hta : env.tyArgs[vid]? with
        | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
        | some r =>
          simp only [hta, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact pointeeInfo_metaKindWf (henv.1 r (List.mem_of_getElem? hta)).pointee_wf
    | TraitType trId assocId extraTys extraConsts extraTrs =>
      obtain ⟨rtr, htr, hrest⟩ := except_bind_ok h
      have htr_wf := ihTrait env trId rtr henv htr
      cases rtr with
      | Impl implId implTys implConsts implTrs =>
        dsimp only at hrest
        obtain ⟨timpl, _, hrest2⟩ := except_bind_ok hrest
        cases hf : timpl.types.find? (fun p => p.1 == assocId) with
        | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest2
        | some p =>
          rw [hf] at hrest2
          dsimp only at hrest2
          obtain ⟨rExtra, hforE, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨mExtraConsts, _, hrest4⟩ := except_bind_ok hrest3
          obtain ⟨rExtraTrs, hforTr, hrec⟩ := except_bind_ok hrest4
          have hrE_wf : ∀ r ∈ rExtra, ResolvedTyMetaWf T prog r := by
            refine forIn_list_append_all extraTys _ (ResolvedTyMetaWf T prog) ?_ [] (fun _ h0 => by cases h0) rExtra hforE
            intro t _ b hb
            exact ihPoly env t true b henv hb
          have hrTr_wf : ∀ tr ∈ rExtraTrs, ResolvedTraitRefMetaWf T prog tr := by
            refine forIn_list_append_all extraTrs _ (ResolvedTraitRefMetaWf T prog) ?_ [] (fun _ h0 => by cases h0) rExtraTrs hforTr
            intro tr _ b hb
            exact ihTrait env tr b henv hb
          simp only [ResolvedTraitRefMetaWf, ResolvedTraitRefAll] at htr_wf
          refine ihMeta { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts, traitArgs := implTrs ++ rExtraTrs } p.2 mk ⟨?_, ?_, fun _ h0 => by cases h0⟩ hrec
          · intro r hr
            simp only [List.mem_append] at hr
            rcases hr with hr | hr
            · exact htr_wf.1 r hr
            · exact hrE_wf r hr
          · intro tr hr
            simp only [List.mem_append] at hr
            rcases hr with hr | hr
            · exact htr_wf.2 tr hr
            · exact hrTr_wf tr hr
      | Builtin tid assocTypes _ =>
        dsimp only at hrest
        cases hf : assocTypes.find? (fun p => p.1 == assocId) with
        | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
        | some p =>
          simp only [hf, pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest
          simp only [ResolvedTraitRefMetaWf, ResolvedTraitRefAll] at htr_wf
          exact pointeeInfo_metaKindWf (htr_wf p (List.mem_of_find?_eq_some hf)).pointee_wf
      | Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
        dsimp only at hrest
        cases hf : lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
        | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
        | some r =>
          rw [hf] at hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest
          obtain ⟨p, hpmem, hpeq⟩ := lookupDynAssocWithArgs?_mem hf
          simp only [ResolvedTraitRefMetaWf, ResolvedTraitRefAll] at htr_wf
          exact pointeeInfo_metaKindWf (htr_wf.2 p hpmem r hpeq).pointee_wf
      | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
        simp [throw, throwThe, MonadExceptOf.throw] at hrest
    | Adt declId tArgs cArgs trArgs =>
      obtain ⟨adt, hadt, hrest⟩ := except_bind_ok h
      have hadt_mem := findAdt?_mem hadt
      cases hpm : adt.ptrMetadata with
      | some pm =>
        rw [hpm] at hrest
        cases pm with
        | None =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; trivial
        | Length =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; trivial
        | VTable tid =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest
          exact hBundle.adt_vtable_wf adt tid hadt_mem hpm
        | InheritFrom inner => exact hunder tArgs cArgs trArgs inner hrest
      | none =>
        rw [hpm] at hrest
        dsimp only at hrest
        cases hkind : adt.kind with
        | Alias inner =>
          rw [hkind] at hrest
          exact hunder tArgs cArgs trArgs inner hrest
        | Struct fields =>
          rw [hkind] at hrest; dsimp only at hrest
          cases hlast : fields.getLast? with
          | none =>
            simp only [hlast, pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest; trivial
          | some last =>
            rw [hlast] at hrest; exact hunder tArgs cArgs trArgs last hrest
        | Union _ =>
          rw [hkind] at hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; trivial
        | Enum _ =>
          rw [hkind] at hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; trivial
        | Opaque =>
          rw [hkind] at hrest
          cases huc : (adt.isUnsafeCell || adt.isUnsafePinned) with
          | false => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest
          | true =>
            rw [huc] at hrest
            cases hhd : tArgs.head? with
            | none => simp [hhd, throw, throwThe, MonadExceptOf.throw] at hrest
            | some inner => rw [hhd] at hrest; exact ihMeta env inner mk henv hrest
    | Int _ | Bool | Char | RawByte | Ref _ _ | Box _ _ | RawPtr _ | FnDef | FnPtr | Never | Array _ _ | PtrMetadata _ | DynMetadata _ | VTablePtr _ =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; trivial
    | Unsupported _ => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem assocDestructInfo_toResolvedTraitRef_all (P : ResolvedTy → Prop)
    (info : AssocDestructInfo) :
    ResolvedTraitRefAll P info.toResolvedTraitRef := by
  cases info <;> simp [AssocDestructInfo.toResolvedTraitRef, ResolvedTraitRefAll]

private theorem ite_bind_split {α : Type} {c : Bool} {a b : Except String α} {r : α}
    (h : (if c = true then a else b) = .ok r) :
    (c = true ∧ a = .ok r) ∨ (c = false ∧ b = .ok r) := by
  cases hc : c
  · simp [hc] at h; exact Or.inr ⟨rfl, h⟩
  · simp [hc] at h; exact Or.inl ⟨rfl, h⟩

private theorem ite_ok_mem {α : Type} {c : Bool} {a b r : α}
    (h : (if c = true then Except.ok a else Except.ok b : Except String α) = .ok r) :
    r = a ∨ r = b := by
  cases hc : c
  · simp [hc] at h; exact Or.inr h.symm
  · simp [hc] at h; exact Or.inl h.symm

private theorem dynAssocs_loop_all {T : Type} [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (fuel' : Nat) (P : ResolvedTy → Prop)
    (hPoly : ∀ id allowPo r, resolvePoly? T bundle env id allowPo fuel' = .ok r → P r)
    (polyAssocs : List (Nat × Nat × List Nat × Option PolyTyId))
    (acc0 : List (Nat × Nat × List Nat × Option ResolvedTy))
    (accD0 : List (Nat × Nat × List Nat × AssocDestructInfo))
    (hacc0 : ∀ p ∈ acc0, ∀ r, p.2.2.2 = some r → P r)
    (res : List (Nat × Nat × List Nat × Option ResolvedTy))
    (resD : List (Nat × Nat × List Nat × AssocDestructInfo))
    (h : (forIn polyAssocs (acc0, accD0) fun x s =>
      match x.2.2.2 with
      | some pty =>
        let rOpt : Option ResolvedTy :=
          match resolvePoly? T bundle env pty false fuel' with
          | .ok r => some r
          | .error _ =>
            match resolvePoly? T bundle env pty true fuel' with
            | .ok r => some r
            | .error _ => none
        let ad := resolvePolyTyAssocDestruct T bundle env pty rOpt fuel'
        pure (ForInStep.yield (s.1 ++ [(x.1, x.2.1, x.2.2.1, rOpt)], s.2 ++ [(x.1, x.2.1, x.2.2.1, ad)]))
      | none =>
        pure (ForInStep.yield (s.1 ++ [(x.1, x.2.1, x.2.2.1, none)], s.2 ++ [(x.1, x.2.1, x.2.2.1, .unknown)])) :
        Except String _) = .ok (res, resD)) :
    ∀ p ∈ res, ∀ r, p.2.2.2 = some r → P r := by
  induction polyAssocs generalizing acc0 accD0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hacc0
  | cons hd tl ih =>
    rcases hd with ⟨trTid, aid, sp, pty?⟩
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure] at h
    cases pty? with
    | none =>
      dsimp only at h
      refine ih (acc0 ++ [(trTid, aid, sp, none)]) (accD0 ++ [(trTid, aid, sp, .unknown)]) ?_ h
      intro p hp r hr
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hacc0 p hp r hr
      · cases hr
    | some pty =>
      dsimp only at h
      refine ih _ _ ?_ h
      intro p hp r hr
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hacc0 p hp r hr
      · dsimp only at hr
        cases h1 : resolvePoly? T bundle env pty false fuel' with
        | ok r1 =>
          simp only [h1, Option.some.injEq] at hr
          subst hr; exact hPoly pty false r1 h1
        | error _ =>
          cases h2 : resolvePoly? T bundle env pty true fuel' with
          | ok r2 =>
            simp only [h1, h2, Option.some.injEq] at hr
            subst hr; exact hPoly pty true r2 h2
          | error _ => simp [h1, h2] at hr

private theorem pointee_lookup_wf {T : Type} [Target T] (P : ResolvedTy → Prop)
    (bundle : PolyBundle) (tid baseTid : Nat) (assocTypes : List (Nat × ResolvedTy))
    {tr : ResolvedTraitRef}
    (hf : ((let isPointee := match bundle.traits.find? (fun (td : PolyTraitDecl) => td.id == baseTid) with
            | some td => td.langItem == some "PointeeTrait"
            | none => false
          do
            let mut resolved? : Option ResolvedTraitRef := none
            if isPointee then
              if let some (_, rMeta) := assocTypes.find? (fun (p : Nat × ResolvedTy) => p.1 == 0) then
                let wantKind? : Option PointeeSelfKind :=
                  if rMeta.ty == Poly.unitTy then some .unit
                  else if rMeta.ty == .Int (IntType.usizeTy T) then some .usize
                  else none
                if let some wantKind := wantKind? then
                  for cand in bundle.traitImpls do
                    if resolved?.isNone && !cand.isNegative && cand.traitId == tid &&
                       cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
                       cand.implTypeArgs.length == 1 && cand.pointeeSelfKind? == some wantKind then
                      resolved? := some (.Impl cand.id [] [] [])
            match resolved? with
            | some r => return r
            | none => return .Builtin tid) : Except String ResolvedTraitRef) = .ok tr) :
    ResolvedTraitRefAll P tr := by
  dsimp only at hf
  cases hip : (match bundle.traits.find? (fun (td : PolyTraitDecl) => td.id == baseTid) with
      | some td => td.langItem == some "PointeeTrait"
      | none => false) with
  | false =>
    rw [hip] at hf
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hf
    subst hf; simp [ResolvedTraitRefAll]
  | true =>
    rw [hip] at hf
    simp only [↓reduceIte] at hf
    cases hfa : assocTypes.find? (fun (p : Nat × ResolvedTy) => p.1 == 0) with
    | none =>
      rw [hfa] at hf
      simp only [pure, Except.pure, Except.ok.injEq] at hf
      subst hf; simp [ResolvedTraitRefAll]
    | some p0 =>
      rcases p0 with ⟨_, rMeta⟩
      rw [hfa] at hf
      dsimp only at hf
      cases hwk : (if rMeta.ty == Poly.unitTy then some PointeeSelfKind.unit
          else if rMeta.ty == .Int (IntType.usizeTy T) then some PointeeSelfKind.usize
          else none) with
      | none =>
        rw [hwk] at hf
        simp only [pure, Except.pure, Except.ok.injEq] at hf
        subst hf; simp [ResolvedTraitRefAll]
      | some wantKind =>
        rw [hwk] at hf
        obtain ⟨resolved?, hres?, hret⟩ := except_bind_ok hf
        cases resolved? with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hret
          subst hret; simp [ResolvedTraitRefAll]
        | some r =>
          simp only [pure, Except.pure, Except.ok.injEq] at hret
          subst hret
          refine forIn_array_except_option_impl_empty P bundle.traitImpls _ ?_ ?_ none (fun _ h0 => by cases h0) hres?
          · intro cand cur res hs
            split at hs
            · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hs
              exact Or.inr ⟨cand.id, hs.symm⟩
            · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hs
              exact Or.inl hs.symm
          · intro cand cur res hs
            split at hs <;> simp [pure, Except.pure] at hs

private theorem selfId_matchSelf_all {P : ResolvedTy → Prop} {bundle : PolyBundle} {tid : Nat}
    {x tr : ResolvedTraitRef}
    (hm : (match x with
      | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
      | tr@(.Impl implId _ _ _) =>
        match findTraitImpl? bundle implId with
        | .ok timpl => if timpl.traitId == tid then some tr else none
        | .error _ => none
      | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
      | _ => none) = some tr)
    (hx : ResolvedTraitRefAll P x) :
    ResolvedTraitRefAll P tr := by
  cases x with
  | Dyn dynTid _ _ _ _ _ _ _ _ =>
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact hx
    · cases hm
  | Impl implId _ _ _ =>
    dsimp only at hm
    cases hfi : findTraitImpl? bundle implId with
    | error _ => simp [hfi] at hm
    | ok _ =>
      simp only [hfi] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; exact hx
      · cases hm
  | Builtin _ _ _ =>
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact hx
    · cases hm
  | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => cases hm

private theorem resolveTraitRef?_step_gen {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hBundle : BundlePolyTysWf T prog bundle)
    (P : ResolvedTy → Prop)
    (hP_full : ∀ r, ResolvedTyWf T prog r → P r)
    (hP_to_meta : ∀ r, P r → ResolvedTyMetaWf T prog r)
    (hP_dyn : ∀ r, P r → ∀ p ∈ r.dynAssocs, ∀ v, p.2.2.2 = some v → P v.toResolvedTy)
    (fuel' : Nat)
    (ihMeta : ∀ env id mk, MonoEnvMetaWf T prog env →
      resolveMetaKind? T bundle env id fuel' = .ok mk →
      MetaKindWf prog mk)
    (ihTrait : ∀ env id tr, MonoEnvAll P env →
      resolveTraitRef? T bundle env id fuel' = .ok tr →
      ResolvedTraitRefAll P tr)
    (ihPoly : ∀ env id allowPo r, MonoEnvAll P env →
      resolvePoly? T bundle env id allowPo fuel' = .ok r →
      P r)
    {env : MonoEnv} (henv : MonoEnvAll P env) {id : TraitRefId} {tr : ResolvedTraitRef}
    (h : resolveTraitRef? T bundle env id (fuel' + 1) = .ok tr) :
    ResolvedTraitRefAll P tr := by
  unfold resolveTraitRef? at h
  cases hg : getTraitRefDef? bundle id with
  | error e => simp [hg, bind, Except.bind] at h
  | ok trd =>
    rw [hg] at h
    dsimp only [bind, Except.bind] at h
    cases trd with
    | TraitImpl implId _ tArgs cArgs trArgs =>
      obtain ⟨rTys, hforT, hrest1⟩ := except_bind_ok h
      obtain ⟨mConsts, _, hrest2⟩ := except_bind_ok hrest1
      obtain ⟨mTrs, hforTr, hret⟩ := except_bind_ok hrest2
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      simp only [ResolvedTraitRefAll]
      refine ⟨?_, ?_⟩
      · refine forIn_list_append_all tArgs _ P ?_ [] (fun _ h0 => by cases h0) rTys hforT
        intro t _ b hb; exact ihPoly env t true b henv hb
      · refine forIn_list_append_all trArgs _ (ResolvedTraitRefAll P) ?_ [] (fun _ h0 => by cases h0) mTrs hforTr
        intro tr0 _ b hb; exact ihTrait env tr0 b henv hb
    | Clause depth cid _ =>
      cases hdz : (depth != 0) with
      | true => simp [hdz, throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at h
        cases hta : env.traitArgs[cid]? with
        | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
        | some r =>
          simp only [hta, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact henv.2.1 r (List.mem_of_getElem? hta)
    | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
      cases hn : isNoop with
      | true =>
        simp only [hn, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [ResolvedTraitRefAll]
      | false =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
        have h0 : ResolvedTraitRefAll P (.Builtin tid (assocTypes.filterMap fun x =>
            match resolvePoly? T bundle env x.2 false fuel' with
            | .ok r => some (x.1, r)
            | .error _ =>
              match resolvePoly? T bundle env x.2 true fuel' with
              | .ok r => some (x.1, r)
              | .error _ => none) isCopyClone) := by
          simp only [ResolvedTraitRefAll]
          intro p hp
          obtain ⟨⟨aid, pty⟩, _, hfm⟩ := List.mem_filterMap.mp hp
          cases h1 : resolvePoly? T bundle env pty false fuel' with
          | ok r =>
            simp only [h1, Option.some.injEq] at hfm
            subst hfm; exact ihPoly env pty false r henv h1
          | error _ =>
            cases h2 : resolvePoly? T bundle env pty true fuel' with
            | ok r =>
              simp only [h1, h2, Option.some.injEq] at hfm
              subst hfm; exact ihPoly env pty true r henv h2
            | error _ => simp [h1, h2] at hfm
        cases hps : pointeeSelfTy? with
        | none =>
          simp only [hps, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact h0
        | some selfPolyTy =>
          simp only [hps] at h
          split at h
          · cases hmk : resolveMetaKind? T bundle env selfPolyTy fuel' with
            | error _ =>
              simp only [hmk, pure, Except.pure, Except.ok.injEq] at h
              subst h; exact h0
            | ok mk =>
              simp only [hmk] at h
              have hmk_wf := ihMeta env selfPolyTy mk (MonoEnvAll.mono hP_to_meta henv) hmk
              cases mk with
              | None =>
                split at h
                · rename_i r hsr
                  have hsr' : (do
                    let some layout := Poly.unitTy.layout? T
                      | throw s!"cannot compute layout for {repr Poly.unitTy}"
                    return { ty := Poly.unitTy, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r := hsr
                  have hwf0 := resolvedTyWf_unit (prog := prog) hBundle.target_wf hsr'
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  simp only [ResolvedTraitRefAll] at h0 ⊢
                  intro p hp
                  cases hp with
                  | head => exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
                  | tail _ htl => exact h0 p htl
                · simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h; exact h0
              | ElementCount =>
                split at h
                · rename_i r hsr
                  dsimp only at hsr
                  have hsr' : (do
                    let some layout := (Ty.Int (IntType.usizeTy T)).layout? T
                      | throw s!"cannot compute layout for {repr (Ty.Int (IntType.usizeTy T))}"
                    return { ty := Ty.Int (IntType.usizeTy T), pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r := hsr
                  have hwf0 := resolvedTyWf_int (prog := prog) (it := IntType.usizeTy T) (r := r)
                    (targetBasicWf_elim hBundle.target_wf).2.2.2.1 hsr'
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  simp only [ResolvedTraitRefAll] at h0 ⊢
                  intro p hp
                  cases hp with
                  | head => exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
                  | tail _ htl => exact h0 p htl
                · simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h; exact h0
              | VTablePointer _ =>
                split at h
                · rename_i r hsr
                  dsimp only at hsr
                  have hsr' : (do
                    let some layout := (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T
                      | throw s!"cannot compute layout for {repr (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)}"
                    return { ty := .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r := hsr
                  cases hlay : (Ty.Ptr (.Raw .None)).layout? T with
                  | none =>
                    have hlay' : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T = none := hlay
                    simp [hlay', throw, throwThe, MonadExceptOf.throw] at hsr'
                  | some lay =>
                    have hlay' : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T = some lay := hlay
                    simp only [hlay', pure, Except.pure, Except.ok.injEq] at hsr'
                    subst hsr'
                    have hsr_raw : (do
                      let some layout := (Ty.Ptr (.Raw .None)).layout? T
                        | throw s!"cannot compute layout for {repr (Ty.Ptr (.Raw .None))}"
                      return { ty := .Ptr (.Raw .None), pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) =
                        .ok { ty := .Ptr (.Raw .None), pointee := { layout := lay, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
                      simp [hlay, pure, Except.pure]
                    have hraw_wf := resolvedTyWf_ptr hBundle.target_wf (rfl : PtrType.checkWf T prog (.Raw .None) = .ok ()) hsr_raw
                    have hwf0 := resolvedTyWf_pattern (inh := true) hraw_wf
                      (rfl : checkPatternCompat (.Ptr (.Raw .None)) .PatternedPtrNonNull = .ok ())
                    simp only [pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    simp only [ResolvedTraitRefAll] at h0 ⊢
                    intro p hp
                    cases hp with
                    | head => exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
                    | tail _ htl => exact h0 p htl
                · simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h; exact h0
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h; exact h0
    | SelfId tid =>
      dsimp only at h
      cases hst : env.selfTraitRef? with
      | some selfTr =>
        rw [hst] at h
        dsimp only at h
        split at h
        · rename_i tr0 hm
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact selfId_matchSelf_all hm (henv.2.2 selfTr hst)
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; simp [ResolvedTraitRefAll]
      | none =>
        rw [hst] at h
        dsimp only at h
        split at h
        · rename_i tr0 hfs
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨trOrig, hmemOrig, hm⟩ := findSome?_mem env.traitArgs _ _ hfs
          exact selfId_matchSelf_all hm (henv.2.1 trOrig hmemOrig)
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; simp [ResolvedTraitRefAll]
    | Dyn tid tArgs cArgs =>
      obtain ⟨rTys, hforT, hrest1⟩ := except_bind_ok h
      obtain ⟨mConsts, _, hret⟩ := except_bind_ok hrest1
      have hrTys : ∀ r ∈ rTys, P r := by
        refine forIn_list_append_all tArgs _ P ?_ [] (fun _ h0 => by cases h0) rTys hforT
        intro t _ b hb; exact ihPoly env t true b henv hb
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      cases hr0 : rTys[0]? with
      | none =>
        simp only [ResolvedTraitRefAll]
        exact ⟨hrTys, fun _ hp => by cases hp⟩
      | some r0 =>
        simp only [ResolvedTraitRefAll]
        refine ⟨hrTys, ?_⟩
        intro p hp r hr
        simp only [List.mem_map] at hp
        obtain ⟨q, hqmem, rfl⟩ := hp
        cases hqv : q.2.2.2 with
        | none => simp [hqv] at hr
        | some v =>
          simp only [hqv, Option.map_some, Option.some.injEq] at hr
          subst hr
          exact hP_dyn r0 (hrTys r0 (List.mem_of_getElem? hr0)) q hqmem v hqv
    | ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs _ =>
      obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok h
      have hbase_wf := ihTrait env baseId baseTr henv hbase
      cases baseTr with
      | Impl implId implTys implConsts implTrs =>
        dsimp only at hrest
        obtain ⟨timpl, _, hrest2⟩ := except_bind_ok hrest
        obtain ⟨rExtra, hforE, hrest3⟩ := except_bind_ok hrest2
        obtain ⟨mExtraConsts, _, hrest4⟩ := except_bind_ok hrest3
        obtain ⟨rExtraTrs, hforTr, hrest5⟩ := except_bind_ok hrest4
        cases hf : timpl.typeClauses.find? (fun p => p.1 == assocId) with
        | none =>
          rw [hf] at hrest5
          simp [throw, throwThe, MonadExceptOf.throw] at hrest5
        | some p =>
          rcases p with ⟨_, clauses⟩
          rw [hf] at hrest5
          dsimp only at hrest5
          cases hc : clauses[cid]? with
          | none =>
            rw [hc] at hrest5
            simp [throw, throwThe, MonadExceptOf.throw] at hrest5
          | some clauseId =>
            rw [hc] at hrest5
            have hrE_P : ∀ r ∈ rExtra, P r := by
              refine forIn_list_append_all extraTys _ P ?_ [] (fun _ h0 => by cases h0) rExtra hforE
              intro t _ b hb
              exact ihPoly env t true b henv hb
            have hrTr_P : ∀ tr ∈ rExtraTrs, ResolvedTraitRefAll P tr := by
              refine forIn_list_append_all extraTrs _ (ResolvedTraitRefAll P) ?_ [] (fun _ h0 => by cases h0) rExtraTrs hforTr
              intro tr _ b hb
              exact ihTrait env tr b henv hb
            simp only [ResolvedTraitRefAll] at hbase_wf
            refine ihTrait { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts, traitArgs := implTrs ++ rExtraTrs }
              clauseId tr ⟨?_, ?_, fun _ h0 => by cases h0⟩ hrest5
            · intro r hr
              simp only [List.mem_append] at hr
              rcases hr with hr | hr
              · exact hbase_wf.1 r hr
              · exact hrE_P r hr
            · intro tr hr
              simp only [List.mem_append] at hr
              rcases hr with hr | hr
              · exact hbase_wf.2 tr hr
              · exact hrTr_P tr hr
      | Builtin _ _ _ | NoopDestruct | UnknownDestruct =>
        simp only [pure, Except.pure, Except.ok.injEq] at hrest
        subst hrest; simp [ResolvedTraitRefAll]
      | UnsupportedDynAssocBound _ =>
        dsimp only at hrest
        split at hrest
        · simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        · split at hrest <;>
            (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [ResolvedTraitRefAll])
      | Dyn baseTid _ _ dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynValKeys baseNonSelfArgKey? =>
        dsimp only at hrest
        split at hrest
        · simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        · split at hrest
          · cases hst : traitTypeArgs[0]? with
            | none =>
              simp only [hst] at hrest
              cases hld : lookupDynAssocDestructWithArgs? dynAssocDestructs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
              | some info =>
                rw [hld] at hrest
                simp only [pure, Except.pure, Except.ok.injEq] at hrest
                subst hrest; exact assocDestructInfo_toResolvedTraitRef_all P info
              | none =>
                rw [hld] at hrest
                cases hla : lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
                | none =>
                  rw [hla] at hrest
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll]
                | some r =>
                  rw [hla] at hrest
                  obtain ⟨p, hpmem, hpeq⟩ := lookupDynAssocWithArgs?_mem hla
                  simp only [ResolvedTraitRefAll] at hbase_wf
                  have hrP : P r := hbase_wf.2 p hpmem r hpeq
                  cases hty : r.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                  case TraitObject => subst hrest; simp only [ResolvedTraitRefAll]; exact ⟨fun x hx => by simp at hx; subst hx; exact hrP, fun _ hx => by cases hx⟩
                  all_goals (subst hrest; simp [ResolvedTraitRefAll])
            | some sp =>
              simp only [hst] at hrest
              cases hrp : resolvePoly? T bundle env sp true fuel' with
              | error _ =>
                simp only [hrp, pure, Except.pure, Except.ok.injEq] at hrest
                subst hrest; exact assocDestructInfo_toResolvedTraitRef_all P _
              | ok rSelf =>
                simp only [hrp] at hrest
                have hrSelf : P rSelf := ihPoly env sp true rSelf henv hrp
                cases hty : rSelf.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                case TraitObject => subst hrest; simp only [ResolvedTraitRefAll]; exact ⟨fun x hx => by simp at hx; subst hx; exact hrSelf, fun _ hx => by cases hx⟩
                all_goals (subst hrest; exact assocDestructInfo_toResolvedTraitRef_all P _)
          · cases hst : traitTypeArgs[0]? with
            | none =>
              simp only [hst] at hrest
              cases hla : lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
              | none =>
                rw [hla] at hrest
                simp only [pure, Except.pure, Except.ok.injEq] at hrest
                subst hrest; simp [ResolvedTraitRefAll]
              | some r =>
                rw [hla] at hrest
                obtain ⟨p, hpmem, hpeq⟩ := lookupDynAssocWithArgs?_mem hla
                simp only [ResolvedTraitRefAll] at hbase_wf
                have hrP : P r := hbase_wf.2 p hpmem r hpeq
                cases hty : r.ty <;> simp only [hty] at hrest
                case TraitObject =>
                  split at hrest
                  · simp at hrest
                  · rename_i supTys hforS
                    split at hrest
                    · simp at hrest
                    · rename_i supConsts hforC
                      simp only [pure, Except.pure, Except.ok.injEq] at hrest
                      subst hrest
                      simp only [ResolvedTraitRefAll]
                      refine ⟨?_, ?_⟩
                      · refine forIn_list_append_all (traitTypeArgs.drop 1) _ P ?_ [r]
                          (fun x hx => by simp at hx; subst hx; exact hrP) supTys hforS
                        intro t _ b hb; exact ihPoly env t true b henv hb
                      · intro p hp r' hr'
                        simp only [List.mem_map] at hp
                        obtain ⟨q, hqmem, rfl⟩ := hp
                        cases hqv : q.2.2.2 with
                        | none => simp [hqv] at hr'
                        | some v =>
                          simp only [hqv, Option.map_some, Option.some.injEq] at hr'
                          subst hr'
                          exact hP_dyn r hrP q hqmem v hqv
                all_goals (
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll])
            | some sp =>
              simp only [hst] at hrest
              cases hrp : resolvePoly? T bundle env sp true fuel' with
              | error _ =>
                simp only [hrp, pure, Except.pure, Except.ok.injEq] at hrest
                subst hrest; simp [ResolvedTraitRefAll]
              | ok rSelf =>
                simp only [hrp] at hrest
                have hrSelf : P rSelf := ihPoly env sp true rSelf henv hrp
                cases hty : rSelf.ty <;> simp only [hty] at hrest
                case TraitObject =>
                  split at hrest
                  · simp at hrest
                  · rename_i supTys hforS
                    split at hrest
                    · simp at hrest
                    · rename_i supConsts hforC
                      have hsupTys : ∀ r ∈ supTys, P r := by
                        refine forIn_list_append_all (traitTypeArgs.drop 1) _ P ?_ [rSelf]
                          (fun x hx => by simp at hx; subst hx; exact hrSelf) supTys hforS
                        intro t _ b hb; exact ihPoly env t true b henv hb
                      simp only [pure, Except.pure, Except.ok.injEq] at hrest
                      subst hrest
                      simp only [ResolvedTraitRefAll]
                      refine ⟨hsupTys, ?_⟩
                      intro p hp r' hr'
                      simp only [List.mem_map] at hp
                      obtain ⟨q, hqmem, rfl⟩ := hp
                      cases hqv : q.2.2.2 with
                      | none => simp [hqv] at hr'
                      | some v =>
                        simp only [hqv, Option.map_some, Option.some.injEq] at hr'
                        subst hr'
                        exact hP_dyn rSelf hrSelf q hqmem v hqv
                all_goals (
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll])
    | ParentClause baseId cid tid pTypeArgs _ =>
      obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok h
      have hbase_wf := ihTrait env baseId baseTr henv hbase
      cases baseTr with
      | Impl implId implTys implConsts implTrs =>
        dsimp only at hrest
        obtain ⟨timpl, _, hrest2⟩ := except_bind_ok hrest
        cases hp : timpl.impliedTraitRefs[cid]? with
        | some parentId =>
          rw [hp] at hrest2
          simp only [ResolvedTraitRefAll] at hbase_wf
          exact ihTrait { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
            parentId tr ⟨hbase_wf.1, hbase_wf.2, fun _ h0 => by cases h0⟩ hrest2
        | none =>
          rw [hp] at hrest2
          simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      | Builtin baseTid assocTypes _ =>
        dsimp only at hrest
        obtain ⟨baseDef, _, hrest1⟩ := except_bind_ok hrest
        cases baseDef with
        | BuiltinOrAuto _ _ parents _ _ _ =>
          dsimp only [pure, Except.pure] at hrest1
          cases hpar : parents[cid]? with
          | some parentId =>
            rw [hpar] at hrest1
            exact ihTrait env parentId tr henv hrest1
          | none =>
            rw [hpar] at hrest1
            exact pointee_lookup_wf P bundle tid baseTid assocTypes hrest1
        | TraitImpl _ _ _ _ _ | Clause _ _ _ | ParentClause _ _ _ _ _ | SelfId _ | ItemClause _ _ _ _ _ _ _ _ _ | Dyn _ _ _ | Unsupported _ =>
          dsimp only [pure, Except.pure] at hrest1
          exact pointee_lookup_wf P bundle tid baseTid assocTypes hrest1
      | Dyn _ dynTys dynConsts dynAssocs _ _ _ _ _ =>
        dsimp only at hrest
        split at hrest
        · simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        · split at hrest
          · cases hst : pTypeArgs[0]? with
            | none =>
              simp only [hst, pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest
              simp only [ResolvedTraitRefAll] at hbase_wf ⊢
              exact hbase_wf
            | some sp =>
              simp only [hst] at hrest
              cases hrp : resolvePoly? T bundle env sp true fuel' with
              | error _ =>
                simp only [hrp] at hrest
                split at hrest
                · rcases ite_ok_mem hrest with rfl | rfl
                  · simp only [ResolvedTraitRefAll] at hbase_wf ⊢; exact hbase_wf
                  · simp [ResolvedTraitRefAll]
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; exact assocDestructInfo_toResolvedTraitRef_all P _
              | ok rSelf =>
                simp only [hrp] at hrest
                have hrSelf : P rSelf := ihPoly env sp true rSelf henv hrp
                cases hty : rSelf.ty <;> simp only [hty] at hrest
                case TraitObject =>
                  rcases ite_ok_mem hrest with rfl | rfl
                  · simp only [ResolvedTraitRefAll] at hbase_wf ⊢
                    refine ⟨fun r hr => ?_, hbase_wf.2⟩
                    simp only [List.mem_singleton] at hr
                    subst hr
                    cases hd0 : dynTys[0]? with
                    | none => exact hrSelf
                    | some d0 => exact hbase_wf.1 d0 (List.mem_of_getElem? hd0)
                  · simp only [ResolvedTraitRefAll]
                    exact ⟨fun r hr => by simp at hr; subst hr; exact hrSelf, fun _ hx => by cases hx⟩
                all_goals (
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; exact assocDestructInfo_toResolvedTraitRef_all P _)
          · cases hst : pTypeArgs[0]? with
            | none =>
              simp only [hst, pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest
              simp only [ResolvedTraitRefAll] at hbase_wf ⊢
              exact hbase_wf
            | some sp =>
              simp only [hst] at hrest
              cases hrp : resolvePoly? T bundle env sp true fuel' with
              | error _ =>
                simp only [hrp] at hrest
                split at hrest
                · rcases ite_ok_mem hrest with rfl | rfl
                  · simp only [ResolvedTraitRefAll] at hbase_wf ⊢; exact hbase_wf
                  · simp [ResolvedTraitRefAll]
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll]
              | ok rSelf =>
                simp only [hrp] at hrest
                have hrSelf : P rSelf := ihPoly env sp true rSelf henv hrp
                cases hty : rSelf.ty <;> simp only [hty] at hrest
                case TraitObject =>
                  simp only [ResolvedTraitRefAll] at hbase_wf
                  have hselfEntry : ∀ (c : Bool), P (if c = true then dynTys[0]?.getD rSelf else rSelf) := by
                    intro c
                    split
                    · cases hd0 : dynTys[0]? with
                      | none => exact hrSelf
                      | some d0 => exact hbase_wf.1 d0 (List.mem_of_getElem? hd0)
                    · exact hrSelf
                  split at hrest
                  · simp at hrest
                  · rename_i supTys hforS
                    split at hrest
                    · simp at hrest
                    · rename_i supConsts hforC
                      have hsupTys : ∀ r ∈ supTys, P r := by
                        refine forIn_list_append_all (pTypeArgs.drop 1) _ P ?_
                          [if _ = true then dynTys[0]?.getD rSelf else rSelf]
                          (fun x hx => by simp at hx; subst hx; exact hselfEntry _) supTys hforS
                        intro t _ b hb; exact ihPoly env t true b henv hb
                      rcases ite_ok_mem hrest with rfl | rfl
                      · simp only [ResolvedTraitRefAll]
                        exact ⟨hsupTys, hbase_wf.2⟩
                      · simp only [ResolvedTraitRefAll]
                        refine ⟨hsupTys, ?_⟩
                        intro p hp r' hr'
                        simp only [List.mem_map] at hp
                        obtain ⟨q, hqmem, rfl⟩ := hp
                        cases hqv : q.2.2.2 with
                        | none => simp [hqv] at hr'
                        | some v =>
                          simp only [hqv, Option.map_some, Option.some.injEq] at hr'
                          subst hr'
                          exact hP_dyn rSelf hrSelf q hqmem v hqv
                all_goals (
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll])
      | NoopDestruct | UnknownDestruct =>
        simp only [pure, Except.pure, Except.ok.injEq] at hrest
        subst hrest; simp [ResolvedTraitRefAll]
      | UnsupportedDynAssocBound _ =>
        dsimp only at hrest
        split at hrest
        · simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        · split at hrest <;>
            (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [ResolvedTraitRefAll])
    | Unsupported _ => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem except_bind2_pure_ok {ε α β γ : Type} {x : Except ε α} {y : α → Except ε β}
    {f : α → β → γ} {r : γ}
    (h : (do let a ← x; let b ← y a; pure (f a b)) = .ok r) :
    ∃ a b, x = .ok a ∧ y a = .ok b ∧ r = f a b := by
  obtain ⟨a, ha, h1⟩ := except_bind_ok h
  obtain ⟨b, hb, h2⟩ := except_bind_ok h1
  exact ⟨a, b, ha, hb, (Except.ok.inj h2).symm⟩

private theorem except_bind_throw_ne_ok {ε α β : Type} {x : Except ε α} {msg : ε} {r : β}
    (h : (do let _ ← x; throw msg : Except ε β) = .ok r) : False := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h

private theorem except_match_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (match x with | Except.error e => Except.error e | Except.ok a => f a) = Except.ok b) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases hx : x with
  | error e => simp only [hx] at h; cases h
  | ok a => simp only [hx] at h; exact ⟨a, rfl, h⟩

private theorem forIn_list_except_ok_yield {ε α β : Type} (xs : List α) (init : β) (f : α → β → β) :
    (forIn xs init (fun x acc => Except.ok (ForInStep.yield (f x acc))) : Except ε β) =
    .ok (xs.foldl (fun acc x => f x acc) init) := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil, pure, Except.pure, List.foldl_nil]
  | cons x xs ih =>
    simp only [List.forIn_cons, bind, Except.bind, List.foldl_cons]
    exact ih (f x init)

private theorem forIn_append_eq_mapM {α β : Type} (xs : List α) (f : α → Except String β) :
    ∀ (init ys : List β),
      forIn xs init (fun x acc => do
        let v ← f x
        pure (ForInStep.yield (acc ++ [v]))) = .ok ys →
      ∃ zs : List β, xs.mapM f = .ok zs ∧ ys = init ++ zs := by
  induction xs with
  | nil =>
    intro init ys h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], rfl, by simpa using h.symm⟩
  | cons x xs ih =>
    intro init ys h
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hv : f x with
    | error err => simp only [hv] at h; cases h
    | ok v =>
      simp only [hv, pure, Except.pure] at h
      obtain ⟨zs, hzs, hy⟩ := ih (init ++ [v]) ys h
      refine ⟨v :: zs, ?_, by simpa [List.append_assoc] using hy⟩
      simp only [List.mapM_cons, bind, Except.bind, hv, hzs, pure, Except.pure]

private theorem forIn_nil_append_eq_mapM {α β : Type} {xs : List α} {f : α → Except String β}
    {ys : List β}
    (h : forIn xs ([] : List β) (fun x acc => do
      let v ← f x
      pure (ForInStep.yield (acc ++ [v]))) = .ok ys) :
    xs.mapM f = .ok ys := by
  obtain ⟨zs, hmap, rfl⟩ := forIn_append_eq_mapM xs f [] ys h
  exact hmap

private theorem list_mapM_except_length {α β : Type} {xs : List α} {f : α → Except String β}
    {ys : List β} (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Except.bind] at h
    obtain ⟨v, _, hrest⟩ := except_bind_ok h
    obtain ⟨vs, hvs, hy⟩ := except_bind_ok hrest
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    simp [ih hvs]

private theorem forIn_step_ok_to_plain {α β : Type}
    (xs : List α) (f : α → Except String β)
    (body : α → List β → Except String (ForInStep (List β)))
    (hOk : ∀ x acc r, f x = .ok r → body x acc = .ok (ForInStep.yield (acc ++ [r])))
    (hErr : ∀ x acc e st, f x = .error e → body x acc ≠ .ok st)
    (acc res : List β)
    (h : forIn xs acc body = .ok res) :
    forIn xs acc (fun x s => do let r ← f x; pure (ForInStep.yield (s ++ [r]))) = .ok res := by
  induction xs generalizing acc with
  | nil => simpa using h
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h ⊢
    cases hf : f hd with
    | ok r =>
      rw [hOk hd acc r hf] at h
      dsimp only [pure, Except.pure] at h ⊢
      exact ih _ h
    | error e =>
      cases hbd : body hd acc with
      | error err => rw [hbd] at h; cases h
      | ok st => exact absurd hbd (hErr hd acc e st hf)

private theorem resolvePoly?_adt_entry_some_ok {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {id declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {allowPo needSelfTrees needNicheTree : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hres : resolvePoly? T bundle env id allowPo (fuel + 1) needSelfTrees needNicheTree = .ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (entry : OracleEntry) (pi : PointeeInfo) (po : PointeeOnlyTree) (nt : ReprCNicheTree),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (p : PolyTyId × Nat) __s => do
          let r1 ← resolvePoly? T bundle env p.1
            (allowPo || !adtUsesTypeVarByValue bundle adt p.2) fuel
            (needSelfTrees && bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true
          pure (ForInStep.yield (__s ++ [r1]))) = .ok rTys ∧
      (forIn cArgs ([] : List Int) fun c __s => do
          let v ← resolveConstInt? T bundle env c fuel
          pure (ForInStep.yield (__s ++ [v]))) = .ok mConsts ∧
      (forIn trArgs ([] : List ResolvedTraitRef) fun trId __s => do
          let rTr ← resolveTraitRef? T bundle env trId fuel
          pure (ForInStep.yield (__s ++ [rTr]))) = .ok rTraits ∧
      bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
          (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
          (normDynAssocs (rTys.map (·.dynAssocs)))
          (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
          (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
          (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = some entry ∧
      entry.pointeeInfo = some pi ∧
      (allowPo = false → entry.pointeeOnly = false) ∧
      r = { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly,
            nicheTree := nt,
            isCycleStub := entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub),
            poTree := po,
            nominalKey := .adt declId (rTys.map (·.nominalKey)) mConsts,
            rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?,
            rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin? } := by
  unfold resolvePoly? at hres
  rw [hget] at hres
  dsimp only [bind, Except.bind] at hres
  obtain ⟨adt', hadt', hrest1⟩ := except_bind_ok hres
  have hadtEq : adt' = adt := by
    rw [hadt] at hadt'
    exact (Except.ok.inj hadt').symm
  subst hadtEq
  obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
  have hforT' : (forIn tArgs.zipIdx [] fun (p : PolyTyId × Nat) __s => do
        let r1 ← resolvePoly? T bundle env p.1
          (allowPo || !adtUsesTypeVarByValue bundle adt' p.2) fuel
          (needSelfTrees && bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt' p.2 (includeZeroArray := true)) true
        pure (ForInStep.yield (__s ++ [r1]))) = .ok rTys := by
    refine forIn_step_ok_to_plain tArgs.zipIdx _ _ ?_ ?_ [] rTys hforT
    · intro p acc r1 hr1; rw [hr1]; rfl
    · intro p acc e st he hbd; rw [he] at hbd; dsimp only at hbd
      split at hbd
      · split at hbd <;> cases hbd
      · cases hbd
  obtain ⟨mConsts, hforC, hrest3⟩ := except_bind_ok hrest2
  obtain ⟨rTraits, hforTr, hrest4⟩ := except_bind_ok hrest3
  cases hk : adt'.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Union _ | Opaque =>
    rw [hk] at hrest4
    dsimp only at hrest4
    cases hlook : bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      rw [hlook] at hrest4
      dsimp only at hrest4
      replace hrest4 := except_ite_throw_ok hrest4
      obtain ⟨_, _, hseq⟩ := except_bind_ok hrest4
      try obtain ⟨_, _, hseq⟩ := except_bind_ok hseq
      simp only [throw, throwThe, MonadExceptOf.throw] at hseq
      try dsimp only [bind, Except.bind] at hseq
      exact False.elim (option_match_some_error _ _ _ hseq)
    | some entry =>
      rw [hlook] at hrest4
      dsimp only at hrest4
      cases hcond : (entry.pointeeOnly && !allowPo) with
      | true =>
        simp only [hcond, ite_true] at hrest4
        change Except.error _ = Except.ok r at hrest4; cases hrest4
      | false =>
        simp only [hcond, Bool.false_eq_true, ite_false] at hrest4
        cases hpi : entry.pointeeInfo with
        | none =>
          rw [hpi] at hrest4; dsimp only at hrest4
          change Except.error _ = Except.ok r at hrest4; cases hrest4
        | some pi =>
          rw [hpi] at hrest4
          simp only [pure, Except.pure, forIn_list_except_ok_yield] at hrest4
          have hpo_f : allowPo = false → entry.pointeeOnly = false := by
            intro ha; subst ha; simpa using hcond
          have ⟨po, nt, hr_eq⟩ : ∃ (po : PointeeOnlyTree) (nt : ReprCNicheTree),
              r = { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly,
                    nicheTree := nt,
                    isCycleStub := entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub),
                    poTree := po,
                    nominalKey := .adt declId (rTys.map (·.nominalKey)) mConsts,
                    rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?,
                    rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin? } := by
            cases hnst : needSelfTrees <;>
              simp only [hnst, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hrest4
            · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
            · cases hpo2 : entry.pointeeOnly <;>
                simp only [hpo2, Bool.false_eq_true, ite_true, ite_false] at hrest4
              · cases hpoCond : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                    (rTys.zipIdx).any fun (r, idx) =>
                      adtUsesTypeVarByValue bundle adt' idx (includeZeroArray := true) &&
                      (r.isPointeeOnly || r.poTree != PointeeOnlyTree.plain)) <;>
                  simp only [hpoCond, Bool.false_eq_true, ite_true, ite_false] at hrest4
                · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
                · split at hrest4
                  · cases hhd : rTys.head? <;> simp only [hhd] at hrest4 <;>
                      (simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩)
                  · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
              · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
          exact ⟨rTys, mConsts, rTraits, entry, pi, po, nt, hforT', hforC, hforTr, hlook, hpi, hpo_f, hr_eq⟩
  | Enum variants =>
    rw [hk] at hrest4
    dsimp only at hrest4
    cases hlook : bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      rw [hlook] at hrest4
      dsimp only at hrest4
      replace hrest4 := except_ite_throw_ok hrest4
      obtain ⟨_, _, hseq⟩ := except_bind_ok hrest4
      try obtain ⟨_, _, hseq⟩ := except_bind_ok hseq
      simp only [throw, throwThe, MonadExceptOf.throw] at hseq
      try dsimp only [bind, Except.bind] at hseq
      exact False.elim (option_match_some_error _ _ _ hseq)
    | some entry =>
      rw [hlook] at hrest4
      dsimp only at hrest4
      cases hcond : (entry.pointeeOnly && !allowPo) with
      | true =>
        simp only [hcond, ite_true] at hrest4
        change Except.error _ = Except.ok r at hrest4; cases hrest4
      | false =>
        simp only [hcond, Bool.false_eq_true, ite_false] at hrest4
        cases hpi : entry.pointeeInfo with
        | none =>
          rw [hpi] at hrest4; dsimp only at hrest4
          change Except.error _ = Except.ok r at hrest4; cases hrest4
        | some pi =>
          rw [hpi] at hrest4
          simp only [pure, Except.pure, forIn_list_except_ok_yield] at hrest4
          have hpo_f : allowPo = false → entry.pointeeOnly = false := by
            intro ha; subst ha; simpa using hcond
          have ⟨po, nt, hr_eq⟩ : ∃ (po : PointeeOnlyTree) (nt : ReprCNicheTree),
              r = { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly,
                    nicheTree := nt,
                    isCycleStub := entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub),
                    poTree := po,
                    nominalKey := .adt declId (rTys.map (·.nominalKey)) mConsts,
                    rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?,
                    rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin? } := by
            cases hnst : needSelfTrees <;>
              simp only [hnst, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hrest4
            · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
            · cases hpo2 : entry.pointeeOnly <;>
                simp only [hpo2, Bool.false_eq_true, ite_true, ite_false] at hrest4
              · cases hpoCond : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                    (rTys.zipIdx).any fun (r, idx) =>
                      adtUsesTypeVarByValue bundle adt' idx (includeZeroArray := true) &&
                      (r.isPointeeOnly || r.poTree != PointeeOnlyTree.plain)) <;>
                  simp only [hpoCond, Bool.false_eq_true, ite_true, ite_false] at hrest4
                · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
                · have heqOp : (PolyAdtKind.Enum variants == PolyAdtKind.Opaque) = false := rfl
                  simp only [heqOp, Bool.and_false, Bool.false_eq_true, ite_false] at hrest4
                  simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
              · simp only [Except.ok.injEq] at hrest4; exact ⟨_, _, hrest4.symm⟩
          exact ⟨rTys, mConsts, rTraits, entry, pi, po, nt, hforT', hforC, hforTr, hlook, hpi, hpo_f, hr_eq⟩

private theorem resolvePoly?_needNicheTree_irrel {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (allowPo needSelfTrees nt1 nt2 : Bool)
      (r1 : ResolvedTy),
      resolvePoly? T bundle env id allowPo fuel needSelfTrees nt1 = .ok r1 →
      ∃ r2, resolvePoly? T bundle env id allowPo fuel needSelfTrees nt2 = .ok r2 ∧
        r2.ty = r1.ty ∧ r2.pointee = r1.pointee ∧ r2.isPointeeOnly = r1.isPointeeOnly ∧
        r2.isCycleStub = r1.isCycleStub ∧ r2.poTree = r1.poTree ∧
        r2.dynAssocs = r1.dynAssocs ∧ r2.dynAssocDestructs = r1.dynAssocDestructs := by
  intro fuel
  induction fuel with
  | zero =>
    intro env id allowPo needSelfTrees nt1 nt2 r1 h
    simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    intro env id allowPo needSelfTrees nt1 nt2 r1 h
    unfold resolvePoly? at h ⊢
    cases hg : getPolyTy? bundle id with
    | error e => simp [hg, bind, Except.bind] at h
    | ok pty =>
      rw [hg] at h
      dsimp only [bind, Except.bind] at h ⊢
      cases pty with
      | Int _ | Bool | Char | RawByte | Ref _ _ | Box _ _ | RawPtr _ | FnDef | FnPtr | Never
      | Slice _ | DynTrait _ _ _ _ _ | PtrMetadata _ | DynMetadata _ | VTablePtr _ =>
        exact ⟨r1, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Array elem count =>
        dsimp only at h ⊢
        obtain ⟨mCount, hc, hrest1⟩ := except_bind_ok h
        rw [hc]; dsimp only
        split at hrest1
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        · rename_i hnotlt
          simp only [hnotlt, ↓reduceIte]
          obtain ⟨rElem1, helem1, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨rElem2, helem2, hty, hpt, hpo, hcs, hpot, hda, hdd⟩ :=
            ih env elem (allowPo || mCount == 0) needSelfTrees nt1 nt2 rElem1 helem1
          rw [helem2]; dsimp only
          rw [hty, hpt, hpo, hcs, hpot]
          cases hlay : (Ty.Array rElem1.ty mCount).layout? T with
          | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some lay =>
            rw [hlay] at hrest2
            cases lay with
            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | Sized arrSz arrAl =>
              dsimp only at hrest2 ⊢
              split at hrest2
              · simp [throw, throwThe, MonadExceptOf.throw] at hrest2
              · rename_i hvsz
                simp only [hvsz, Bool.false_eq_true, ↓reduceIte]
                cases hpl : rElem1.pointee.layout <;> rw [hpl] at hrest2
                · cases huc : rElem1.pointee.unsafe_cells <;> rw [huc] at hrest2
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest2
                    subst hrest2
                    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  all_goals simp [throw, throwThe, MonadExceptOf.throw] at hrest2
                all_goals simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      | Adt declId tArgs cArgs trArgs =>
        dsimp only at h ⊢
        obtain ⟨adt, hadt, hrest1⟩ := except_bind_ok h
        obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨mConsts, hforC, hrest3⟩ := except_bind_ok hrest2
        obtain ⟨rTraits, hforTr, hrest4⟩ := except_bind_ok hrest3
        rw [hadt]; dsimp only
        rw [hforT]; dsimp only
        rw [hforC]; dsimp only
        rw [hforTr]; dsimp only
        cases hk : adt.kind with
        | Alias inner =>
          rw [hk] at hrest4; dsimp only at hrest4 ⊢
          exact ih { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner allowPo needSelfTrees nt1 nt2 r1 hrest4
        | Struct _ | Union _ | Enum _ | Opaque =>
          rw [hk] at hrest4; dsimp only at hrest4 ⊢
          cases hlook : bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
              (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
              (normDynAssocs (rTys.map (·.dynAssocs)))
              (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
              (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
              (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
          | none =>
            rw [hlook] at hrest4
            dsimp only at hrest4
            replace hrest4 := except_ite_throw_ok hrest4
            obtain ⟨_, _, hseq⟩ := except_bind_ok hrest4
            try obtain ⟨_, _, hseq⟩ := except_bind_ok hseq
            simp only [throw, throwThe, MonadExceptOf.throw] at hseq
            try dsimp only [bind, Except.bind] at hseq
            exact False.elim (option_match_some_error _ _ _ hseq)
          | some entry =>
            rw [hlook] at hrest4; dsimp only at hrest4 ⊢
            cases hcond : (entry.pointeeOnly && !allowPo) with
            | true => simp [hcond, throw, throwThe, MonadExceptOf.throw] at hrest4
            | false =>
              simp only [hcond, Bool.false_eq_true, ite_false] at hrest4 ⊢
              cases hpi : entry.pointeeInfo with
              | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest4
              | some pi =>
                rw [hpi] at hrest4; dsimp only at hrest4 ⊢
                simp only [pure, Except.pure, forIn_list_except_ok_yield] at hrest4 ⊢
                cases hnst : needSelfTrees <;>
                  simp only [hnst, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hrest4 ⊢
                · simp only [Except.ok.injEq] at hrest4
                  subst hrest4
                  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · cases hpo2 : entry.pointeeOnly <;>
                    simp only [hpo2, Bool.false_eq_true, ite_true, ite_false] at hrest4 ⊢
                  · cases hpoCond : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                        (rTys.zipIdx).any fun (r, idx) =>
                          adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) &&
                          (r.isPointeeOnly || r.poTree != PointeeOnlyTree.plain)) <;>
                      simp only [hpoCond, Bool.false_eq_true, ite_true, ite_false] at hrest4 ⊢
                    · simp only [Except.ok.injEq] at hrest4
                      subst hrest4
                      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    · split at hrest4 <;> rename_i hus <;> simp only [hus, ↓reduceIte]
                      · cases hhd : rTys.head? <;> simp only [hhd] at hrest4 ⊢ <;>
                          (simp only [Except.ok.injEq] at hrest4; subst hrest4; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                      · simp only [Except.ok.injEq] at hrest4
                        subst hrest4
                        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  · simp only [Except.ok.injEq] at hrest4
                    subst hrest4
                    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Pattern base patOpt =>
        dsimp only at h ⊢
        obtain ⟨rBase1, hbase1, hrest⟩ := except_bind_ok h
        obtain ⟨rBase2, hbase2, hty, hpt, hpo, hcs, hpot, hda, hdd⟩ :=
          ih env base allowPo needSelfTrees nt1 nt2 rBase1 hbase1
        rw [hbase2]; dsimp only
        cases patOpt with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest
          exact ⟨_, rfl, hty, hpt, hpo, hcs, hpot, hda, hdd⟩
        | some pat =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest
          exact ⟨_, rfl, by simp [hty], by simp [hpt, hty], hpo, hcs, hpot, hda, hdd⟩
      | TypeVar depth vid =>
        dsimp only at h ⊢
        cases hdz : (depth != 0) with
        | true => simp [hdz, throw, throwThe, MonadExceptOf.throw] at h
        | false =>
          simp only [hdz, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hta : env.tyArgs[vid]? with
          | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
          | some r0 =>
            rw [hta] at h; dsimp only at h ⊢
            split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · rename_i hne
              simp only [hne, pure, Except.pure, Except.ok.injEq] at h ⊢
              subst h
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        dsimp only [bind, Except.bind] at h ⊢
        obtain ⟨resolvedRef, href, hrest⟩ := except_bind_ok h
        rw [href]; dsimp only
        cases resolvedRef with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest ⊢
          obtain ⟨timpl, hti, hrest2⟩ := except_bind_ok hrest
          rw [hti]; dsimp only
          cases hf : timpl.types.find? (fun p => p.1 == assocId) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some p =>
            rw [hf] at hrest2; dsimp only at hrest2 ⊢
            obtain ⟨rExtra, hforE, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨mExtraConsts, hforC, hrest4⟩ := except_bind_ok hrest3
            obtain ⟨rExtraTrs, hforTr, hrec⟩ := except_bind_ok hrest4
            rw [hforE, hforC, hforTr]; dsimp only
            exact ih _ p.2 allowPo needSelfTrees nt1 nt2 r1 hrec
        | Builtin tid assocTypes _ =>
          dsimp only at hrest ⊢
          cases hf : assocTypes.find? (fun p => p.1 == assocId) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest ⊢
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · rename_i hne
              simp only [hne, pure, Except.pure, Except.ok.injEq] at hrest ⊢
              subst hrest
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          dsimp only at hrest ⊢
          cases hf : lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest ⊢
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · rename_i hne
              simp only [hne, pure, Except.pure, Except.ok.injEq] at hrest ⊢
              subst hrest
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
          simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | Unsupported _ => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem box_precheck_ok {α : Type} {bundle : PolyBundle} {allocId : PolyTyId}
    {k : Except String α} {x : α}
    (h : (do
      if let .ok (.Adt adtId tArgs cArgs _) := getPolyTy? bundle allocId then
        if let .ok aAdt := findAdt? bundle adtId then
          if !(aAdt.kind matches .Alias _) &&
              !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) then
            throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)"
      k) = .ok x) :
    k = .ok x := by
  cases h1 : getPolyTy? bundle allocId with
  | error _ => simpa [h1] using h
  | ok p =>
    cases p with
    | Adt adtId tArgs cArgs _ =>
      cases h2 : findAdt? bundle adtId with
      | error _ => simpa [h1, h2] using h
      | ok aAdt =>
        simp only [h1, h2] at h
        by_cases hc : (!(aAdt.kind matches .Alias _) &&
            !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty)) = true
        · simp only [hc, ↓reduceIte] at h
          cases h
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          exact h
    | _ => simpa [h1] using h

private theorem resolvePoly?_step_gen {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    (P : ResolvedTy → Prop)
    (hP_full : ∀ r, ResolvedTyWf T prog r → P r)
    (hP_pointee : ∀ r, P r → r.pointee.checkWf T prog = .ok ())
    (hP_to_full_sized : ∀ r, P r → (r.isPointeeOnly = false ∨ r.pointee.layout.isSized = true) → ResolvedTyCoreWf T prog r)
    (hP_to_meta : ∀ r, P r → ResolvedTyMetaWf T prog r)
    (hP_pat : ∀ r pat nk, P r → (ResolvedTyCoreWf T prog r → checkPatternCompat r.ty pat = .ok ()) →
      P { r with
        ty := .PatternedPrim r.ty pat
        pointee := { r.pointee with inhabited := r.pointee.inhabited && (Ty.PatternedPrim r.ty pat).isInhabited }
        nominalKey := nk })
    (hP_strip : ∀ r nt po nk, P r → P { r with nicheTree := nt, poTree := po, nominalKey := nk })
    (hP_dynTrait : ∀ r, ResolvedTyCoreWf T prog r →
      (∀ p ∈ r.dynAssocs, ∀ v, p.2.2.2 = some v → P v.toResolvedTy) → P r)
    (hP_dynVal : ∀ r, P r → P r.toDynAssocVal.toResolvedTy)
    (fuel' : Nat)
    (ihMeta : ∀ env id mk, MonoEnvMetaWf T prog env →
      resolveMetaKind? T bundle env id fuel' = .ok mk →
      MetaKindWf prog mk)
    (ihTrait : ∀ env id tr, MonoEnvAll P env →
      resolveTraitRef? T bundle env id fuel' = .ok tr →
      ResolvedTraitRefAll P tr)
    (_ihPointee : ∀ env id pi, MonoEnvAll P env →
      resolvePointee? T bundle env id fuel' = .ok pi →
      pi.checkWf T prog = .ok ())
    (ihPoly : ∀ env id allowPo needSelfTrees needNicheTree r, MonoEnvAll P env →
      resolvePoly? T bundle env id allowPo fuel' needSelfTrees needNicheTree = .ok r →
      P r)
    {env : MonoEnv} (henv : MonoEnvAll P env) {id : PolyTyId}
    {allowPo needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo (fuel' + 1) needSelfTrees needNicheTree = .ok r) :
    P r := by
  unfold resolvePoly? at h
  cases hg : getPolyTy? bundle id with
  | error e => simp [hg, bind, Except.bind] at h
  | ok pty =>
    have hp_mem := getPolyTy?_mem hg
    obtain ⟨_, hpty_eq, h⟩ := except_bind_ok h
    simp only [hg, Except.ok.injEq] at hpty_eq
    subst hpty_eq
    cases pty with
    | Int it =>
      obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hwf0 := resolvedTyWf_int (prog := prog) (hBundle.int_wf it hp_mem) hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | Bool =>
      obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hwf0 := resolvedTyWf_bool (prog := prog) hBundle.target_wf hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | Char =>
      obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hwf0 := resolvedTyWf_char (prog := prog) hBundle.target_wf hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | RawByte =>
      obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hwf0 := resolvedTyWf_rawByte (prog := prog) hBundle.target_wf hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | Ref mutbl pointee =>
      dsimp only at h
      obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok h
      obtain ⟨r0, hsr, hrest⟩ := except_match_ok h1
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hrPt_wf := hP_pointee rPt (ihPoly env pointee true false false rPt henv hrPt)
      have hpt : PtrType.checkWf T prog (.Ref mutbl rPt.pointee) = .ok () := by
        unfold PtrType.checkWf; exact hrPt_wf
      have hwf0 := resolvedTyWf_ptr hBundle.target_wf hpt hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | Box pointee alloc? =>
      dsimp only [bind, Except.bind] at h
      have ⟨allocCyc, allocInhab, allocKey?, hrest⟩ :
          ∃ (allocCyc allocInhab : Bool) (allocKey? : Option NominalTyKey),
          (do
            let rPt ← resolvePoly? T bundle env pointee true fuel' false false
            let r ← (do
              let some layout := Ty.layout? T (.Ptr (.Box rPt.pointee))
                | throw s!"cannot compute layout for {repr (Ty.Ptr (.Box rPt.pointee))}"
              return ({ ty := .Ptr (.Box rPt.pointee), pointee := { layout := layout, inhabited := rPt.pointee.inhabited && allocInhab, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy))
            return { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }) = .ok r := by
        cases alloc? with
        | none => exact ⟨false, true, none, h⟩
        | some allocId =>
          dsimp only at h
          replace h := box_precheck_ok h
          cases ha : resolvePoly? T bundle env allocId allowPo fuel' false false with
          | error err =>
            rw [ha] at h; dsimp only at h
            split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
          | ok rAlloc =>
            rw [ha] at h; dsimp only [bind, Except.bind, pure, Except.pure] at h
            replace h := except_ite_throw_ok h
            split at h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · exact ⟨_, _, _, h⟩
            · exact ⟨_, _, _, h⟩
      obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hrest
      obtain ⟨r0, hsr, h2⟩ := except_match_ok h1
      simp only [pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      have hrPt_wf := hP_pointee rPt (ihPoly env pointee true false false rPt henv hrPt)
      have hpt : PtrType.checkWf T prog (.Box rPt.pointee) = .ok () := by
        unfold PtrType.checkWf; exact hrPt_wf
      have hwf0 := resolvedTyWf_ptr hBundle.target_wf hpt hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | RawPtr pointee =>
      dsimp only at h
      obtain ⟨mk, hmk, h1⟩ := except_bind_ok h
      obtain ⟨r0, hsr, hrest⟩ := except_match_ok h1
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hmk_wf := ihMeta env pointee mk (MonoEnvAll.mono hP_to_meta henv) hmk
      have hpt : PtrType.checkWf T prog (.Raw mk) = .ok () := by
        unfold PtrType.checkWf ensureWfPure
        cases mk with
        | None | ElementCount => rfl
        | VTablePointer tn =>
          dsimp only [MetaKindWf] at hmk_wf
          simp [hmk_wf]
      have hwf0 := resolvedTyWf_ptr hBundle.target_wf hpt hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | FnDef =>
      exact hP_full _ (resolvedTyWf_unit hBundle.target_wf h)
    | FnPtr =>
      have hpt : PtrType.checkWf T prog .FnPtr = .ok () := rfl
      exact hP_full _ (resolvedTyWf_ptr hBundle.target_wf hpt h)
    | Never =>
      obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hwf0 := resolvedTyWf_never (prog := prog) hBundle.target_wf hsr
      exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | Array elem count =>
      dsimp only [bind, Except.bind] at h
      obtain ⟨mCount, hcount, hrest1⟩ := except_bind_ok h
      split at hrest1
      · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
      · rename_i hnotlt
        have hnn : 0 ≤ mCount := Int.not_lt.mp hnotlt
        obtain ⟨rElem, helem, hrest2⟩ := except_bind_ok hrest1
        cases hlay : (Ty.Array rElem.ty mCount).layout? T with
        | none =>
          simp only [hlay, throw, throwThe, MonadExceptOf.throw] at hrest2
          cases hrest2
        | some layout =>
          simp only [hlay] at hrest2
          cases layout with
          | Slice _ _ | TraitObject _ | Tuple _ _ =>
            simp only [throw, throwThe, MonadExceptOf.throw] at hrest2
            cases hrest2
          | Sized arrSz arrAl =>
            dsimp only at hrest2
            cases hvsz_b : Target.validSize T arrSz with
            | false =>
              simp only [hvsz_b, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hrest2
              cases hrest2
            | true =>
              simp only [hvsz_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest2
              cases hpl : rElem.pointee.layout with
              | Sized esz eal =>
                simp only [hpl] at hrest2
                cases huc : rElem.pointee.unsafe_cells with
                | Sized ecells =>
                  simp only [huc, pure, Except.pure, Except.ok.injEq] at hrest2
                  subst hrest2
                  have hrElem_wf := hP_to_full_sized rElem (ihPoly env elem (allowPo || mCount == 0) needSelfTrees needNicheTree rElem henv helem)
                    (Or.inr (by simp [hpl, LayoutStrategy.isSized]))
                  have hvsz : ∀ sz al, LayoutStrategy.Sized arrSz arrAl = .Sized sz al → Target.validSize T sz = true := by
                    intro sz al hls; cases hls; exact hvsz_b
                  exact hP_full _ (resolvedTyWf_with_meta
                    (resolvedTyWf_array hrElem_wf hnn hlay hpl huc hvsz) rfl rfl trivial)
                | Slice _ | TraitObject | Tuple _ _ =>
                  simp only [huc, throw, throwThe, MonadExceptOf.throw] at hrest2
                  cases hrest2
              | Slice _ _ | TraitObject _ | Tuple _ _ =>
                simp only [hpl, throw, throwThe, MonadExceptOf.throw] at hrest2
                cases hrest2
    | Slice elem =>
      obtain ⟨rElem, helem, hrest⟩ := except_bind_ok h
      cases hlay : (Ty.Slice rElem.ty).layout? T with
      | none =>
        simp only [hlay, throw, throwThe, MonadExceptOf.throw] at hrest
        cases hrest
      | some layout =>
        simp only [hlay] at hrest
        cases huc : rElem.pointee.unsafe_cells with
        | Sized ecells =>
          simp only [huc, pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest
          have hrElem_P := ihPoly env elem allowPo needSelfTrees false rElem henv helem
          have hsized := isSized_of_unsafeCells_sized (hP_pointee rElem hrElem_P) huc
          have hrElem_wf := hP_to_full_sized rElem hrElem_P (Or.inr hsized)
          exact hP_full _ (resolvedTyWf_with_meta (resolvedTyWf_slice hrElem_wf hlay huc) rfl rfl trivial)
        | Slice _ | TraitObject | Tuple _ _ =>
          simp only [huc, throw, throwThe, MonadExceptOf.throw] at hrest
          cases hrest
    | Adt declId tArgs cArgs trArgs =>
      obtain ⟨adt, hadt, hrest1⟩ := except_bind_ok h
      obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
      obtain ⟨mConsts, _, hrest3⟩ := except_bind_ok hrest2
      obtain ⟨rTraits, hforTr, hrest4⟩ := except_bind_ok hrest3
      cases hkind : adt.kind with
      | Alias inner =>
        rw [hkind] at hrest4
        dsimp only at hrest4
        have hrTys_P : ∀ r0 ∈ rTys, P r0 := by
          have hforT' : (forIn tArgs.zipIdx [] fun (p : PolyTyId × Nat) __s => do
                let r1 ← resolvePoly? T bundle env p.1
                  (allowPo || !adtUsesTypeVarByValue bundle adt p.2) fuel'
                  (needSelfTrees && bundle.hasPointeeOnly &&
                    adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true
                pure (ForInStep.yield (__s ++ [r1]))) = .ok rTys := by
            refine forIn_step_ok_to_plain tArgs.zipIdx _ _ ?_ ?_ [] rTys hforT
            · intro p acc r1 hr1; dsimp only; rw [hr1]; rfl
            · intro p acc e st he hbd; dsimp only at hbd; rw [he] at hbd; dsimp only at hbd
              split at hbd
              · split at hbd <;> cases hbd
              · cases hbd
          refine forIn_list_except_all tArgs.zipIdx P _ ?_ ?_ [] (fun _ h0 => by cases h0) rTys hforT'
          · intro p _ acc hacc acc' hs r0 hr0
            obtain ⟨r1, hr1, hret⟩ := except_bind_ok hs
            simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hret
            subst hret
            simp only [List.mem_append, List.mem_singleton] at hr0
            rcases hr0 with hr0 | rfl
            · exact hacc r0 hr0
            · exact ihPoly env p.1 _ _ _ r0 henv hr1
          · intro p _ acc _ acc' hs
            obtain ⟨r1, _, hret⟩ := except_bind_ok hs
            simp [pure, Except.pure] at hret
        have hrTraits_P : ∀ tr ∈ rTraits, ResolvedTraitRefAll P tr := by
          refine forIn_list_append_all trArgs _ (ResolvedTraitRefAll P) ?_ [] (fun _ h0 => by cases h0) rTraits hforTr
          intro tr0 _ b hb; exact ihTrait env tr0 b henv hb
        exact ihPoly { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner allowPo needSelfTrees needNicheTree r
          ⟨hrTys_P, hrTraits_P, fun _ h0 => by cases h0⟩ hrest4
      | Struct _ | Union _ | Enum _ | Opaque =>
        have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := by
          intro _ h0; rw [hkind] at h0; cases h0
        have hres' : resolvePoly? T bundle env id allowPo (fuel' + 1) needSelfTrees needNicheTree = .ok r := by
          unfold resolvePoly?; rw [hg]; exact h
        obtain ⟨_, _, _, entry, pi, _, _, _, _, _, hlook, hpi, _, hr_eq⟩ :=
          resolvePoly?_adt_entry_some_ok hg hadt hnotAlias hres'
        subst hr_eq
        have hwf0 := @oracle_entry_resolvedTyWf T _ prog bundle hOracle entry
          (oracle_lookup?_mem hlook).1 pi hpi entry.pointeeOnly
        refine hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl trivial)
    | DynTrait tid polyAssocs isFreeze isUnpin _ =>
      dsimp only at h
      obtain ⟨⟨dynAssocs, dynAssocDestructs, rawValKeys, assocCyc⟩, hforA, hret⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      let stepFn : (Nat × Nat × List Nat × Option PolyTyId) →
          (List (Nat × Nat × List Nat × Option DynAssocVal) ×
            List (Nat × Nat × List Nat × AssocDestructInfo) × List NominalTyKey × Bool) →
          Except String (ForInStep (List (Nat × Nat × List Nat × Option DynAssocVal) ×
            List (Nat × Nat × List Nat × AssocDestructInfo) × List NominalTyKey × Bool)) :=
        fun x __s =>
          match x.2.2.2 with
          | some pty =>
            let rOpt : Option ResolvedTy :=
              match resolvePoly? T bundle env pty false fuel' with
              | .ok r => some r
              | .error _ =>
                match resolvePoly? T bundle env pty true fuel' with
                | .ok r => some r
                | .error _ => none
            match rOpt with
            | some r =>
              if r.isCycleStub = true then
                pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, Option.map ResolvedTy.toDynAssocVal rOpt)],
                  __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, resolvePolyTyAssocDestruct T bundle env pty rOpt fuel')],
                  __s.2.2.1 ++ [evalPolyNominalTyKey T bundle env pty fuel'], true))
              else
                pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, Option.map ResolvedTy.toDynAssocVal rOpt)],
                  __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, resolvePolyTyAssocDestruct T bundle env pty rOpt fuel')],
                  __s.2.2.1 ++ [evalPolyNominalTyKey T bundle env pty fuel'], __s.2.2.2))
            | _ =>
              pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, Option.map ResolvedTy.toDynAssocVal rOpt)],
                __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, resolvePolyTyAssocDestruct T bundle env pty rOpt fuel')],
                __s.2.2.1 ++ [evalPolyNominalTyKey T bundle env pty fuel'], __s.2.2.2))
          | none =>
            pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, none)],
              __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, .unknown)],
              __s.2.2.1 ++ [.unknown], __s.2.2.2))
      have hloop : ∀ (xs : List (Nat × Nat × List Nat × Option PolyTyId))
          (accDa : List (Nat × Nat × List Nat × Option DynAssocVal))
          (accDd : List (Nat × Nat × List Nat × AssocDestructInfo))
          (accVk : List NominalTyKey) (accCyc : Bool),
          (∀ p ∈ accDa, ∀ v, p.2.2.2 = some v → P v.toResolvedTy) →
          ∀ resDa resDd resVk resCyc,
          forIn xs (accDa, accDd, accVk, accCyc) stepFn = .ok (resDa, resDd, resVk, resCyc) →
          ∀ p ∈ resDa, ∀ v, p.2.2.2 = some v → P v.toResolvedTy := by
        intro xs
        induction xs with
        | nil =>
          intro accDa accDd accVk accCyc hacc resDa resDd resVk resCyc hfor
          simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
          rcases hfor with ⟨rfl, _⟩
          exact hacc
        | cons hd tl ih =>
          intro accDa accDd accVk accCyc hacc resDa resDd resVk resCyc hfor
          simp only [List.forIn_cons, bind, Except.bind] at hfor
          dsimp only [stepFn] at hfor
          cases hpt? : hd.2.2.2 with
          | none =>
            rw [hpt?] at hfor; dsimp only at hfor
            refine ih _ _ _ _ (fun p hp v hv => ?_) resDa resDd resVk resCyc hfor
            simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hacc p hp v hv
            · simp at hv
          | some pty =>
            rw [hpt?] at hfor; dsimp only at hfor
            obtain ⟨stepRes, hstepEq, hfor⟩ := except_bind_ok hfor
            have hstep : ∀ cyc', forIn tl (accDa ++ [(hd.1, hd.2.1, hd.2.2.1, Option.map ResolvedTy.toDynAssocVal
                (match resolvePoly? T bundle env pty false fuel' with
                 | .ok r => some r
                 | .error _ => match resolvePoly? T bundle env pty true fuel' with | .ok r => some r | .error _ => none))],
                accDd ++ [(hd.1, hd.2.1, hd.2.2.1, resolvePolyTyAssocDestruct T bundle env pty
                (match resolvePoly? T bundle env pty false fuel' with
                 | .ok r => some r
                 | .error _ => match resolvePoly? T bundle env pty true fuel' with | .ok r => some r | .error _ => none) fuel')],
                accVk ++ [evalPolyNominalTyKey T bundle env pty fuel'], cyc') stepFn = .ok (resDa, resDd, resVk, resCyc) →
                ∀ p ∈ resDa, ∀ v, p.2.2.2 = some v → P v.toResolvedTy := by
              intro cyc' hfor'
              refine ih _ _ _ _ (fun p hp v hv => ?_) resDa resDd resVk resCyc hfor'
              simp only [List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl
              · exact hacc p hp v hv
              · simp only at hv
                cases h1 : resolvePoly? T bundle env pty false fuel' with
                | ok r1 =>
                  simp only [h1, Option.map_some, Option.some.injEq] at hv
                  subst hv
                  exact hP_dynVal r1 (ihPoly env pty false true true r1 henv h1)
                | error _ =>
                  cases h2 : resolvePoly? T bundle env pty true fuel' with
                  | ok r2 =>
                    simp only [h1, h2, Option.map_some, Option.some.injEq] at hv
                    subst hv
                    exact hP_dynVal r2 (ihPoly env pty true true true r2 henv h2)
                  | error _ => simp [h1, h2] at hv
            split at hstepEq
            · split at hstepEq
              · simp only [pure, Except.pure, Except.ok.injEq] at hstepEq; subst hstepEq; exact hstep _ hfor
              · simp only [pure, Except.pure, Except.ok.injEq] at hstepEq; subst hstepEq; exact hstep _ hfor
            · simp only [pure, Except.pure, Except.ok.injEq] at hstepEq; subst hstepEq; exact hstep _ hfor
      exact hP_dynTrait _ (resolvedTyCoreWf_with_meta
          (resolvedTyCoreWf_dynTrait (dynAssocs := dynAssocs) (dynAssocDestructs := dynAssocDestructs)
            (hBundle.dyn_trait_wf tid polyAssocs isFreeze isUnpin hp_mem)) rfl rfl)
        (hloop polyAssocs [] [] [] false (fun _ hp => by cases hp) dynAssocs dynAssocDestructs rawValKeys assocCyc hforA)
    | PtrMetadata pointee =>
      dsimp only at h
      obtain ⟨mk, hmk, h1⟩ := except_bind_ok h
      obtain ⟨r0, hsr, hrest⟩ := except_match_ok h1
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hmk_wf := ihMeta env pointee mk (MonoEnvAll.mono hP_to_meta henv) hmk
      cases mk with
      | None =>
        have hwf0 := resolvedTyWf_unit (prog := prog) hBundle.target_wf (by exact hsr)
        exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
      | ElementCount =>
        have hsr' : (do
          let some layout := (Ty.Int (IntType.usizeTy T)).layout? T
            | throw s!"cannot compute layout for {repr (Ty.Int (IntType.usizeTy T))}"
          return { ty := Ty.Int (IntType.usizeTy T), pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r0 := hsr
        have hwf0 := resolvedTyWf_int (prog := prog) (it := IntType.usizeTy T) (r := r0)
          (targetBasicWf_elim hBundle.target_wf).2.2.2.1 hsr'
        exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
      | VTablePointer _ =>
        have hsr' : (do
          let some layout := (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T
            | throw s!"cannot compute layout for {repr (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)}"
          return { ty := .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r0 := hsr
        cases hlay : (Ty.Ptr (.Raw .None)).layout? T with
        | none =>
          have hlay' : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T = none := hlay
          simp [hlay', throw, throwThe, MonadExceptOf.throw] at hsr'
        | some lay =>
          have hlay' : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T = some lay := hlay
          simp only [hlay', pure, Except.pure, Except.ok.injEq] at hsr'
          subst hsr'
          have hsr_raw : (do
            let some layout := (Ty.Ptr (.Raw .None)).layout? T
              | throw s!"cannot compute layout for {repr (Ty.Ptr (.Raw .None))}"
            return { ty := .Ptr (.Raw .None), pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) =
              .ok { ty := .Ptr (.Raw .None), pointee := { layout := lay, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
            simp [hlay, pure, Except.pure]
          have hraw_wf := resolvedTyWf_ptr hBundle.target_wf (rfl : PtrType.checkWf T prog (.Raw .None) = .ok ()) hsr_raw
          have hwf0 := resolvedTyWf_pattern (inh := true) hraw_wf
            (rfl : checkPatternCompat (.Ptr (.Raw .None)) .PatternedPtrNonNull = .ok ())
          exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | DynMetadata _ =>
      obtain ⟨r0, hsr0, hrest⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hrest
      subst hrest
      have hsr : (do
        let some layout := (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T
          | throw s!"cannot compute layout for {repr (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)}"
        return { ty := .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r0 := hsr0
      cases hlay : (Ty.Ptr (.Raw .None)).layout? T with
      | none =>
        have hlay' : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T = none := hlay
        simp [hlay', throw, throwThe, MonadExceptOf.throw] at hsr
      | some lay =>
        have hlay' : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull).layout? T = some lay := hlay
        simp only [hlay', pure, Except.pure, Except.ok.injEq] at hsr
        subst hsr
        have hsr_raw : (do
          let some layout := (Ty.Ptr (.Raw .None)).layout? T
            | throw s!"cannot compute layout for {repr (Ty.Ptr (.Raw .None))}"
          return { ty := .Ptr (.Raw .None), pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) =
            .ok { ty := .Ptr (.Raw .None), pointee := { layout := lay, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
          simp [hlay, pure, Except.pure]
        have hraw_wf := resolvedTyWf_ptr hBundle.target_wf (rfl : PtrType.checkWf T prog (.Raw .None) = .ok ()) hsr_raw
        have hwf0 := resolvedTyWf_pattern (inh := true) hraw_wf
          (rfl : checkPatternCompat (.Ptr (.Raw .None)) .PatternedPtrNonNull = .ok ())
        exact hP_full _ (resolvedTyWf_with_meta hwf0 rfl rfl hwf0.dynAssocs_wf)
    | VTablePtr tid =>
      have hpt : PtrType.checkWf T prog (.VTablePtr ⟨mkName tid⟩) = .ok () := by
        unfold PtrType.checkWf ensureWfPure
        simp [hBundle.vtable_ptr_wf tid hp_mem]
      exact hP_full _ (resolvedTyWf_ptr hBundle.target_wf hpt h)
    | Pattern base patOpt =>
      obtain ⟨rBase, hbase, hrest⟩ := except_bind_ok h
      have hrBase_P := ihPoly env base allowPo needSelfTrees needNicheTree rBase henv hbase
      cases patOpt with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at hrest
        subst hrest
        exact hP_strip rBase rBase.nicheTree rBase.poTree _ hrBase_P
      | some pat =>
        simp only [pure, Except.pure, Except.ok.injEq] at hrest
        subst hrest
        refine hP_pat rBase pat _ hrBase_P ?_
        intro hw
        obtain ⟨rBase', hbase', hty, hpt, _⟩ :=
          resolvePoly?_needNicheTree_irrel fuel' env base allowPo needSelfTrees needNicheTree needSelfTrees rBase hbase
        have hw' : ResolvedTyCoreWf T prog rBase' := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hty]; exact hw.ty_wf
          · rw [hty, hpt]; exact hw.layout_eq
          · rw [hpt]; exact hw.pointee_wf
        rw [← hty]
        exact hBundle.pattern_wf base pat hp_mem env allowPo fuel' needSelfTrees rBase'
          (MonoEnvAll.mono hP_to_meta henv) hbase' hw'
    | TypeVar depth vid =>
      dsimp only [bind, Except.bind] at h
      cases hdz : (depth != 0) with
      | true => simp [hdz, throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        simp only [hdz, Bool.false_eq_true, ↓reduceIte] at h
        cases hta : env.tyArgs[vid]? with
        | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
        | some r0 =>
          rw [hta] at h
          dsimp only at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact hP_strip r0 _ _ _ (henv.1 r0 (List.mem_of_getElem? hta))
    | TraitType trId assocId extraTys extraConsts extraTrs =>
      dsimp only [bind, Except.bind] at h
      obtain ⟨resolvedRef, href, hrest⟩ := except_bind_ok h
      have href_wf := ihTrait env trId resolvedRef henv href
      cases resolvedRef with
      | Impl implId implTys implConsts implTrs =>
        dsimp only at hrest
        obtain ⟨timpl, _, hrest2⟩ := except_bind_ok hrest
        cases hf : timpl.types.find? (fun p => p.1 == assocId) with
        | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest2
        | some p =>
          rw [hf] at hrest2
          dsimp only at hrest2
          obtain ⟨rExtra, hforE, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨mExtraConsts, _, hrest4⟩ := except_bind_ok hrest3
          obtain ⟨rExtraTrs, hforTr, hrec⟩ := except_bind_ok hrest4
          have hrE_P : ∀ r0 ∈ rExtra, P r0 := by
            refine forIn_list_append_all extraTys _ P ?_ [] (fun _ h0 => by cases h0) rExtra hforE
            intro t _ b hb; exact ihPoly env t true true true b henv hb
          have hrTr_P : ∀ tr0 ∈ rExtraTrs, ResolvedTraitRefAll P tr0 := by
            refine forIn_list_append_all extraTrs _ (ResolvedTraitRefAll P) ?_ [] (fun _ h0 => by cases h0) rExtraTrs hforTr
            intro tr _ b hb; exact ihTrait env tr b henv hb
          simp only [ResolvedTraitRefAll] at href_wf
          refine ihPoly { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts, traitArgs := implTrs ++ rExtraTrs }
            p.2 allowPo needSelfTrees needNicheTree r ⟨?_, ?_, fun _ h0 => by cases h0⟩ hrec
          · intro r0 hr0
            simp only [List.mem_append] at hr0
            rcases hr0 with hr0 | hr0
            · exact href_wf.1 r0 hr0
            · exact hrE_P r0 hr0
          · intro tr0 htr0
            simp only [List.mem_append] at htr0
            rcases htr0 with htr0 | htr0
            · exact href_wf.2 tr0 htr0
            · exact hrTr_P tr0 htr0
      | Builtin tid assocTypes _ =>
        dsimp only at hrest
        cases hf : assocTypes.find? (fun p => p.1 == assocId) with
        | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
        | some p =>
          rw [hf] at hrest
          dsimp only at hrest
          split at hrest
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest
            simp only [ResolvedTraitRefAll] at href_wf
            exact hP_strip p.2 _ _ _ (href_wf p (List.mem_of_find?_eq_some hf))
      | Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
        dsimp only at hrest
        cases hf : lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
        | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
        | some p =>
          obtain ⟨r0, valKey⟩ := p
          rw [hf] at hrest
          dsimp only at hrest
          split at hrest
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest
            obtain ⟨p, hpmem, hpeq⟩ := lookupDynAssocWithArgsKey?_mem hf
            simp only [ResolvedTraitRefAll] at href_wf
            exact hP_strip r0 _ _ _ (href_wf.2 p hpmem r0 hpeq)
      | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
        simp [throw, throwThe, MonadExceptOf.throw] at hrest
    | Unsupported _ => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem resolvePointee?_step_gen {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (P : ResolvedTy → Prop) (hP_pointee : ∀ r, P r → r.pointee.checkWf T prog = .ok ())
    (fuel' : Nat)
    (ihPoly : ∀ env id allowPo needSelfTrees needNicheTree r, MonoEnvAll P env →
      resolvePoly? T bundle env id allowPo fuel' needSelfTrees needNicheTree = .ok r → P r)
    {env : MonoEnv} (henv : MonoEnvAll P env) {id : PolyTyId} {pi : PointeeInfo}
    (h : resolvePointee? T bundle env id (fuel' + 1) = .ok pi) :
    pi.checkWf T prog = .ok () := by
  unfold resolvePointee? at h
  obtain ⟨r, hr, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  exact hP_pointee r (ihPoly env id true false false r henv hr)

private theorem resolve_meta_wf_aux {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    (fuel : Nat) :
    (∀ env id mk, MonoEnvMetaWf T prog env →
      resolveMetaKind? T bundle env id fuel = .ok mk → MetaKindWf prog mk) ∧
    (∀ env id tr, MonoEnvMetaWf T prog env →
      resolveTraitRef? T bundle env id fuel = .ok tr → ResolvedTraitRefMetaWf T prog tr) ∧
    (∀ env id pi, MonoEnvMetaWf T prog env →
      resolvePointee? T bundle env id fuel = .ok pi → pi.checkWf T prog = .ok ()) ∧
    (∀ env id allowPo needSelfTrees needNicheTree r, MonoEnvMetaWf T prog env →
      resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r → ResolvedTyMetaWf T prog r) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro env id mk _ h; simp [resolveMetaKind?, throw, throwThe, MonadExceptOf.throw] at h
    · intro env id tr _ h; simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at h
    · intro env id pi _ h; simp [resolvePointee?, throw, throwThe, MonadExceptOf.throw] at h
    · intro env id allowPo needSelfTrees needNicheTree r _ h; simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    rcases ih with ⟨ihMeta, ihTrait, ihPointee, ihPoly⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro env id mk henv h
      exact resolveMetaKind?_step hBundle fuel' ihMeta ihTrait (fun env id allowPo r => ihPoly env id allowPo true true r) henv h
    · intro env id tr henv h
      exact resolveTraitRef?_step_gen hBundle (ResolvedTyMetaWf T prog)
        (fun _ => ResolvedTyWf.toMetaWf) (fun _ hx => hx)
        (fun _ hr _ hp _ hv => hr.dynAssoc_mem hp hv)
        fuel' ihMeta ihTrait
        (fun env id allowPo r => ihPoly env id allowPo true true r) henv h
    · intro env id pi henv h
      exact resolvePointee?_step_gen (ResolvedTyMetaWf T prog) (fun _ hr => hr.pointee_wf)
        fuel' ihPoly henv h
    · intro env id allowPo needSelfTrees needNicheTree r henv h
      refine resolvePoly?_step_gen hOracle hBundle (ResolvedTyMetaWf T prog)
        (fun _ => ResolvedTyWf.toMetaWf) (fun _ hr => hr.pointee_wf)
        (fun _ hr hs => hr.full_of hs) (fun _ hx => hx)
        (fun r0 pat _ hr0 hcompat =>
          ⟨hr0.pointee_wf, fun hs => resolvedTyCoreWf_with_meta
            (resolvedTyCoreWf_pattern (hr0.full_of hs) (hcompat (hr0.full_of hs))) rfl rfl,
            hr0.dynAssocs_meta_wf⟩)
        (fun _ _ _ _ hr => ⟨hr.pointee_wf, fun hs => resolvedTyCoreWf_with_meta (hr.full_of hs) rfl rfl, hr.dynAssocs_meta_wf⟩)
        (fun r hc hd =>
          ⟨hc.pointee_wf, fun _ => hc, dynAssocListAll_of_forall fun p hp v hv =>
            let hm := hd p hp v hv
            ⟨hm.toMetaCoreWf, hm.dynAssocs_meta_wf⟩⟩)
        (fun _ hr => ⟨hr.pointee_wf, fun hs => resolvedTyCoreWf_with_meta (hr.full_of hs) rfl rfl, hr.dynAssocs_meta_wf⟩)
        fuel' ihMeta ihTrait ihPointee ihPoly henv h

/-- Well-formedness of pointer metadata kind produced by `resolveMetaKind?`. -/
theorem resolveMetaKind?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvMetaWf T prog env)
    {id : PolyTyId} {fuel : Nat} {mk : PointerMetaKind}
    (h : resolveMetaKind? T bundle env id fuel = .ok mk) :
    match mk with | .VTablePointer tn => prog.traits.containsKey tn = true | _ => True := by
  have := (resolve_meta_wf_aux hOracle hBundle fuel).1 env id mk henv h
  cases mk <;> exact this

private theorem resolve_full_wf_aux {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    (fuel : Nat) :
    (∀ env id tr, MonoEnvWf T prog env →
      resolveTraitRef? T bundle env id fuel = .ok tr → ResolvedTraitRefWf T prog tr) ∧
    (∀ env id pi, MonoEnvWf T prog env →
      resolvePointee? T bundle env id fuel = .ok pi → pi.checkWf T prog = .ok ()) ∧
    (∀ env id allowPo needSelfTrees needNicheTree r, MonoEnvWf T prog env →
      resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r → ResolvedTyWf T prog r) := by
  have hmeta : ∀ n env id mk, MonoEnvMetaWf T prog env →
      resolveMetaKind? T bundle env id n = .ok mk → MetaKindWf prog mk :=
    fun n => (resolve_meta_wf_aux hOracle hBundle n).1
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro env id tr _ h; simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at h
    · intro env id pi _ h; simp [resolvePointee?, throw, throwThe, MonadExceptOf.throw] at h
    · intro env id allowPo needSelfTrees needNicheTree r _ h; simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    rcases ih with ⟨ihTrait, ihPointee, ihPoly⟩
    refine ⟨?_, ?_, ?_⟩
    · intro env id tr henv h
      exact resolveTraitRef?_step_gen hBundle (ResolvedTyWf T prog)
        (fun _ hx => hx) (fun _ => ResolvedTyWf.toMetaWf)
        (fun _ hr _ hp _ hv => hr.dynAssoc_mem hp hv)
        fuel' (hmeta fuel') ihTrait (fun env id allowPo r => ihPoly env id allowPo true true r) henv h
    · intro env id pi henv h
      exact resolvePointee?_step_gen (ResolvedTyWf T prog) (fun _ hr => hr.pointee_wf)
        fuel' ihPoly henv h
    · intro env id allowPo needSelfTrees needNicheTree r henv h
      refine resolvePoly?_step_gen hOracle hBundle (ResolvedTyWf T prog)
        (fun _ hx => hx) (fun _ hr => hr.pointee_wf) (fun _ hr _ => hr.toCoreWf)
        (fun _ => ResolvedTyWf.toMetaWf)
        (fun r0 pat _ hr0 hcompat => resolvedTyWf_with_meta
          (resolvedTyWf_pattern (inh := r0.pointee.inhabited && (r0.ty.PatternedPrim pat).isInhabited)
            hr0 (hcompat hr0.toCoreWf)) rfl rfl hr0.dynAssocs_wf)
        (fun _ _ _ _ hr0 => ⟨hr0.ty_wf, hr0.layout_eq, hr0.pointee_wf, hr0.dynAssocs_wf⟩)
        (fun _ hc hd =>
          ⟨hc.ty_wf, hc.layout_eq, hc.pointee_wf, dynAssocListAll_of_forall fun p hp v hv =>
            let hw := hd p hp v hv
            ⟨hw.toCoreWf, hw.dynAssocs_wf⟩⟩)
        (fun _ hr0 => ⟨hr0.ty_wf, hr0.layout_eq, hr0.pointee_wf, hr0.dynAssocs_wf⟩)
        fuel' (hmeta fuel') ihTrait ihPointee ihPoly henv h

/-- Well-formedness of a resolved trait reference produced by `resolveTraitRef?`. -/
theorem resolveTraitRef?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : TraitRefId} {fuel : Nat} {tr : ResolvedTraitRef}
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    ResolvedTraitRefWf T prog tr :=
  (resolve_full_wf_aux hOracle hBundle fuel).1 env id tr henv h

/-- Full well-formedness (`Ty.Wf`, `Ty.layout?`, `PointeeInfo.checkWf`) of `resolvePoly?`. -/
theorem resolvePoly?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    ResolvedTyWf T prog r :=
  (resolve_full_wf_aux hOracle hBundle fuel).2.2 env id allowPo needSelfTrees needNicheTree r henv h

/-- `Ty.Wf` corollary for `resolvePoly?`. -/
theorem resolvePoly?_ty_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.ty.Wf T prog :=
  (resolvePoly?_wf hOracle hBundle henv h).ty_wf

/-- `Ty.layout?` corollary for `resolvePoly?`. -/
theorem resolvePoly?_layout {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.ty.layout? T = some r.pointee.layout :=
  (resolvePoly?_wf hOracle hBundle henv h).layout_eq

/-- `PointeeInfo.checkWf` corollary for `resolvePoly?`. -/
theorem resolvePoly?_pointee_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.pointee.checkWf T prog = .ok () :=
  (resolvePoly?_wf hOracle hBundle henv h).pointee_wf

/-- Well-formedness of `PointeeInfo` produced by `resolvePointee?`. -/
theorem resolvePointee?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {fuel : Nat} {pi : PointeeInfo}
    (h : resolvePointee? T bundle env id fuel = .ok pi) :
    pi.checkWf T prog = .ok () ∧ ∃ ty : Ty, ty.Wf T prog ∧ ty.layout? T = some pi.layout := by
  cases fuel with
  | zero => simp [resolvePointee?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' =>
    unfold resolvePointee? at h
    obtain ⟨r, hr, hret⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hret
    subst hret
    have hwf := resolvePoly?_wf hOracle hBundle henv hr
    exact ⟨hwf.pointee_wf, r.ty, hwf.ty_wf, hwf.layout_eq⟩

private theorem scalarResolved_not_pointeeOnly (T : Type) [Target T] (ty : Ty) (inh : Bool) {r : ResolvedTy}
    (hr : (do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    r.isPointeeOnly = false := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, pure, Except.pure, Except.ok.injEq] at hr; subst hr; rfl

/-- When `resolvePoly?` succeeds with `allowPointeeOnly = false`, the result always has
    `isPointeeOnly = false`. -/
theorem resolvePoly?_not_pointeeOnly {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) {needSelfTrees needNicheTree : Bool} (r : ResolvedTy),
      resolvePoly? T bundle env id false fuel needSelfTrees needNicheTree = .ok r → r.isPointeeOnly = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro env id needSelfTrees needNicheTree r h
    simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    intro env id needSelfTrees needNicheTree r h
    unfold resolvePoly? at h
    cases hg : getPolyTy? bundle id with
    | error e => simp [hg, bind, Except.bind] at h
    | ok pty =>
      obtain ⟨_, hpty_eq, h⟩ := except_bind_ok h
      simp only [hg, Except.ok.injEq] at hpty_eq
      subst hpty_eq
      cases pty with
      | Int it =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
        have h0 := scalarResolved_not_pointeeOnly T (.Int it) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Bool =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
        have h0 := scalarResolved_not_pointeeOnly T .Bool true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Char =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
        have h0 := scalarResolved_not_pointeeOnly T IntType.charType true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | RawByte =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
        have h0 := scalarResolved_not_pointeeOnly T rawByteTy true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | FnDef => dsimp only at h; exact scalarResolved_not_pointeeOnly T Poly.unitTy true h
      | FnPtr => dsimp only at h; exact scalarResolved_not_pointeeOnly T (.Ptr .FnPtr) true h
      | Never =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
        have h0 := scalarResolved_not_pointeeOnly T neverTy false hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Ref mutbl _ =>
        dsimp only at h
        obtain ⟨rPt, _, h1⟩ := except_bind_ok h
        obtain ⟨r0, hsr, hrest⟩ := except_match_ok h1
        have h0 := scalarResolved_not_pointeeOnly T (.Ptr (.Ref mutbl rPt.pointee)) rPt.pointee.inhabited hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Box pointee alloc? =>
        dsimp only [bind, Except.bind] at h
        have ⟨allocCyc, allocInhab, allocKey?, hrest⟩ :
            ∃ (allocCyc allocInhab : Bool) (allocKey? : Option NominalTyKey),
            (do
              let rPt ← resolvePoly? T bundle env pointee true fuel' false false
              let r ← (do
                let some layout := Ty.layout? T (.Ptr (.Box rPt.pointee))
                  | throw s!"cannot compute layout for {repr (Ty.Ptr (.Box rPt.pointee))}"
                return ({ ty := .Ptr (.Box rPt.pointee), pointee := { layout := layout, inhabited := rPt.pointee.inhabited && allocInhab, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy))
              return { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }) = .ok r := by
          cases alloc? with
          | none => exact ⟨false, true, none, h⟩
          | some allocId =>
            dsimp only at h
            replace h := box_precheck_ok h
            cases ha : resolvePoly? T bundle env allocId false fuel' false false with
            | error err =>
              rw [ha] at h; dsimp only at h
              split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
            | ok _ =>
              rw [ha] at h; dsimp only [pure, Except.pure] at h
              replace h := except_ite_throw_ok h
              split at h
              · split at h
                · simp [throw, throwThe, MonadExceptOf.throw] at h
                · exact ⟨_, _, _, h⟩
              · exact ⟨_, _, _, h⟩
        obtain ⟨rPt, _, h1⟩ := except_bind_ok hrest
        obtain ⟨r0, hsr, h2⟩ := except_match_ok h1
        have h0 := scalarResolved_not_pointeeOnly T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && allocInhab) hsr
        simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact h0
      | RawPtr _ =>
        dsimp only at h
        obtain ⟨mk, _, h1⟩ := except_bind_ok h
        obtain ⟨r0, hsr, hrest⟩ := except_match_ok h1
        have h0 := scalarResolved_not_pointeeOnly T (.Ptr (.Raw mk)) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Array elem _ =>
        dsimp only [bind, Except.bind] at h
        obtain ⟨mCount, _, hrest1⟩ := except_bind_ok h
        split at hrest1
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        · obtain ⟨rElem, helem, hrest2⟩ := except_bind_ok hrest1
          cases hlay : (Ty.Array rElem.ty mCount).layout? T with
          | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some layout =>
            simp only [hlay] at hrest2
            cases layout with
            | Slice _ _ | TraitObject _ | Tuple _ _ =>
              simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | Sized arrSz _ =>
              dsimp only at hrest2
              split at hrest2
              · simp [throw, throwThe, MonadExceptOf.throw] at hrest2
              · cases hpl : rElem.pointee.layout <;> simp only [hpl] at hrest2
                · cases huc : rElem.pointee.unsafe_cells <;> simp only [huc] at hrest2
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest2
                    subst hrest2
                    cases hm0 : (mCount == 0)
                    · simp only [hm0, Bool.or_false] at helem
                      have hpo := ih env elem rElem helem
                      simp [hpo]
                    · have hm0' : mCount = 0 := beq_iff_eq.mp hm0
                      simp [hm0']
                  all_goals simp [throw, throwThe, MonadExceptOf.throw] at hrest2
                all_goals simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      | Slice elem =>
        dsimp only at h
        obtain ⟨rElem, helem, hrest⟩ := except_bind_ok h
        cases hlay : (Ty.Slice rElem.ty).layout? T with
        | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest
        | some _ =>
          simp only [hlay] at hrest
          cases huc : rElem.pointee.unsafe_cells <;> simp only [huc] at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest; exact ih env elem rElem helem
          all_goals simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | Adt declId tArgs cArgs trArgs =>
        dsimp only at h
        obtain ⟨adt, hadt, hrest1⟩ := except_bind_ok h
        obtain ⟨rTys, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨mConsts, _, hrest3⟩ := except_bind_ok hrest2
        obtain ⟨rTraits, _, hrest4⟩ := except_bind_ok hrest3
        cases hk : adt.kind with
        | Alias inner =>
          rw [hk] at hrest4; dsimp only at hrest4
          exact ih { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner r hrest4
        | Struct _ | Union _ | Enum _ | Opaque =>
          have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := by
            intro _ h0; rw [hk] at h0; cases h0
          have hres' : resolvePoly? T bundle env id false (fuel' + 1) needSelfTrees needNicheTree = .ok r := by
            unfold resolvePoly?; rw [hg]; exact h
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpo_f, hr_eq⟩ :=
            resolvePoly?_adt_entry_some_ok hg hadt hnotAlias hres'
          subst hr_eq; exact hpo_f rfl
      | DynTrait _ _ _ _ _ =>
        dsimp only at h
        obtain ⟨_, _, hret⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at hret
        subst hret; rfl
      | PtrMetadata _ =>
        dsimp only at h
        obtain ⟨mk, _, h1⟩ := except_bind_ok h
        obtain ⟨r0, hsr, hrest⟩ := except_match_ok h1
        cases mk with
        | None =>
          have h0 := scalarResolved_not_pointeeOnly T Poly.unitTy true hsr
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
        | ElementCount =>
          have h0 := scalarResolved_not_pointeeOnly T (.Int (IntType.usizeTy T)) true hsr
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
        | VTablePointer _ =>
          have h0 := scalarResolved_not_pointeeOnly T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsr
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | DynMetadata _ =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h
        have h0 := scalarResolved_not_pointeeOnly T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | VTablePtr tid =>
        dsimp only at h
        exact scalarResolved_not_pointeeOnly T (.Ptr (.VTablePtr ⟨mkName tid⟩)) true h
      | Pattern base patOpt =>
        dsimp only at h
        obtain ⟨rBase, hbase, hrest⟩ := except_bind_ok h
        cases patOpt with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; exact ih env base rBase hbase
        | some _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; exact ih env base rBase hbase
      | TypeVar depth vid =>
        dsimp only [bind, Except.bind] at h
        cases hdz : (depth != 0) with
        | true => simp [hdz, throw, throwThe, MonadExceptOf.throw] at h
        | false =>
          simp only [hdz, Bool.false_eq_true, ↓reduceIte] at h
          cases hta : env.tyArgs[vid]? with
          | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at h
          | some r0 =>
            rw [hta] at h; dsimp only at h
            split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · rename_i hne
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              simpa using hne
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        dsimp only [bind, Except.bind] at h
        obtain ⟨resolvedRef, _, hrest⟩ := except_bind_ok h
        cases resolvedRef with
        | Impl _ implTys implConsts implTrs =>
          dsimp only at hrest
          obtain ⟨timpl, _, hrest2⟩ := except_bind_ok hrest
          split at hrest2
          · obtain ⟨rExtra, _, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨mExtraConsts, _, hrest4⟩ := except_bind_ok hrest3
            obtain ⟨rExtraTrs, _, hrec⟩ := except_bind_ok hrest4
            exact ih { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts, traitArgs := implTrs ++ rExtraTrs } _ r hrec
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest2
        | Builtin _ assocTypes _ =>
          dsimp only at hrest
          cases hf : assocTypes.find? (fun p => p.1 == assocId) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · rename_i hne
              simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest
              simpa using hne
        | Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          dsimp only at hrest
          cases hf : lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · rename_i hne
              simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest
              simpa using hne
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
        simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | Unsupported _ => dsimp only at h; simp [throw, throwThe, MonadExceptOf.throw] at h

end MutualWf

section CycleStubFalse

private theorem scalarResolved_isCycleStub_false (T : Type) [Target T] (ty : Ty) (inh : Bool) {r : ResolvedTy}
    (hr : (do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    r.isCycleStub = false := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, pure, Except.pure, Except.ok.injEq] at hr; subst hr; rfl

private theorem dynAssocVal_toResolvedTy_isCycleStub_false (v : DynAssocVal) :
    v.toResolvedTy.isCycleStub = false := by
  cases v; rfl

private theorem selfId_matchSelf_all' {P : ResolvedTy → Prop} {bundle : PolyBundle} {tid : Nat}
    {x tr : ResolvedTraitRef}
    (hm : (match x with
      | tr@(.Dyn dynTid _ _ _ _ _ _ _ _) => if dynTid == tid then some tr else none
      | tr@(.Impl implId _ _ _) =>
        match findTraitImpl? bundle implId with
        | .ok timpl => if timpl.traitId == tid then some tr else none
        | .error _ => none
      | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
      | _ => none) = some tr)
    (hx : ResolvedTraitRefAll P x) :
    ResolvedTraitRefAll P tr := by
  cases x with
  | Dyn dynTid _ _ _ _ _ _ _ _ =>
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact hx
    · cases hm
  | Impl implId _ _ _ =>
    dsimp only at hm
    cases hfi : findTraitImpl? bundle implId with
    | error _ => simp [hfi] at hm
    | ok _ =>
      simp only [hfi] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; exact hx
      · cases hm
  | Builtin _ _ _ =>
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact hx
    · cases hm
  | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => cases hm

private theorem resolvePoly?_isCycleStub_false_aux {T : Type} [Target T] {bundle : PolyBundle}
    (hNoStub : ∀ e ∈ bundle.oracle.entries, e.isCycleStub = false ∧ e.isCycleScratch = false) :
    ∀ fuel : Nat,
      (∀ env id tr,
        MonoEnvAll (fun r => r.isCycleStub = false) env →
        resolveTraitRef? T bundle env id fuel = .ok tr →
        ResolvedTraitRefAll (fun r => r.isCycleStub = false) tr) ∧
      (∀ env id allowPo needSelfTrees needNicheTree r,
        MonoEnvAll (fun r => r.isCycleStub = false) env →
        resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r →
        r.isCycleStub = false) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro env id tr _ h; simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at h
    · intro env id allowPo needSelfTrees needNicheTree r _ h
      simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    obtain ⟨ihT, ihP⟩ := ih
    have hforTys : ∀ env (xs : List PolyTyId) rTys,
        MonoEnvAll (fun r => r.isCycleStub = false) env →
        forIn xs ([] : List ResolvedTy) (fun t acc => do
          let r ← resolvePoly? T bundle env t true fuel'
          pure (ForInStep.yield (acc ++ [r]))) = .ok rTys →
        ∀ r ∈ rTys, r.isCycleStub = false := by
      intro env xs rTys henv hfor
      refine forIn_list_except_all xs (fun r => r.isCycleStub = false) _ ?_ ?_ [] (fun _ h => by cases h) rTys hfor
      · intro x _ acc hacc acc' hs
        obtain ⟨r, hr, hret⟩ := except_bind_ok hs
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hret
        subst hret
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hacc y hy
        · exact ihP env x true true true y henv hr
      · intro _ _ _ _ _ hs; obtain ⟨_, _, hret⟩ := except_bind_ok hs; cases hret
    have hforTrs : ∀ env (xs : List TraitRefId) rTrs,
        MonoEnvAll (fun r => r.isCycleStub = false) env →
        forIn xs ([] : List ResolvedTraitRef) (fun tr acc => do
          let r ← resolveTraitRef? T bundle env tr fuel'
          pure (ForInStep.yield (acc ++ [r]))) = .ok rTrs →
        ∀ tr ∈ rTrs, ResolvedTraitRefAll (fun r => r.isCycleStub = false) tr := by
      intro env xs rTrs henv hfor
      refine forIn_list_except_all xs (ResolvedTraitRefAll (fun r => r.isCycleStub = false)) _ ?_ ?_ [] (fun _ h => by cases h) rTrs hfor
      · intro x _ acc hacc acc' hs
        obtain ⟨tr, htr, hret⟩ := except_bind_ok hs
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hret
        subst hret
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hacc y hy
        · exact ihT env x y henv htr
      · intro _ _ _ _ _ hs; obtain ⟨_, _, hret⟩ := except_bind_ok hs; cases hret
    constructor
    · intro env id tr henv h
      unfold resolveTraitRef? at h
      obtain ⟨trDef, _, hdef⟩ := except_bind_ok h
      cases trDef with
      | TraitImpl implId _ tArgs cArgs trArgs =>
        dsimp only at hdef
        obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hdef
        obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨mTrs, h3, hret⟩ := except_bind_ok hrest2
        simp only [pure, Except.pure, Except.ok.injEq] at hret
        subst hret
        simp only [ResolvedTraitRefAll]
        exact ⟨hforTys env tArgs rTys henv h1, hforTrs env trArgs mTrs henv h3⟩
      | Clause depth cid _ =>
        dsimp only at hdef
        split at hdef
        · simp [throw, throwThe, MonadExceptOf.throw] at hdef
        · cases hget : env.traitArgs[cid]? with
          | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hdef
          | some tr0 =>
            simp only [hget, pure, Except.pure, Except.ok.injEq] at hdef
            subst hdef
            exact henv.2.1 tr0 (List.mem_of_getElem? hget)
      | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
        dsimp only at hdef
        cases isNoop with
        | true =>
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdef
          subst hdef; simp [ResolvedTraitRefAll]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hdef
          have hall1 : ∀ p ∈ assocTypes.filterMap (fun x =>
              match resolvePoly? T bundle env x.2 false fuel' with
              | .ok r => some (x.1, r)
              | .error _ =>
                match resolvePoly? T bundle env x.2 true fuel' with
                | .ok r => some (x.1, r)
                | .error _ => none), p.2.isCycleStub = false := by
            intro p hp
            obtain ⟨⟨aid, pty⟩, _, hfm⟩ := List.mem_filterMap.mp hp
            dsimp only at hfm
            cases hr1 : resolvePoly? T bundle env pty false fuel' with
            | ok r1 =>
              rw [hr1] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
              exact ihP env pty false true true r1 henv hr1
            | error _ =>
              rw [hr1] at hfm; dsimp only at hfm
              cases hr2 : resolvePoly? T bundle env pty true fuel' with
              | ok r2 =>
                rw [hr2] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
                exact ihP env pty true true true r2 henv hr2
              | error _ => rw [hr2] at hfm; cases hfm
          cases hps : pointeeSelfTy? with
          | none =>
            rw [hps] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
            simp only [ResolvedTraitRefAll]; exact hall1
          | some selfPolyTy =>
            rw [hps] at hdef; dsimp only at hdef
            split at hdef
            · cases hmk : resolveMetaKind? T bundle env selfPolyTy fuel' with
              | error _ =>
                rw [hmk] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
                simp only [ResolvedTraitRefAll]; exact hall1
              | ok mk =>
                rw [hmk] at hdef; dsimp only at hdef
                cases mk with
                | None =>
                  dsimp only at hdef
                  split at hdef
                  · rename_i rMeta hsc
                    have hstub := scalarResolved_isCycleStub_false T Poly.unitTy true hsc
                    simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [ResolvedTraitRefAll]
                    intro p hp; simp only [List.mem_cons] at hp
                    rcases hp with rfl | hp; exact hstub; exact hall1 p hp
                  · simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [ResolvedTraitRefAll]; exact hall1
                | ElementCount =>
                  dsimp only at hdef
                  split at hdef
                  · rename_i rMeta hsc
                    have hstub := scalarResolved_isCycleStub_false T (.Int (IntType.usizeTy T)) true hsc
                    simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [ResolvedTraitRefAll]
                    intro p hp; simp only [List.mem_cons] at hp
                    rcases hp with rfl | hp; exact hstub; exact hall1 p hp
                  · simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [ResolvedTraitRefAll]; exact hall1
                | VTablePointer _ =>
                  dsimp only at hdef
                  split at hdef
                  · rename_i rMeta hsc
                    have hstub := scalarResolved_isCycleStub_false T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsc
                    simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [ResolvedTraitRefAll]
                    intro p hp; simp only [List.mem_cons] at hp
                    rcases hp with rfl | hp; exact hstub; exact hall1 p hp
                  · simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [ResolvedTraitRefAll]; exact hall1
            · simp only [Except.ok.injEq] at hdef; subst hdef
              simp only [ResolvedTraitRefAll]; exact hall1
      | SelfId tid =>
        dsimp only at hdef
        cases hst : env.selfTraitRef? with
        | some selfTr =>
          rw [hst] at hdef
          dsimp only at hdef
          split at hdef
          · rename_i tr0 hm
            simp only [pure, Except.pure, Except.ok.injEq] at hdef
            subst hdef
            exact selfId_matchSelf_all' hm (henv.2.2 selfTr hst)
          · simp only [pure, Except.pure, Except.ok.injEq] at hdef
            subst hdef; simp [ResolvedTraitRefAll]
        | none =>
          rw [hst] at hdef
          dsimp only at hdef
          split at hdef
          · rename_i tr0 hfs
            simp only [pure, Except.pure, Except.ok.injEq] at hdef
            subst hdef
            obtain ⟨trOrig, hmemOrig, hm⟩ := findSome?_mem env.traitArgs _ _ hfs
            exact selfId_matchSelf_all' hm (henv.2.1 trOrig hmemOrig)
          · simp only [pure, Except.pure, Except.ok.injEq] at hdef
            subst hdef; simp [ResolvedTraitRefAll]
      | Dyn tid tArgs cArgs =>
        dsimp only at hdef
        obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hdef
        obtain ⟨mConsts, _, hret⟩ := except_bind_ok hrest1
        simp only [pure, Except.pure, Except.ok.injEq] at hret
        subst hret
        simp only [ResolvedTraitRefAll]
        constructor
        · exact hforTys env tArgs rTys henv h1
        · intro p hp r hr
          cases hr0 : rTys[0]? with
          | none => rw [hr0] at hp; cases hp
          | some r0 =>
            rw [hr0] at hp; dsimp only at hp
            obtain ⟨⟨trTid, aid, sp, v?⟩, _, rfl⟩ := List.mem_map.mp hp
            cases v? with
            | none => cases hr
            | some v =>
              simp only [Option.map_some, Option.some.injEq] at hr
              subst hr
              exact dynAssocVal_toResolvedTy_isCycleStub_false v
      | ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        dsimp only at hdef
        obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok hdef
        have hbaseAll := ihT env baseId baseTr henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨mExtraConsts, _, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨rExtraTrs, h3, hrest4⟩ := except_bind_ok hrest3
          simp only [ResolvedTraitRefAll] at hbaseAll
          split at hrest4
          · split at hrest4
            · rename_i clauseId _
              refine ihT _ clauseId tr ⟨?_, ?_, fun _ h0 => by cases h0⟩ hrest4
              · intro y hy; simp only [List.mem_append] at hy
                rcases hy with hy | hy
                · exact hbaseAll.1 y hy
                · exact hforTys env extraTys rExtra henv h1 y hy
              · intro y hy; simp only [List.mem_append] at hy
                rcases hy with hy | hy
                · exact hbaseAll.2 y hy
                · exact hforTrs env extraTrs rExtraTrs henv h3 y hy
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
        | Builtin _ _ _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest; simp [ResolvedTraitRefAll]
          · split at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest; simp [ResolvedTraitRefAll]
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest; simp [ResolvedTraitRefAll]
        | NoopDestruct | UnknownDestruct =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        | Dyn baseTid _ _ dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynValKeys baseNonSelfArgKey? =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest; simp [ResolvedTraitRefAll]
          · split at hrest
            · cases hst : traitTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; dsimp only at hrest
                split at hrest
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; exact assocDestructInfo_toResolvedTraitRef_all _ _
                · cases hlk : lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
                  | none =>
                    rw [hlk] at hrest
                    simp only [pure, Except.pure, Except.ok.injEq] at hrest
                    subst hrest; simp [ResolvedTraitRefAll]
                  | some r0 =>
                    rw [hlk] at hrest
                    have hr0 : r0.isCycleStub = false := by
                      simp only [ResolvedTraitRefAll] at hbaseAll
                      obtain ⟨p, hp, hpeq⟩ := lookupDynAssocWithArgs?_mem hlk
                      exact hbaseAll.2 p hp r0 hpeq
                    cases hty : r0.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                    case TraitObject =>
                      subst hrest; simp only [ResolvedTraitRefAll]
                      exact ⟨fun z hz => by simp at hz; subst hz; exact hr0, fun _ hx => by cases hx⟩
                    all_goals (subst hrest; simp [ResolvedTraitRefAll])
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; exact assocDestructInfo_toResolvedTraitRef_all _ _
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env sp true true true rSelf henv hsp
                  cases hty : rSelf.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                  case TraitObject =>
                    subst hrest; simp only [ResolvedTraitRefAll]
                    exact ⟨fun z hz => by simp at hz; subst hz; exact hrSelf,
                      fun _ hx => by cases hx⟩
                  all_goals (subst hrest; exact assocDestructInfo_toResolvedTraitRef_all _ _)
            · cases hst : traitTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; dsimp only at hrest
                cases hlk : lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
                | none =>
                  rw [hlk] at hrest
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll]
                | some r0 =>
                  rw [hlk] at hrest
                  have hr0 : r0.isCycleStub = false := by
                    simp only [ResolvedTraitRefAll] at hbaseAll
                    obtain ⟨p, hp, hpeq⟩ := lookupDynAssocWithArgs?_mem hlk
                    exact hbaseAll.2 p hp r0 hpeq
                  cases hty : r0.ty <;> simp only [hty] at hrest
                  case TraitObject =>
                    obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    simp only [pure, Except.pure, Except.ok.injEq] at hret
                    subst hret
                    simp only [ResolvedTraitRefAll]
                    constructor
                    · exact forIn_list_append_all (traitTypeArgs.drop 1)
                        (fun t => resolvePoly? T bundle env t true fuel')
                        (fun z => z.isCycleStub = false)
                        (fun x _ b hb => ihP env x true true true b henv hb)
                        [r0] (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hr0)
                        supTys hsup
                    · intro p hp z hz
                      obtain ⟨⟨trTid, aid, sp, v?⟩, _, rfl⟩ := List.mem_map.mp hp
                      cases v? with
                      | none => cases hz
                      | some v =>
                        simp only [Option.map_some, Option.some.injEq] at hz
                        subst hz; exact dynAssocVal_toResolvedTy_isCycleStub_false v
                  all_goals (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [ResolvedTraitRefAll])
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest
                  subst hrest; simp [ResolvedTraitRefAll]
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf : rSelf.isCycleStub = false := ihP env sp true true true rSelf henv hsp
                  cases hty : rSelf.ty <;> simp only [hty] at hrest
                  case TraitObject =>
                    obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    simp only [pure, Except.pure, Except.ok.injEq] at hret
                    subst hret
                    simp only [ResolvedTraitRefAll]
                    constructor
                    · exact forIn_list_append_all (traitTypeArgs.drop 1)
                        (fun t => resolvePoly? T bundle env t true fuel')
                        (fun z => z.isCycleStub = false)
                        (fun x _ b hb => ihP env x true true true b henv hb)
                        [rSelf] (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hrSelf)
                        supTys hsup
                    · intro p hp z hz
                      obtain ⟨⟨trTid, aid, sp, v?⟩, _, rfl⟩ := List.mem_map.mp hp
                      cases v? with
                      | none => cases hz
                      | some v =>
                        simp only [Option.map_some, Option.some.injEq] at hz
                        subst hz; exact dynAssocVal_toResolvedTy_isCycleStub_false v
                  all_goals (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [ResolvedTraitRefAll])
      | ParentClause baseId cid tid pTypeArgs pConstArgs =>
        dsimp only at hdef
        obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok hdef
        have hbaseAll := ihT env baseId baseTr henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          simp only [ResolvedTraitRefAll] at hbaseAll
          split at hrest1
          · rename_i parentId _
            exact ihT { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } parentId tr
              ⟨hbaseAll.1, hbaseAll.2, fun _ h0 => by cases h0⟩ hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin baseTid assocTypes _ =>
          dsimp only at hrest
          obtain ⟨trDef, _, hrest0⟩ := except_bind_ok hrest
          cases trDef with
          | BuiltinOrAuto _ _ parents _ _ _ =>
            dsimp only at hrest0
            cases hp : parents[cid]? with
            | some parentId =>
              simp only [hp, pure, Except.pure, bind, Except.bind] at hrest0
              exact ihT env parentId tr henv hrest0
            | none =>
              rw [hp] at hrest0
              exact pointee_lookup_wf (fun r => r.isCycleStub = false) bundle tid baseTid assocTypes hrest0
          | _ =>
            dsimp only at hrest0
            exact pointee_lookup_wf (fun r => r.isCycleStub = false) bundle tid baseTid assocTypes hrest0
        | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest; simp [ResolvedTraitRefAll]
          · split at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest; simp [ResolvedTraitRefAll]
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest; simp [ResolvedTraitRefAll]
        | NoopDestruct | UnknownDestruct =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; simp [ResolvedTraitRefAll]
        | Dyn baseTid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath _ _ _ =>
          dsimp only at hrest
          simp only [ResolvedTraitRefAll] at hbaseAll
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest; simp [ResolvedTraitRefAll]
          · split at hrest
            · cases hst : pTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest
                subst hrest; simp only [ResolvedTraitRefAll]; exact hbaseAll
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; dsimp only at hrest
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [ResolvedTraitRefAll]; exact hbaseAll
                    · simp [ResolvedTraitRefAll]
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                    subst hrest; exact assocDestructInfo_toResolvedTraitRef_all _ _
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf : rSelf.isCycleStub = false := ihP env sp true true true rSelf henv hsp
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [ResolvedTraitRefAll]
                      refine ⟨fun x hx => ?_, hbaseAll.2⟩
                      simp only [List.mem_singleton] at hx; subst hx
                      cases hhd : dynTys[0]? with
                      | none => simp only [Option.getD_none]; exact hrSelf
                      | some d0 => simp only [Option.getD_some]; exact hbaseAll.1 d0 (List.mem_of_getElem? hhd)
                    · simp only [ResolvedTraitRefAll]
                      exact ⟨fun z hz => by simp at hz; subst hz; exact hrSelf, fun _ hx => by cases hx⟩
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                    subst hrest; exact assocDestructInfo_toResolvedTraitRef_all _ _
            · cases hst : pTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest
                subst hrest; simp only [ResolvedTraitRefAll]; exact hbaseAll
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; dsimp only at hrest
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [ResolvedTraitRefAll]; exact hbaseAll
                    · simp [ResolvedTraitRefAll]
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                    subst hrest; simp [ResolvedTraitRefAll]
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf : rSelf.isCycleStub = false := ihP env sp true true true rSelf henv hsp
                  split at hrest
                  · obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    have hsupAll : ∀ x ∈ supTys, x.isCycleStub = false := by
                      refine forIn_list_append_all (pTypeArgs.drop 1)
                        (fun t => resolvePoly? T bundle env t true fuel')
                        (fun z => z.isCycleStub = false)
                        (fun x _ b hb => ihP env x true true true b henv hb)
                        _ (fun z hz => by
                          simp only [List.mem_singleton] at hz; subst hz
                          have hite : ∀ (b : Bool) (x y : ResolvedTy),
                              x.isCycleStub = false → y.isCycleStub = false →
                              (if b = true then x else y).isCycleStub = false :=
                            fun b x y hx hy => by cases b <;> assumption
                          refine hite _ _ _ ?_ hrSelf
                          cases hhd : dynTys[0]? with
                          | none => simp only [Option.getD_none]; exact hrSelf
                          | some d0 => simp only [Option.getD_some]; exact hbaseAll.1 d0 (List.mem_of_getElem? hhd)) supTys hsup
                    rcases ite_ok_mem hret with rfl | rfl
                    · simp only [ResolvedTraitRefAll]; exact ⟨hsupAll, hbaseAll.2⟩
                    · simp only [ResolvedTraitRefAll]
                      refine ⟨hsupAll, fun p hp z hz => ?_⟩
                      obtain ⟨⟨trTid, aid, sp, v?⟩, _, rfl⟩ := List.mem_map.mp hp
                      cases v? with
                      | none => cases hz
                      | some v =>
                        simp only [Option.map_some, Option.some.injEq] at hz
                        subst hz; exact dynAssocVal_toResolvedTy_isCycleStub_false v
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest
                    subst hrest; simp [ResolvedTraitRefAll]
      | Unsupported _ =>
        dsimp only at hdef; simp [throw, throwThe, MonadExceptOf.throw] at hdef
    · intro env id allowPo needSelfTrees needNicheTree r henv h
      unfold resolvePoly? at h
      obtain ⟨pty, _, hpty⟩ := except_bind_ok h
      cases pty with
      | Int it =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        have h0 := scalarResolved_isCycleStub_false T (.Int it) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Bool =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        have h0 := scalarResolved_isCycleStub_false T .Bool true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Char =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        have h0 := scalarResolved_isCycleStub_false T IntType.charType true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | RawByte =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        have h0 := scalarResolved_isCycleStub_false T rawByteTy true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | FnDef =>
        exact scalarResolved_isCycleStub_false T Poly.unitTy true hpty
      | FnPtr =>
        exact scalarResolved_isCycleStub_false T (.Ptr .FnPtr) true hpty
      | Never =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        have h0 := scalarResolved_isCycleStub_false T neverTy false hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; exact h0
      | Ref mutbl pointee =>
        dsimp only at hpty
        obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, _, hrest⟩ := except_match_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact ihP env pointee true false false rPt henv hrPt
      | RawPtr pointee =>
        dsimp only at hpty
        obtain ⟨mk, _, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, _, hrest⟩ := except_match_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        change (match bundle.polyTypes[pointee]? with
          | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
          | _ => false) = false
        cases hpt : bundle.polyTypes[pointee]? with
        | none => rfl
        | some d =>
          cases d with
          | TypeVar depth vid =>
            cases depth with
            | zero =>
              cases hget : env.tyArgs[vid]? with
              | none => simp only [hget]; rfl
              | some r1 => simp only [hget]; exact henv.1 r1 (List.mem_of_getElem? hget)
            | succ _ => rfl
          | _ => rfl
      | PtrMetadata pointee =>
        dsimp only at hpty
        obtain ⟨mk, _, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, _, hrest⟩ := except_match_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        change (match bundle.polyTypes[pointee]? with
          | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
          | _ => false) = false
        cases hpt : bundle.polyTypes[pointee]? with
        | none => rfl
        | some d =>
          cases d with
          | TypeVar depth vid =>
            cases depth with
            | zero =>
              cases hget : env.tyArgs[vid]? with
              | none => simp only [hget]; rfl
              | some r1 => simp only [hget]; exact henv.1 r1 (List.mem_of_getElem? hget)
            | succ _ => rfl
          | _ => rfl
      | DynMetadata pointee =>
        obtain ⟨r0, _, hrest⟩ := except_bind_ok hpty
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        change (match bundle.polyTypes[pointee]? with
          | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
          | _ => false) = false
        cases hpt : bundle.polyTypes[pointee]? with
        | none => rfl
        | some d =>
          cases d with
          | TypeVar depth vid =>
            cases depth with
            | zero =>
              cases hget : env.tyArgs[vid]? with
              | none => simp only [hget]; rfl
              | some r1 => simp only [hget]; exact henv.1 r1 (List.mem_of_getElem? hget)
            | succ _ => rfl
          | _ => rfl
      | VTablePtr pointee =>
        exact scalarResolved_isCycleStub_false T (.Ptr (.VTablePtr ⟨mkName pointee⟩)) true hpty
      | Box pointee alloc? =>
        dsimp only [bind, Except.bind] at hpty
        have ⟨allocCyc, allocInhab, allocKey?, hcyc, hrest⟩ :
            ∃ (allocCyc allocInhab : Bool) (allocKey? : Option NominalTyKey),
            allocCyc = false ∧
            (do
              let rPt ← resolvePoly? T bundle env pointee true fuel' false false
              let r ← (do
                let some layout := Ty.layout? T (.Ptr (.Box rPt.pointee))
                  | throw s!"cannot compute layout for {repr (Ty.Ptr (.Box rPt.pointee))}"
                return ({ ty := .Ptr (.Box rPt.pointee), pointee := { layout := layout, inhabited := rPt.pointee.inhabited && allocInhab, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy))
              return { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }) = .ok r := by
          cases alloc? with
          | none => exact ⟨false, true, none, rfl, hpty⟩
          | some allocId =>
            dsimp only at hpty
            replace hpty := box_precheck_ok hpty
            cases ha : resolvePoly? T bundle env allocId allowPo fuel' false false with
            | error err =>
              rw [ha] at hpty; dsimp only at hpty
              split at hpty <;> simp [throw, throwThe, MonadExceptOf.throw] at hpty
            | ok rAlloc =>
              rw [ha] at hpty; dsimp only [bind, Except.bind, pure, Except.pure] at hpty
              have hAlloc := ihP env allocId allowPo false false rAlloc henv ha
              replace hpty := except_ite_throw_ok hpty
              split at hpty
              · split at hpty
                · simp [throw, throwThe, MonadExceptOf.throw] at hpty
                · exact ⟨_, _, _, hAlloc, hpty⟩
              · exact ⟨_, _, _, hAlloc, hpty⟩
        obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hrest
        obtain ⟨r0, _, hrest2⟩ := except_match_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at hrest2; subst hrest2
        simp only [hcyc, Bool.false_or]
        exact ihP env pointee true false false rPt henv hrPt
      | Array elem count =>
        dsimp only [bind, Except.bind] at hpty
        obtain ⟨mCount, _, hrest1⟩ := except_bind_ok hpty
        split at hrest1
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        · obtain ⟨rElem, hrElem, hrest2⟩ := except_bind_ok hrest1
          have hElem := ihP env elem (allowPo || mCount == 0) needSelfTrees needNicheTree rElem henv hrElem
          cases hlay : (Ty.Array rElem.ty mCount).layout? T with
          | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some lay =>
            rw [hlay] at hrest2
            cases lay with
            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | Sized arrSz arrAl =>
              dsimp only at hrest2
              cases hvsz : Target.validSize T arrSz with
              | false => simp [hvsz, throw, throwThe, MonadExceptOf.throw] at hrest2
              | true =>
                simp only [hvsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest2
                cases hl2 : rElem.pointee.layout with
                | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hl2, throw, throwThe, MonadExceptOf.throw] at hrest2
                | Sized esz _ =>
                  rw [hl2] at hrest2; dsimp only at hrest2
                  cases huc : rElem.pointee.unsafe_cells with
                  | Slice _ | TraitObject | Tuple _ _ => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest2
                  | Sized ecells =>
                    rw [huc] at hrest2
                    simp only [pure, Except.pure, Except.ok.injEq] at hrest2
                    subst hrest2; exact hElem
      | Slice elem =>
        dsimp only at hpty
        obtain ⟨rElem, hrElem, hrest1⟩ := except_bind_ok hpty
        have hElem := ihP env elem allowPo needSelfTrees false rElem henv hrElem
        cases hlay : (Ty.Slice rElem.ty).layout? T with
        | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest1
        | some lay =>
          rw [hlay] at hrest1; dsimp only at hrest1
          cases huc : rElem.pointee.unsafe_cells with
          | Slice _ | TraitObject | Tuple _ _ => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest1
          | Sized ecells =>
            rw [huc] at hrest1
            simp only [pure, Except.pure, Except.ok.injEq] at hrest1
            subst hrest1; exact hElem
      | Pattern base patOpt =>
        dsimp only at hpty
        obtain ⟨rBase, hrBase, hrest⟩ := except_bind_ok hpty
        have hBase := ihP env base allowPo needSelfTrees needNicheTree rBase henv hrBase
        cases patOpt with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest
          subst hrest; exact hBase
        | some pat =>
          simp only [pure, Except.pure] at hrest
          cases hrest; exact hBase
      | TypeVar depth vid =>
        dsimp only [bind, Except.bind] at hpty
        split at hpty
        · simp [throw, throwThe, MonadExceptOf.throw] at hpty
        · cases hget : env.tyArgs[vid]? with
          | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hpty
          | some r0 =>
            rw [hget] at hpty; dsimp only at hpty
            split at hpty
            · simp [throw, throwThe, MonadExceptOf.throw] at hpty
            · simp only [pure, Except.pure, Except.ok.injEq] at hpty
              subst hpty
              exact henv.1 r0 (List.mem_of_getElem? hget)
      | DynTrait tid polyAssocs isFreeze isUnpin _ =>
        dsimp only at hpty
        obtain ⟨⟨dynAssocs, dynAssocDestructs, rawValKeys, assocCyc⟩, hforA, hret⟩ := except_bind_ok hpty
        simp only [pure, Except.pure, Except.ok.injEq] at hret
        subst hret
        have hloop : ∀ (xs : List (Nat × Nat × List Nat × Option PolyTyId))
            (accDa : List (Nat × Nat × List Nat × Option DynAssocVal))
            (accDd : List (Nat × Nat × List Nat × AssocDestructInfo))
            (accVk : List NominalTyKey) (accCyc : Bool),
            accCyc = false →
            ∀ resDa resDd resVk resCyc,
            (forIn xs (accDa, accDd, accVk, accCyc) (fun x __s =>
              match x.2.2.2 with
              | some pty =>
                let rOpt : Option ResolvedTy :=
                  match resolvePoly? T bundle env pty false fuel' with
                  | .ok r => some r
                  | .error _ =>
                    match resolvePoly? T bundle env pty true fuel' with
                    | .ok r => some r
                    | .error _ => none
                match rOpt with
                | some r =>
                  if r.isCycleStub = true then
                    pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, Option.map ResolvedTy.toDynAssocVal rOpt)],
                      __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, resolvePolyTyAssocDestruct T bundle env pty rOpt fuel')],
                      __s.2.2.1 ++ [evalPolyNominalTyKey T bundle env pty fuel'], true))
                  else
                    pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, Option.map ResolvedTy.toDynAssocVal rOpt)],
                      __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, resolvePolyTyAssocDestruct T bundle env pty rOpt fuel')],
                      __s.2.2.1 ++ [evalPolyNominalTyKey T bundle env pty fuel'], __s.2.2.2))
                | _ =>
                  pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, Option.map ResolvedTy.toDynAssocVal rOpt)],
                    __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, resolvePolyTyAssocDestruct T bundle env pty rOpt fuel')],
                    __s.2.2.1 ++ [evalPolyNominalTyKey T bundle env pty fuel'], __s.2.2.2))
              | none =>
                pure (ForInStep.yield (__s.1 ++ [(x.1, x.2.1, x.2.2.1, none)],
                  __s.2.1 ++ [(x.1, x.2.1, x.2.2.1, .unknown)],
                  __s.2.2.1 ++ [.unknown], __s.2.2.2))) : Except String _) = .ok (resDa, resDd, resVk, resCyc) →
            resCyc = false := by
          intro xs
          induction xs with
          | nil =>
            intro accDa accDd accVk accCyc hacc resDa resDd resVk resCyc hfor
            simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
            rcases hfor with ⟨_, _, _, rfl⟩
            exact hacc
          | cons hd tl ih =>
            intro accDa accDd accVk accCyc hacc resDa resDd resVk resCyc hfor
            simp only [List.forIn_cons, bind, Except.bind] at hfor
            cases hpt? : hd.2.2.2 with
            | none => rw [hpt?] at hfor; dsimp only at hfor; exact ih _ _ _ _ hacc resDa resDd resVk resCyc hfor
            | some pty =>
              rw [hpt?] at hfor; dsimp only at hfor
              cases h1 : resolvePoly? T bundle env pty false fuel' with
              | ok r1 =>
                simp only [h1, ihP env pty false true true r1 henv h1, Bool.false_eq_true, ↓reduceIte] at hfor
                exact ih _ _ _ _ hacc resDa resDd resVk resCyc hfor
              | error _ =>
                cases h2 : resolvePoly? T bundle env pty true fuel' with
                | ok r2 =>
                  simp only [h1, h2, ihP env pty true true true r2 henv h2, Bool.false_eq_true, ↓reduceIte] at hfor
                  exact ih _ _ _ _ hacc resDa resDd resVk resCyc hfor
                | error _ =>
                  simp only [h1, h2] at hfor
                  exact ih _ _ _ _ hacc resDa resDd resVk resCyc hfor
        exact hloop polyAssocs [] [] [] false rfl dynAssocs dynAssocDestructs rawValKeys assocCyc hforA
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        dsimp only [bind, Except.bind] at hpty
        obtain ⟨resolvedRef, htr, hrest⟩ := except_bind_ok hpty
        have htrAll := ihT env trId resolvedRef henv htr
        cases resolvedRef with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          simp only [ResolvedTraitRefAll] at htrAll
          split at hrest1
          · obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
            obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨rExtraTrs, h3, hrec⟩ := except_bind_ok hrest3
            refine ihP _ _ allowPo needSelfTrees needNicheTree r ⟨?_, ?_, fun _ h0 => by cases h0⟩ hrec
            · intro y hy; simp only [List.mem_append] at hy
              rcases hy with hy | hy
              · exact htrAll.1 y hy
              · exact hforTys env extraTys rExtra henv h1 y hy
            · intro y hy; simp only [List.mem_append] at hy
              rcases hy with hy | hy
              · exact htrAll.2 y hy
              · exact hforTrs env extraTrs rExtraTrs henv h3 y hy
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin tid assocTypes _ =>
          dsimp only at hrest
          cases hf : assocTypes.find? (fun p => p.1 == assocId) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest
              simp only [ResolvedTraitRefAll] at htrAll
              exact htrAll p (List.mem_of_find?_eq_some hf)
        | Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          dsimp only at hrest
          cases hf : lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            obtain ⟨r0, valKey⟩ := p
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest
              subst hrest
              simp only [ResolvedTraitRefAll] at htrAll
              obtain ⟨p, hp, hpeq⟩ := lookupDynAssocWithArgsKey?_mem hf
              exact htrAll.2 p hp r0 hpeq
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
          simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | Adt declId tArgs cArgs trArgs =>
        dsimp only at hpty
        obtain ⟨adt, _, hrest1⟩ := except_bind_ok hpty
        obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨mConsts, _, hrest3⟩ := except_bind_ok hrest2
        obtain ⟨rTraits, hforTr, hrest4⟩ := except_bind_ok hrest3
        have hforT' : (forIn tArgs.zipIdx [] fun (p : PolyTyId × Nat) __s => do
              let r1 ← resolvePoly? T bundle env p.1
                (allowPo || !adtUsesTypeVarByValue bundle adt p.2) fuel'
                (needSelfTrees && bundle.hasPointeeOnly &&
                  adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true
              pure (ForInStep.yield (__s ++ [r1]))) = .ok rTys := by
          refine forIn_step_ok_to_plain tArgs.zipIdx _ _ ?_ ?_ [] rTys hforT
          · intro p acc r1 hr1; rw [hr1]; rfl
          · intro p acc e st he hbd; rw [he] at hbd; dsimp only at hbd
            split at hbd
            · split at hbd <;> cases hbd
            · cases hbd
        have hrTysAll : ∀ x ∈ rTys, x.isCycleStub = false :=
          forIn_list_append_zipIdx_all tArgs.zipIdx
            (fun x idx => resolvePoly? T bundle env x (allowPo || !adtUsesTypeVarByValue bundle adt idx) fuel'
              (needSelfTrees && bundle.hasPointeeOnly &&
                adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true)
            (fun z => z.isCycleStub = false)
            (fun x idx _ b hb => ihP env x _ _ true b henv hb)
            [] (fun _ h => by cases h) rTys hforT'
        have hAnyFalse : (rTys.any (·.isCycleStub)) = false := by
          rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
          rintro ⟨x, hx, hxc⟩
          rw [hrTysAll x hx] at hxc
          cases hxc
        have hrTrAll : ∀ tr ∈ rTraits, ResolvedTraitRefAll (fun z => z.isCycleStub = false) tr :=
          hforTrs env trArgs rTraits henv hforTr
        cases hk : adt.kind with
        | Alias inner =>
          rw [hk] at hrest4; dsimp only at hrest4
          exact ihP { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner
            allowPo needSelfTrees needNicheTree r ⟨hrTysAll, hrTrAll, fun _ h0 => by cases h0⟩ hrest4
        | Struct _ | Union _ | Enum _ | Opaque =>
          rw [hk] at hrest4; dsimp only at hrest4
          cases hlook : bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee))
              rTraits (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
              (normDynAssocs (rTys.map (·.dynAssocs)))
              (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
              (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
              (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
          | none =>
            rw [hlook] at hrest4; dsimp only at hrest4
            replace hrest4 := except_ite_throw_ok hrest4
            obtain ⟨_, _, hseq⟩ := except_bind_ok hrest4
            try obtain ⟨_, _, hseq⟩ := except_bind_ok hseq
            simp only [throw, throwThe, MonadExceptOf.throw] at hseq
            try dsimp only [bind, Except.bind] at hseq
            exact False.elim (option_match_some_error _ _ _ hseq)
          | some entry =>
            rw [hlook] at hrest4; dsimp only [bind, Except.bind] at hrest4
            have hentry := hNoStub entry (oracle_lookup?_mem hlook).1
            have hcs_false : (entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub)) = false := by
              simp only [hentry.1, hentry.2, hAnyFalse, Bool.or_self]
            cases hcond : (entry.pointeeOnly && !allowPo) with
            | true => simp [hcond, throw, throwThe, MonadExceptOf.throw] at hrest4
            | false =>
              simp only [hcond, Bool.false_eq_true, ite_false] at hrest4
              cases hpi : entry.pointeeInfo with
              | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest4
              | some pi =>
                rw [hpi] at hrest4; dsimp only at hrest4
                cases hnst : needSelfTrees <;>
                  simp only [hnst, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hrest4
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest4
                  subst hrest4; exact hcs_false
                · cases hpo2 : entry.pointeeOnly <;>
                    simp only [hpo2, Bool.false_eq_true, ite_true, ite_false] at hrest4
                  · cases hpoCond : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                        (rTys.zipIdx).any fun (r, idx) =>
                          adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) &&
                          (r.isPointeeOnly || r.poTree != PointeeOnlyTree.plain)) <;>
                      simp only [hpoCond, Bool.false_eq_true, ite_true, ite_false] at hrest4
                    · simp only [pure, Except.pure, Except.ok.injEq] at hrest4
                      subst hrest4; exact hcs_false
                    · split at hrest4
                      · cases hhd : rTys.head? <;> simp only [hhd] at hrest4 <;>
                          (simp only [pure, Except.pure, Except.ok.injEq] at hrest4; subst hrest4; exact hcs_false)
                      · (repeat' obtain ⟨_, _, hrest4⟩ := except_bind_ok hrest4)
                        simp only [pure, Except.pure, Except.ok.injEq] at hrest4
                        subst hrest4; exact hcs_false
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest4
                    subst hrest4; exact hcs_false
      | Unsupported _ =>
        dsimp only at hpty; simp [throw, throwThe, MonadExceptOf.throw] at hpty

/-- When every entry in `bundle.oracle.entries` has `isCycleStub = false` and `isCycleScratch = false`
    and `env` contains no cycle stubs, every `ResolvedTy` returned by `resolvePoly?` has `isCycleStub = false`. -/
theorem resolvePoly?_isCycleStub_false {T : Type} [Target T] {bundle : PolyBundle}
    (hNoStub : ∀ e ∈ bundle.oracle.entries, e.isCycleStub = false ∧ e.isCycleScratch = false)
    {env : MonoEnv} (henv : MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.isCycleStub = false :=
  (resolvePoly?_isCycleStub_false_aux hNoStub fuel).2 env id allowPo needSelfTrees needNicheTree r henv h

end CycleStubFalse

/-! ## Section 2b: Metadata Stripping Congruence (No-`Dyn` / No-`ReprC` Bundles) -/

section MetaStripNoDyn

mutual
  inductive DynAssocValRel : DynAssocVal → DynAssocVal → Prop
    | val {t : Ty} {p : PointeeInfo} {po : Bool} {nt : ReprCNicheTree}
        {pt₁ pt₂ : PointeeOnlyTree}
        {da₁ da₂ : List (Nat × Nat × List Nat × Option DynAssocVal)}
        {dd₁ dd₂ : List (Nat × Nat × List Nat × AssocDestructInfo)}
        {ak₁ ak₂ : List (Option DynTraitArgKey)}
        {vk₁ vk₂ : List NominalTyKey}
        {nk : NominalTyKey}
        {ru₁ ru₂ ruu₁ ruu₂ : Option Bool} :
        DynAssocListRel da₁ da₂ →
        normDynAssocArgKeys ak₁ = normDynAssocArgKeys ak₂ →
        normDynAssocValKeys vk₁ = normDynAssocValKeys vk₂ →
        ru₁.getD p.unpin = ru₂.getD p.unpin →
        ruu₁.getD p.unpin = ruu₂.getD p.unpin →
        DynAssocValRel (.val t p po nt pt₁ da₁ dd₁ ak₁ vk₁ nk ru₁ ruu₁)
          (.val t p po nt pt₂ da₂ dd₂ ak₂ vk₂ nk ru₂ ruu₂)

  inductive DynAssocOptRel : Option DynAssocVal → Option DynAssocVal → Prop
    | none : DynAssocOptRel none none
    | some {a b : DynAssocVal} : DynAssocValRel a b → DynAssocOptRel (some a) (some b)

  inductive DynAssocListRel :
      List (Nat × Nat × List Nat × Option DynAssocVal) →
      List (Nat × Nat × List Nat × Option DynAssocVal) → Prop
    | nil : DynAssocListRel [] []
    | cons {a b : Nat} {sp : List Nat} {v₁ v₂ : Option DynAssocVal} {r₁ r₂} :
        DynAssocOptRel v₁ v₂ →
        DynAssocListRel r₁ r₂ →
        DynAssocListRel ((a, b, sp, v₁) :: r₁) ((a, b, sp, v₂) :: r₂)
end

mutual
  theorem dynAssocValRel_refl : ∀ (v : DynAssocVal), DynAssocValRel v v
    | .val _ _ _ _ _ da _ _ _ _ _ _ => DynAssocValRel.val (dynAssocListRel_refl da) rfl rfl rfl rfl

  theorem dynAssocOptRel_refl : ∀ (o : Option DynAssocVal), DynAssocOptRel o o
    | none => DynAssocOptRel.none
    | some v => DynAssocOptRel.some (dynAssocValRel_refl v)

  theorem dynAssocListRel_refl :
      ∀ (xs : List (Nat × Nat × List Nat × Option DynAssocVal)), DynAssocListRel xs xs
    | [] => DynAssocListRel.nil
    | (_, _, _, v) :: rest => DynAssocListRel.cons (dynAssocOptRel_refl v) (dynAssocListRel_refl rest)
end

private theorem dynAssocListRel_isEmpty
    {xs ys : List (Nat × Nat × List Nat × Option DynAssocVal)}
    (h : DynAssocListRel xs ys) : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

def MetaListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ MetaListRel R as bs
  | _, _ => False

theorem metaListRel_refl {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ (xs : List α), MetaListRel R xs xs
  | [] => trivial
  | x :: xs => ⟨hrefl x, metaListRel_refl hrefl xs⟩

theorem metaListRel_length_eq {α : Type} {R : α → α → Prop} {xs ys : List α}
    (h : MetaListRel R xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons _ _ ih => cases ys with | nil => cases h | cons _ _ => exact congrArg Nat.succ (ih h.2)

theorem metaListRel_append {α : Type} {R : α → α → Prop} {xs₁ ys₁ xs₂ ys₂ : List α}
    (h₁ : MetaListRel R xs₁ ys₁) (h₂ : MetaListRel R xs₂ ys₂) :
    MetaListRel R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction xs₁ generalizing ys₁ with
  | nil => cases ys₁ with | nil => exact h₂ | cons _ _ => cases h₁
  | cons _ _ ih => cases ys₁ with | nil => cases h₁ | cons _ _ => exact ⟨h₁.1, ih h₁.2⟩

theorem metaListRel_getElem?_rel {α : Type} {R : α → α → Prop} {xs ys : List α}
    (h : MetaListRel R xs ys) : ∀ (i : Nat),
      match xs[i]?, ys[i]? with
      | some a, some b => R a b
      | none, none => True
      | _, _ => False := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro i; simp
    | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      intro i
      cases i with
      | zero => exact h.1
      | succ i' => exact ih h.2 i'

def ResolvedTyMetaEq (a b : ResolvedTy) : Prop :=
  a.ty = b.ty ∧
  a.pointee = b.pointee ∧
  a.isPointeeOnly = b.isPointeeOnly ∧
  a.nicheTree = b.nicheTree ∧
  a.isCycleStub = b.isCycleStub ∧
  DynAssocListRel a.dynAssocs b.dynAssocs ∧
  normDynAssocArgKeys a.dynAssocArgKeys = normDynAssocArgKeys b.dynAssocArgKeys ∧
  normDynAssocValKeys a.dynAssocValKeys = normDynAssocValKeys b.dynAssocValKeys ∧
  a.nominalKey = b.nominalKey ∧
  a.rawMarkersOpt = b.rawMarkersOpt

theorem resolvedTyMetaEq_refl (r : ResolvedTy) : ResolvedTyMetaEq r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, dynAssocListRel_refl r.dynAssocs, rfl, rfl, rfl, rfl⟩

mutual
  def ResolvedTraitRefNoDynMetaEq : ResolvedTraitRef → ResolvedTraitRef → Prop
    | .Impl id₁ ts₁ cs₁ trs₁, .Impl id₂ ts₂ cs₂ trs₂ =>
      id₁ = id₂ ∧ MetaListRel ResolvedTyMetaEq ts₁ ts₂ ∧ cs₁ = cs₂ ∧
      ResolvedTraitRefListNoDynMetaEq trs₁ trs₂
    | .NoopDestruct, .NoopDestruct => True
    | .UnknownDestruct, .UnknownDestruct => True
    | .UnsupportedDynAssocBound t₁, .UnsupportedDynAssocBound t₂ => t₁ = t₂
    | .Builtin tid₁ as₁ cc₁, .Builtin tid₂ as₂ cc₂ =>
      tid₁ = tid₂ ∧ cc₁ = cc₂ ∧
      MetaListRel (fun p q => p.1 = q.1 ∧ ResolvedTyMetaEq p.2 q.2) as₁ as₂
    | _, _ => False

  def ResolvedTraitRefListNoDynMetaEq : List ResolvedTraitRef → List ResolvedTraitRef → Prop
    | [], [] => True
    | a :: as, b :: bs => ResolvedTraitRefNoDynMetaEq a b ∧ ResolvedTraitRefListNoDynMetaEq as bs
    | _, _ => False
end

theorem resolvedTraitRefListNoDynMetaEq_length_eq {xs ys : List ResolvedTraitRef}
    (h : ResolvedTraitRefListNoDynMetaEq xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons _ _ ih => cases ys with | nil => cases h | cons _ _ => exact congrArg Nat.succ (ih h.2)

theorem resolvedTraitRefListNoDynMetaEq_append {xs₁ ys₁ xs₂ ys₂ : List ResolvedTraitRef}
    (h₁ : ResolvedTraitRefListNoDynMetaEq xs₁ ys₁) (h₂ : ResolvedTraitRefListNoDynMetaEq xs₂ ys₂) :
    ResolvedTraitRefListNoDynMetaEq (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction xs₁ generalizing ys₁ with
  | nil => cases ys₁ with | nil => exact h₂ | cons _ _ => cases h₁
  | cons _ _ ih => cases ys₁ with | nil => cases h₁ | cons _ _ => exact ⟨h₁.1, ih h₁.2⟩

theorem resolvedTraitRefListNoDynMetaEq_getElem?_rel {xs ys : List ResolvedTraitRef}
    (h : ResolvedTraitRefListNoDynMetaEq xs ys) : ∀ (i : Nat),
      match xs[i]?, ys[i]? with
      | some a, some b => ResolvedTraitRefNoDynMetaEq a b
      | none, none => True
      | _, _ => False := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => intro _; simp | cons _ _ => cases h
  | cons _ _ ih =>
    cases ys with
    | nil => cases h
    | cons _ _ =>
      intro i
      cases i with
      | zero => exact h.1
      | succ i' => exact ih h.2 i'

def OptResolvedTraitRefNoDynMetaEq : Option ResolvedTraitRef → Option ResolvedTraitRef → Prop
  | none, none => True
  | some a, some b => ResolvedTraitRefNoDynMetaEq a b
  | _, _ => False

def MonoEnvMetaEq (env₁ env₂ : MonoEnv) : Prop :=
  MetaListRel ResolvedTyMetaEq env₁.tyArgs env₂.tyArgs ∧
  env₁.constArgs = env₂.constArgs ∧
  ResolvedTraitRefListNoDynMetaEq env₁.traitArgs env₂.traitArgs ∧
  OptResolvedTraitRefNoDynMetaEq env₁.selfTraitRef? env₂.selfTraitRef?

/-- `id` does not transitively reach `.TraitType` or a const-parameterized `.Alias` during
    `evalPolyNominalTyKey`, avoiding fallback to `private evalNicheNominalTyKey`. -/
inductive PolyNomKeyPure (bundle : PolyBundle) : PolyTyId → Prop
  | none_id {id} : bundle.polyTypes[id]? = none → PolyNomKeyPure bundle id
  | leaf {id d} : bundle.polyTypes[id]? = some d →
      (match d with
       | .Int _ | .Bool | .Char | .RawByte | .Never | .TypeVar _ _ | .RawPtr _
       | .FnDef | .FnPtr | .VTablePtr _ | .DynTrait _ _ _ _ _ | .Unsupported _ => True
       | _ => False) →
      PolyNomKeyPure bundle id
  | unary {id d sub} : bundle.polyTypes[id]? = some d →
      (match d with
       | .Ref _ pt | .DynMetadata pt | .Slice pt | .PtrMetadata pt | .Array pt _ => sub = pt
       | _ => False) →
      PolyNomKeyPure bundle sub → PolyNomKeyPure bundle id
  | box_none {id pt} : bundle.polyTypes[id]? = some (.Box pt none) →
      PolyNomKeyPure bundle pt → PolyNomKeyPure bundle id
  | box_some {id pt a} : bundle.polyTypes[id]? = some (.Box pt (some a)) →
      PolyNomKeyPure bundle pt → PolyNomKeyPure bundle a → PolyNomKeyPure bundle id
  | pattern_nonnull {id base pt} :
      bundle.polyTypes[id]? = some (.Pattern base (some .PatternedPtrNonNull)) →
      bundle.polyTypes[base]? = some (.RawPtr pt) →
      PolyNomKeyPure bundle pt → PolyNomKeyPure bundle id
  | pattern_other {id base patOpt} :
      bundle.polyTypes[id]? = some (.Pattern base patOpt) →
      (patOpt ≠ some .PatternedPtrNonNull ∨
        ∀ pt, bundle.polyTypes[base]? ≠ some (.RawPtr pt)) →
      PolyNomKeyPure bundle base → PolyNomKeyPure bundle id
  | adt_nonAlias {id declId tArgs cArgs trArgs} :
      bundle.polyTypes[id]? = some (.Adt declId tArgs cArgs trArgs) →
      (∀ adt, bundle.adts.find? (·.id == declId) = some adt → ∀ inner, adt.kind ≠ .Alias inner) →
      (∀ t ∈ tArgs, PolyNomKeyPure bundle t) → PolyNomKeyPure bundle id
  | adt_alias {id declId tArgs trArgs adt inner} :
      bundle.polyTypes[id]? = some (.Adt declId tArgs [] trArgs) →
      bundle.adts.find? (·.id == declId) = some adt →
      adt.kind = .Alias inner →
      (∀ t ∈ tArgs, PolyNomKeyPure bundle t) →
      PolyNomKeyPure bundle inner →
      PolyNomKeyPure bundle id

/-- Bundle-level condition ensuring `evalPolyNominalTyKey` calls from `resolvePoly?` and
    `resolveTraitRef?` never reach `private evalNicheNominalTyKey`. -/
def PolyBundle.nomKeyPure (bundle : PolyBundle) : Prop :=
  (∀ (id : PolyTyId) (pty : PolyTyDef), bundle.polyTypes[id]? = some pty →
    match pty with
    | PolyTyDef.PtrMetadata pt => PolyNomKeyPure bundle pt
    | PolyTyDef.DynMetadata pt => PolyNomKeyPure bundle pt
    | PolyTyDef.Pattern base (some .PatternedPtrNonNull) =>
      match bundle.polyTypes[base]? with
      | some (.RawPtr pt) => PolyNomKeyPure bundle pt
      | _ => True
    | _ => True) ∧
  (∀ tr ∈ bundle.traitRefs.toList,
    match tr with
    | .BuiltinOrAuto _ _ _ _ (some selfPolyTy) _ => PolyNomKeyPure bundle selfPolyTy
    | _ => True)

private def ExceptRel {α : Type} (R : α → α → Prop) : Except String α → Except String α → Prop
  | .ok a, .ok b => R a b
  | .error _, .error _ => True
  | _, _ => False

private theorem exceptRel_err {α : Type} (R : α → α → Prop) (e₁ e₂ : String) :
    ExceptRel R (.error e₁) (.error e₂) := trivial

private theorem exceptRel_refl_err {α : Type} (R : α → α → Prop) (e : String) :
    ExceptRel R (.error e) (.error e) := trivial

private theorem exceptRel_bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {ma₁ ma₂ : Except String α} {k₁ k₂ : α → Except String β}
    (hma : ExceptRel R ma₁ ma₂)
    (hk : ∀ a₁ a₂, R a₁ a₂ → ExceptRel S (k₁ a₁) (k₂ a₂)) :
    ExceptRel S (ma₁ >>= k₁) (ma₂ >>= k₂) := by
  cases ma₁ <;> cases ma₂ with
  | error e₂ =>
    first | exact hma | cases hma
  | ok a₂ =>
    first
    | exact hk _ a₂ hma
    | cases hma

private theorem exceptRel_forIn_append {α β : Type} (R : β → β → Prop)
    (xs : List α) (f₁ f₂ : α → Except String β)
    (hstep : ∀ x ∈ xs, ExceptRel R (f₁ x) (f₂ x))
    (acc₁ acc₂ : List β) (hacc : MetaListRel R acc₁ acc₂) :
    ExceptRel (MetaListRel R)
      (forIn xs acc₁ (fun x acc => do let b ← f₁ x; pure (.yield (acc ++ [b]))))
      (forIn xs acc₂ (fun x acc => do let b ← f₂ x; pure (.yield (acc ++ [b])))) := by
  induction xs generalizing acc₁ acc₂ with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
    have hs := hstep hd (List.Mem.head _)
    cases hf₁ : f₁ hd <;> cases hf₂ : f₂ hd <;> rw [hf₁, hf₂] at hs <;> simp only at hs ⊢
    · exact hs
    · cases hs
    · cases hs
    · exact ih (fun y hy => hstep y (List.Mem.tail _ hy)) (acc₁ ++ [_]) (acc₂ ++ [_])
        (metaListRel_append hacc ⟨hs, trivial⟩)

private theorem exceptRel_forIn_append_tr
    (xs : List TraitRefId) (f₁ f₂ : TraitRefId → Except String ResolvedTraitRef)
    (hstep : ∀ x ∈ xs, ExceptRel ResolvedTraitRefNoDynMetaEq (f₁ x) (f₂ x))
    (acc₁ acc₂ : List ResolvedTraitRef) (hacc : ResolvedTraitRefListNoDynMetaEq acc₁ acc₂) :
    ExceptRel ResolvedTraitRefListNoDynMetaEq
      (forIn xs acc₁ (fun x acc => do let b ← f₁ x; pure (.yield (acc ++ [b]))))
      (forIn xs acc₂ (fun x acc => do let b ← f₂ x; pure (.yield (acc ++ [b])))) := by
  induction xs generalizing acc₁ acc₂ with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
    have hs := hstep hd (List.Mem.head _)
    cases hf₁ : f₁ hd <;> cases hf₂ : f₂ hd <;> rw [hf₁, hf₂] at hs <;> simp only at hs ⊢
    · exact hs
    · cases hs
    · cases hs
    · exact ih (fun y hy => hstep y (List.Mem.tail _ hy)) (acc₁ ++ [_]) (acc₂ ++ [_])
        (resolvedTraitRefListNoDynMetaEq_append hacc ⟨hs, trivial⟩)

private theorem exceptRel_forIn_append_zipIdx {α β : Type} (R : β → β → Prop)
    (xs : List (α × Nat)) (f₁ f₂ : α → Nat → Except String β)
    (hstep : ∀ x idx, (x, idx) ∈ xs → ExceptRel R (f₁ x idx) (f₂ x idx))
    (acc₁ acc₂ : List β) (hacc : MetaListRel R acc₁ acc₂) :
    ExceptRel (MetaListRel R)
      (forIn xs acc₁ (fun (x, idx) acc => do let b ← f₁ x idx; pure (.yield (acc ++ [b]))))
      (forIn xs acc₂ (fun (x, idx) acc => do let b ← f₂ x idx; pure (.yield (acc ++ [b])))) := by
  induction xs generalizing acc₁ acc₂ with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨x, idx⟩
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
    have hs := hstep x idx (List.Mem.head _)
    cases hf₁ : f₁ x idx <;> cases hf₂ : f₂ x idx <;> rw [hf₁, hf₂] at hs <;> simp only at hs ⊢
    · exact hs
    · cases hs
    · cases hs
    · exact ih (fun y j hy => hstep y j (List.Mem.tail _ hy)) (acc₁ ++ [_]) (acc₂ ++ [_])
        (metaListRel_append hacc ⟨hs, trivial⟩)

private theorem metaListRel_map_eq {α β : Type} {R : α → α → Prop} {f : α → β}
    (hf : ∀ a b, R a b → f a = f b) :
    ∀ {xs ys : List α}, MetaListRel R xs ys → xs.map f = ys.map f
  | [], [], _ => rfl
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, hf a b h.1, metaListRel_map_eq hf h.2]

private theorem dynAssocs_norm_isEmpty_eq (r₁ r₂ : List ResolvedTy)
    (h : MetaListRel ResolvedTyMetaEq r₁ r₂) :
    (r₁.map (·.dynAssocs)).all List.isEmpty = (r₂.map (·.dynAssocs)).all List.isEmpty := by
  induction r₁ generalizing r₂ with
  | nil => cases r₂ with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases r₂ with
    | nil => cases h
    | cons b bs =>
      simp only [List.map_cons, List.all_cons, dynAssocListRel_isEmpty h.1.2.2.2.2.2.1, ih bs h.2]

private theorem dynAssocArgKeys_all_isNone_eq (r₁ r₂ : List ResolvedTy)
    (h : MetaListRel ResolvedTyMetaEq r₁ r₂) :
    (r₁.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone) =
      (r₂.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone) := by
  induction r₁ generalizing r₂ with
  | nil => cases r₂ with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases r₂ with
    | nil => cases h
    | cons b bs =>
      have hak : a.dynAssocArgKeys.all Option.isNone = b.dynAssocArgKeys.all Option.isNone := by
        have hnorm := h.1.2.2.2.2.2.2.1
        cases ha : a.dynAssocArgKeys.all Option.isNone <;>
          cases hb : b.dynAssocArgKeys.all Option.isNone
        · rfl
        · have h1 : normDynAssocArgKeys a.dynAssocArgKeys = a.dynAssocArgKeys := by
            simp [normDynAssocArgKeys, ha]
          have h2 : normDynAssocArgKeys b.dynAssocArgKeys = [] := by
            simp [normDynAssocArgKeys, hb]
          rw [h1, h2] at hnorm
          rw [hnorm] at ha; simp at ha
        · have h1 : normDynAssocArgKeys a.dynAssocArgKeys = [] := by
            simp [normDynAssocArgKeys, ha]
          have h2 : normDynAssocArgKeys b.dynAssocArgKeys = b.dynAssocArgKeys := by
            simp [normDynAssocArgKeys, hb]
          rw [h1, h2] at hnorm
          rw [← hnorm] at hb; simp at hb
        · rfl
      simp only [List.map_cons, List.all_cons, hak, ih bs h.2]

private theorem dynAssocValKeys_all_unknown_eq (r₁ r₂ : List ResolvedTy)
    (h : MetaListRel ResolvedTyMetaEq r₁ r₂) :
    (r₁.map (·.dynAssocValKeys)).all (fun ys => ys.all (· == .unknown)) =
      (r₂.map (·.dynAssocValKeys)).all (fun ys => ys.all (· == .unknown)) := by
  induction r₁ generalizing r₂ with
  | nil => cases r₂ with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases r₂ with
    | nil => cases h
    | cons b bs =>
      have hvk : a.dynAssocValKeys.all (· == .unknown) = b.dynAssocValKeys.all (· == .unknown) := by
        have hnorm := h.1.2.2.2.2.2.2.2.1
        cases ha : a.dynAssocValKeys.all (· == .unknown) <;>
          cases hb : b.dynAssocValKeys.all (· == .unknown)
        · rfl
        · have h1 : normDynAssocValKeys a.dynAssocValKeys = a.dynAssocValKeys := by
            simp [normDynAssocValKeys, ha]
          have h2 : normDynAssocValKeys b.dynAssocValKeys = [] := by
            simp [normDynAssocValKeys, hb]
          rw [h1, h2] at hnorm
          rw [hnorm] at ha; simp at ha
        · have h1 : normDynAssocValKeys a.dynAssocValKeys = [] := by
            simp [normDynAssocValKeys, ha]
          have h2 : normDynAssocValKeys b.dynAssocValKeys = b.dynAssocValKeys := by
            simp [normDynAssocValKeys, hb]
          rw [h1, h2] at hnorm
          rw [← hnorm] at hb; simp at hb
        · rfl
      simp only [List.map_cons, List.all_cons, hvk, ih bs h.2]

private theorem list_find?_congr_mem {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.find?_cons, h a (List.Mem.head _)]
    cases q a <;> simp [ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem list_filter_congr_mem {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, h a (List.Mem.head _)]
    cases q a <;> simp [ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem dynAssocs_all_isEmpty_norm (xs : List (List (Nat × Nat × List Nat × Option DynAssocVal))) :
    (normDynAssocs xs).all List.isEmpty = xs.all List.isEmpty := by
  unfold normDynAssocs
  split
  · symm; assumption
  · rfl

private theorem dynAssocArgKeys_all_isNone_norm (xs : List (List (Option DynTraitArgKey))) :
    (normDynAssocArgKeysList xs).all (fun ys => ys.all Option.isNone) =
      xs.all (fun ys => ys.all Option.isNone) := by
  unfold normDynAssocArgKeysList
  split
  · symm; assumption
  · rfl

mutual
  private theorem dynAssocValRel_beq_congr :
      ∀ {v₁ v₂ : DynAssocVal}, DynAssocValRel v₁ v₂ → ∀ (x : DynAssocVal),
        DynAssocVal.beq x v₁ = DynAssocVal.beq x v₂
    | .val _ p _ _ _ _ _ _ _ _ _ _, .val _ _ _ _ _ _ _ _ _ _ _ _,
      .val hda hak hvk hru hruu, .val _ px _ _ _ _ _ _ _ _ _ _ => by
      change (_ && _ && _ && _ && DynAssocVal.beqList _ _ &&
          (normDynAssocArgKeys _ == normDynAssocArgKeys _) &&
          (normDynAssocValKeys _ == normDynAssocValKeys _) && _ &&
          (_ == _ ) && (_ == _)) =
        (_ && _ && _ && _ && DynAssocVal.beqList _ _ &&
          (normDynAssocArgKeys _ == normDynAssocArgKeys _) &&
          (normDynAssocValKeys _ == normDynAssocValKeys _) && _ &&
          (_ == _) && (_ == _))
      rw [dynAssocListRel_beq_congr hda _, hak, hvk, hru, hruu]

  private theorem dynAssocOptRel_beq_congr :
      ∀ {o₁ o₂ : Option DynAssocVal}, DynAssocOptRel o₁ o₂ → ∀ (x : Option DynAssocVal),
        DynAssocVal.beqOpt x o₁ = DynAssocVal.beqOpt x o₂
    | none, none, .none, _ => rfl
    | some _, some _, .some _, none => rfl
    | some _, some _, .some hv, some x => dynAssocValRel_beq_congr hv x

  private theorem dynAssocListRel_beq_congr :
      ∀ {xs₁ xs₂ : List (Nat × Nat × List Nat × Option DynAssocVal)},
        DynAssocListRel xs₁ xs₂ → ∀ (zs : List (Nat × Nat × List Nat × Option DynAssocVal)),
          DynAssocVal.beqList zs xs₁ = DynAssocVal.beqList zs xs₂
    | [], [], .nil, [] => rfl
    | [], [], .nil, _ :: _ => rfl
    | _ :: _, _ :: _, .cons _ _, [] => rfl
    | _ :: _, _ :: _, .cons hv hr, _ :: zs => by
      simp only [DynAssocVal.beqList, dynAssocOptRel_beq_congr hv _, dynAssocListRel_beq_congr hr zs]
end

private theorem isRawUnpin_eq_of_rawMarkersOpt_eq {a b : ResolvedTy}
    (hpt : a.pointee = b.pointee) (hrm : a.rawMarkersOpt = b.rawMarkersOpt) :
    a.isRawUnpin = b.isRawUnpin ∧ a.isRawUnsafeUnpin = b.isRawUnsafeUnpin := by
  unfold ResolvedTy.rawMarkersOpt at hrm
  have hunp : a.pointee.unpin = b.pointee.unpin := congrArg PointeeInfo.unpin hpt
  cases ha : (a.isRawUnpin == a.pointee.unpin && a.isRawUnsafeUnpin == a.pointee.unpin) <;>
    cases hb : (b.isRawUnpin == b.pointee.unpin && b.isRawUnsafeUnpin == b.pointee.unpin) <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hrm
  · simp only [Option.some.injEq, Prod.mk.injEq] at hrm; exact hrm
  · cases hrm
  · cases hrm
  · simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
    exact ⟨ha.1.trans (hunp.trans hb.1.symm), ha.2.trans (hunp.trans hb.2.symm)⟩

private theorem resolvedTyMetaEq_beq_congr {a b : ResolvedTy} (h : ResolvedTyMetaEq a b)
    (x : ResolvedTy) : (x == a) = (x == b) := by
  rcases h with ⟨hty, hpt, hpo, hnt, _, hda, hak, hvk, hnk, hrm⟩
  obtain ⟨hru, hruu⟩ := isRawUnpin_eq_of_rawMarkersOpt_eq hpt hrm
  change (x.ty == a.ty && x.pointee == a.pointee && x.isPointeeOnly == a.isPointeeOnly &&
      x.nicheTree == a.nicheTree && DynAssocVal.beqList x.dynAssocs a.dynAssocs &&
      (normDynAssocArgKeys x.dynAssocArgKeys == normDynAssocArgKeys a.dynAssocArgKeys) &&
      (normDynAssocValKeys x.dynAssocValKeys == normDynAssocValKeys a.dynAssocValKeys) &&
      x.nominalKey == a.nominalKey &&
      x.isRawUnpin == a.isRawUnpin && x.isRawUnsafeUnpin == a.isRawUnsafeUnpin) =
    (x.ty == b.ty && x.pointee == b.pointee && x.isPointeeOnly == b.isPointeeOnly &&
      x.nicheTree == b.nicheTree && DynAssocVal.beqList x.dynAssocs b.dynAssocs &&
      (normDynAssocArgKeys x.dynAssocArgKeys == normDynAssocArgKeys b.dynAssocArgKeys) &&
      (normDynAssocValKeys x.dynAssocValKeys == normDynAssocValKeys b.dynAssocValKeys) &&
      x.nominalKey == b.nominalKey &&
      x.isRawUnpin == b.isRawUnpin && x.isRawUnsafeUnpin == b.isRawUnsafeUnpin)
  rw [hty, hpt, hpo, hnt, dynAssocListRel_beq_congr hda x.dynAssocs, hak, hvk, hnk, hru, hruu]

private theorem metaListRel_resolvedTyMetaEq_listBeq_congr :
    ∀ {xs ys : List ResolvedTy}, MetaListRel ResolvedTyMetaEq xs ys →
      ∀ (zs : List ResolvedTy), (zs == xs) = (zs == ys)
  | [], [], _, [] => rfl
  | [], [], _, _ :: _ => rfl
  | _ :: _, _ :: _, _, [] => rfl
  | _ :: _, _ :: _, h, z :: zs => by
    change ((z == _) && (zs == _)) = ((z == _) && (zs == _))
    rw [resolvedTyMetaEq_beq_congr h.1 z, metaListRel_resolvedTyMetaEq_listBeq_congr h.2 zs]

private theorem metaListRel_assoc_listBeq_congr :
    ∀ {xs ys : List (Nat × ResolvedTy)},
      MetaListRel (fun p q => p.1 = q.1 ∧ ResolvedTyMetaEq p.2 q.2) xs ys →
      ∀ (zs : List (Nat × ResolvedTy)), (zs == xs) = (zs == ys)
  | [], [], _, [] => rfl
  | [], [], _, _ :: _ => rfl
  | _ :: _, _ :: _, _, [] => rfl
  | _ :: _, _ :: _, h, z :: zs => by
    change ((z.1 == _ && z.2 == _) && (zs == _)) = ((z.1 == _ && z.2 == _) && (zs == _))
    rw [h.1.1, resolvedTyMetaEq_beq_congr h.1.2 z.2, metaListRel_assoc_listBeq_congr h.2 zs]

mutual
  private theorem resolvedTraitRefNoDynMetaEq_beq_congr :
      ∀ {a b : ResolvedTraitRef}, ResolvedTraitRefNoDynMetaEq a b →
        ∀ (x : ResolvedTraitRef), (x == a) = (x == b)
    | .Impl _ _ _ _, .Impl _ _ _ _, ⟨hid, hts, hcs, htrs⟩, x => by
      cases x with
      | Impl _ tsX _ trsX =>
        change (_ == _ && (tsX == _) && _ == _ && ResolvedTraitRef.beqList _ _) =
          (_ == _ && (tsX == _) && _ == _ && ResolvedTraitRef.beqList _ _)
        rw [hid, hcs, metaListRel_resolvedTyMetaEq_listBeq_congr hts tsX,
          resolvedTraitRefListNoDynMetaEq_beq_congr htrs trsX]
      | _ => rfl
    | .NoopDestruct, .NoopDestruct, _, x => by cases x <;> rfl
    | .UnknownDestruct, .UnknownDestruct, _, x => by cases x <;> rfl
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, h, x => by subst h; rfl
    | .Builtin _ _ _, .Builtin _ _ _, ⟨htid, hcc, has⟩, x => by
      cases x with
      | Builtin _ asX _ =>
        change (_ == _ && (asX == _) && _ == _) = (_ == _ && (asX == _) && _ == _)
        rw [htid, hcc, metaListRel_assoc_listBeq_congr has asX]
      | _ => rfl

  private theorem resolvedTraitRefListNoDynMetaEq_beq_congr :
      ∀ {xs ys : List ResolvedTraitRef}, ResolvedTraitRefListNoDynMetaEq xs ys →
        ∀ (zs : List ResolvedTraitRef),
          ResolvedTraitRef.beqList zs xs = ResolvedTraitRef.beqList zs ys
    | [], [], _, [] => rfl
    | [], [], _, _ :: _ => rfl
    | _ :: _, _ :: _, _, [] => rfl
    | _ :: _, _ :: _, h, z :: zs => by
      dsimp only [ResolvedTraitRef.beqList]
      have hz1 : z.beq _ = z.beq _ := resolvedTraitRefNoDynMetaEq_beq_congr h.1 z
      rw [hz1, resolvedTraitRefListNoDynMetaEq_beq_congr h.2 zs]
end

private theorem resolvedTraitRefListNoDynMetaEq_listBeq_congr :
    ∀ {xs ys : List ResolvedTraitRef}, ResolvedTraitRefListNoDynMetaEq xs ys →
      ∀ (zs : List ResolvedTraitRef), (zs == xs) = (zs == ys)
  | [], [], _, [] => rfl
  | [], [], _, _ :: _ => rfl
  | _ :: _, _ :: _, _, [] => rfl
  | _ :: _, _ :: _, h, z :: zs => by
    change ((z == _) && (zs == _)) = ((z == _) && (zs == _))
    rw [resolvedTraitRefNoDynMetaEq_beq_congr h.1 z,
      resolvedTraitRefListNoDynMetaEq_listBeq_congr h.2 zs]

mutual
  private theorem resolvedTraitRefNoDynMetaEq_destructCompat_congr :
      ∀ {a b : ResolvedTraitRef}, ResolvedTraitRefNoDynMetaEq a b →
        ∀ (x : ResolvedTraitRef), x.destructCompat a = x.destructCompat b
    | .Impl _ _ _ _, .Impl _ _ _ _, ⟨hid, hts, hcs, htrs⟩, x => by
      cases x with
      | Impl _ tsX _ trsX =>
        dsimp only [ResolvedTraitRef.destructCompat]
        rw [hid, hcs, metaListRel_resolvedTyMetaEq_listBeq_congr hts tsX,
          resolvedTraitRefListNoDynMetaEq_destructCompatList_congr htrs trsX]
      | NoopDestruct | UnknownDestruct => rfl
      | Builtin _ asX _ => cases asX <;> rfl
      | UnsupportedDynAssocBound _ | Dyn _ _ _ _ _ _ _ _ _ => rfl
    | .NoopDestruct, .NoopDestruct, _, x => by cases x <;> rfl
    | .UnknownDestruct, .UnknownDestruct, _, x => by cases x <;> rfl
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, h, x => by subst h; rfl
    | .Builtin _ as₁ _, .Builtin _ as₂ _, ⟨htid, _, has⟩, x => by
      cases x with
      | Builtin _ asX _ =>
        cases asX <;> cases as₁ with
        | nil =>
          cases as₂ with
          | cons _ _ => cases has
          | nil => dsimp only [ResolvedTraitRef.destructCompat]; rw [htid]
        | cons _ _ =>
          cases as₂ with
          | nil => cases has
          | cons _ _ =>
            dsimp only [ResolvedTraitRef.destructCompat]
            rw [htid, metaListRel_assoc_listBeq_congr has _]
      | NoopDestruct | UnknownDestruct | Impl _ _ _ _ | UnsupportedDynAssocBound _ | Dyn _ _ _ _ _ _ _ _ _ =>
        cases as₁ with
        | nil => cases as₂ with | cons _ _ => cases has | nil => rfl
        | cons _ _ => cases as₂ with | nil => cases has | cons _ _ => rfl

  private theorem resolvedTraitRefListNoDynMetaEq_destructCompatList_congr :
      ∀ {xs ys : List ResolvedTraitRef}, ResolvedTraitRefListNoDynMetaEq xs ys →
        ∀ (zs : List ResolvedTraitRef),
          ResolvedTraitRef.destructCompatList zs xs = ResolvedTraitRef.destructCompatList zs ys
    | [], [], _, [] => rfl
    | [], [], _, _ :: _ => rfl
    | _ :: _, _ :: _, _, [] => rfl
    | _ :: _, _ :: _, h, z :: zs => by
      simp only [ResolvedTraitRef.destructCompatList,
        resolvedTraitRefNoDynMetaEq_destructCompat_congr h.1 z,
        resolvedTraitRefListNoDynMetaEq_destructCompatList_congr h.2 zs]
end

private theorem list_zip_all_destructCompat_eq_destructCompatList :
    ∀ (zs xs : List ResolvedTraitRef), zs.length = xs.length →
      (zs.zip xs).all (fun (a, b) => a.destructCompat b) = ResolvedTraitRef.destructCompatList zs xs
  | [], [], _ => rfl
  | _ :: _, [], hlen => by cases hlen
  | [], _ :: _, hlen => by cases hlen
  | _ :: zs, _ :: xs, hlen => by
    simp only [List.zip_cons_cons, List.all_cons, ResolvedTraitRef.destructCompatList]
    rw [list_zip_all_destructCompat_eq_destructCompatList zs xs (Nat.succ.inj hlen)]

private theorem bool_strip_mid8 {a b : Bool}
    (h : (true && true && true && true && true && true && true && a && true && true && true && true) =
         (true && true && true && true && true && true && true && b && true && true && true && true)) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_strip_mid9 {a b : Bool}
    (h : (true && true && true && true && true && true && true && true && a && true && true && true) =
         (true && true && true && true && true && true && true && true && b && true && true && true)) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_strip_mid10 {a b : Bool}
    (h : (true && true && true && true && true && true && true && true && true && a && true && true) =
         (true && true && true && true && true && true && true && true && true && b && true && true)) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private def mkDynAssocsKeyEntry (da : List (List (Nat × Nat × List Nat × Option DynAssocVal))) : OracleEntry :=
  { declId := 0, name := "", typeArgs := [], constArgs := [],
    monoTy := .Tuple [] ⟨Size.ZERO, Align.ONE, none⟩ none,
    pointeeInfo := none, markerTraitsExact := false, typeArgDynAssocs := da }

private theorem matchesKey_dynAssocs_nil_eq (da b : List (List (Nat × Nat × List Nat × Option DynAssocVal)))
    (h : da = []) :
    (mkDynAssocsKeyEntry da).matchesKey 0 [] [] [] [] [] [] b [] [] [] [] = b.all List.isEmpty := by
  subst h
  unfold OracleEntry.matchesKey
  change (true && true && true && true && true && true && true && b.all List.isEmpty && true && true && true && true) =
    b.all List.isEmpty
  cases b.all List.isEmpty <;> rfl

private theorem matchesKey_dynAssocs_step (x : List (Nat × Nat × List Nat × Option DynAssocVal))
    (xs : List (List (Nat × Nat × List Nat × Option DynAssocVal)))
    (y : List (Nat × Nat × List Nat × Option DynAssocVal))
    (ys : List (List (Nat × Nat × List Nat × Option DynAssocVal))) :
    (mkDynAssocsKeyEntry (x :: xs)).matchesKey 0 [] [] [] [] [] [] (y :: ys) [] [] [] [] =
      (DynAssocVal.beqList x y &&
        match xs, ys with
        | [], [] => true
        | _ :: _, _ :: _ => (mkDynAssocsKeyEntry xs).matchesKey 0 [] [] [] [] [] [] ys [] [] [] []
        | _, _ => false) := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && (DynAssocVal.beqList x y && true) && true && true && true && true) =
        (DynAssocVal.beqList x y && true)
      cases DynAssocVal.beqList x y <;> rfl
    | cons _ _ =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && (DynAssocVal.beqList x y && false) && true && true && true && true) =
        (DynAssocVal.beqList x y && false)
      cases DynAssocVal.beqList x y <;> rfl
  | cons _ _ =>
    cases ys with
    | nil =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && (DynAssocVal.beqList x y && false) && true && true && true && true) =
        (DynAssocVal.beqList x y && false)
      cases DynAssocVal.beqList x y <;> rfl
    | cons y' ys' =>
      have hstrip : ∀ (a b : Bool),
          (true && true && true && true && true && true && true && (a && b) && true && true && true && true) =
            (a && (true && true && true && true && true && true && true && b && true && true && true && true)) := by
        intro a b; cases a <;> cases b <;> rfl
      exact hstrip _ _

private theorem dynAssocs_raw_match_rel_congr :
    ∀ (a : List (List (Nat × Nat × List Nat × Option DynAssocVal))) {r₁ r₂ : List ResolvedTy},
      MetaListRel ResolvedTyMetaEq r₁ r₂ →
      (mkDynAssocsKeyEntry a).matchesKey 0 [] [] [] [] [] [] (r₁.map (·.dynAssocs)) [] [] [] [] =
      (mkDynAssocsKeyEntry a).matchesKey 0 [] [] [] [] [] [] (r₂.map (·.dynAssocs)) [] [] [] []
  | [], r₁, r₂, h => by
    rw [matchesKey_dynAssocs_nil_eq [] _ rfl, matchesKey_dynAssocs_nil_eq [] _ rfl]
    exact dynAssocs_norm_isEmpty_eq r₁ r₂ h
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h => False.elim h
  | _ :: _, [], _ :: _, h => False.elim h
  | x :: xs, u :: us, v :: vs, h => by
    simp only [List.map_cons, matchesKey_dynAssocs_step]
    rw [dynAssocListRel_beq_congr h.1.2.2.2.2.2.1 x]
    cases xs with
    | nil =>
      cases us with
      | nil => cases vs with | nil => rfl | cons _ _ => cases h.2
      | cons _ _ => cases vs with | nil => cases h.2 | cons _ _ => rfl
    | cons x' xs' =>
      cases us with
      | nil => cases vs with | nil => rfl | cons _ _ => cases h.2
      | cons _ _ =>
        cases vs with
        | nil => cases h.2
        | cons _ _ => exact congrArg (_ && ·) (dynAssocs_raw_match_rel_congr (x' :: xs') h.2)

private def mkDynAssocArgKeysKeyEntry (dak : List (List (Option DynTraitArgKey))) : OracleEntry :=
  { declId := 0, name := "", typeArgs := [], constArgs := [],
    monoTy := .Tuple [] ⟨Size.ZERO, Align.ONE, none⟩ none,
    pointeeInfo := none, markerTraitsExact := false, typeArgDynAssocArgKeys := dak }

private theorem matchesKey_dynAssocArgKeys_nil_eq (dak b : List (List (Option DynTraitArgKey)))
    (h : dak = []) :
    (mkDynAssocArgKeysKeyEntry dak).matchesKey 0 [] [] [] [] [] [] [] b [] [] [] =
      b.all (fun ys => ys.all Option.isNone) := by
  subst h
  unfold OracleEntry.matchesKey
  change (true && true && true && true && true && true && true && true &&
      b.all (fun ys => ys.all Option.isNone) && true && true && true) =
    b.all (fun ys => ys.all Option.isNone)
  cases b.all (fun ys => ys.all Option.isNone) <;> rfl

private theorem matchesKey_dynAssocArgKeys_step (x : List (Option DynTraitArgKey))
    (xs : List (List (Option DynTraitArgKey)))
    (y : List (Option DynTraitArgKey))
    (ys : List (List (Option DynTraitArgKey))) :
    (mkDynAssocArgKeysKeyEntry (x :: xs)).matchesKey 0 [] [] [] [] [] [] [] (y :: ys) [] [] [] =
      ((normDynAssocArgKeys x == normDynAssocArgKeys y) &&
        match xs, ys with
        | [], [] => true
        | _ :: _, _ :: _ => (mkDynAssocArgKeysKeyEntry xs).matchesKey 0 [] [] [] [] [] [] [] ys [] [] []
        | _, _ => false) := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && true &&
          ((normDynAssocArgKeys x == normDynAssocArgKeys y) && true) && true && true && true) =
        ((normDynAssocArgKeys x == normDynAssocArgKeys y) && true)
      cases (normDynAssocArgKeys x == normDynAssocArgKeys y) <;> rfl
    | cons _ _ =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && true &&
          ((normDynAssocArgKeys x == normDynAssocArgKeys y) && false) && true && true && true) =
        ((normDynAssocArgKeys x == normDynAssocArgKeys y) && false)
      cases (normDynAssocArgKeys x == normDynAssocArgKeys y) <;> rfl
  | cons _ _ =>
    cases ys with
    | nil =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && true &&
          ((normDynAssocArgKeys x == normDynAssocArgKeys y) && false) && true && true && true) =
        ((normDynAssocArgKeys x == normDynAssocArgKeys y) && false)
      cases (normDynAssocArgKeys x == normDynAssocArgKeys y) <;> rfl
    | cons y' ys' =>
      have hstrip : ∀ (a b : Bool),
          (true && true && true && true && true && true && true && true && (a && b) && true && true && true) =
            (a && (true && true && true && true && true && true && true && true && b && true && true && true)) := by
        intro a b; cases a <;> cases b <;> rfl
      exact hstrip _ _

private theorem dynAssocArgKeys_raw_match_rel_congr :
    ∀ (a : List (List (Option DynTraitArgKey))) {r₁ r₂ : List ResolvedTy},
      MetaListRel ResolvedTyMetaEq r₁ r₂ →
      (mkDynAssocArgKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] (r₁.map (·.dynAssocArgKeys)) [] [] [] =
      (mkDynAssocArgKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] (r₂.map (·.dynAssocArgKeys)) [] [] []
  | [], r₁, r₂, h => by
    rw [matchesKey_dynAssocArgKeys_nil_eq [] _ rfl, matchesKey_dynAssocArgKeys_nil_eq [] _ rfl]
    exact dynAssocArgKeys_all_isNone_eq r₁ r₂ h
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h => False.elim h
  | _ :: _, [], _ :: _, h => False.elim h
  | x :: xs, u :: us, v :: vs, h => by
    simp only [List.map_cons, matchesKey_dynAssocArgKeys_step]
    rw [h.1.2.2.2.2.2.2.1]
    cases xs with
    | nil =>
      cases us with
      | nil => cases vs with | nil => rfl | cons _ _ => cases h.2
      | cons _ _ => cases vs with | nil => cases h.2 | cons _ _ => rfl
    | cons x' xs' =>
      cases us with
      | nil => cases vs with | nil => rfl | cons _ _ => cases h.2
      | cons _ _ =>
        cases vs with
        | nil => cases h.2
        | cons _ _ => exact congrArg (_ && ·) (dynAssocArgKeys_raw_match_rel_congr (x' :: xs') h.2)

private def mkDynAssocValKeysKeyEntry (dav : List (List NominalTyKey)) : OracleEntry :=
  { declId := 0, name := "", typeArgs := [], constArgs := [],
    monoTy := .Tuple [] ⟨Size.ZERO, Align.ONE, none⟩ none,
    pointeeInfo := none, markerTraitsExact := false, typeArgDynAssocValKeys := dav }

private theorem matchesKey_dynAssocValKeys_nil_eq (dav b : List (List NominalTyKey))
    (h : dav = []) :
    (mkDynAssocValKeysKeyEntry dav).matchesKey 0 [] [] [] [] [] [] [] [] b [] [] =
      b.all (fun ys => ys.all (· == .unknown)) := by
  subst h
  unfold OracleEntry.matchesKey
  change (true && true && true && true && true && true && true && true && true &&
      b.all (fun ys => ys.all (· == .unknown)) && true && true) =
    b.all (fun ys => ys.all (· == .unknown))
  cases b.all (fun ys => ys.all (· == .unknown)) <;> rfl

private theorem matchesKey_dynAssocValKeys_step (x : List NominalTyKey)
    (xs : List (List NominalTyKey))
    (y : List NominalTyKey)
    (ys : List (List NominalTyKey)) :
    (mkDynAssocValKeysKeyEntry (x :: xs)).matchesKey 0 [] [] [] [] [] [] [] [] (y :: ys) [] [] =
      ((normDynAssocValKeys x == normDynAssocValKeys y) &&
        match xs, ys with
        | [], [] => true
        | _ :: _, _ :: _ => (mkDynAssocValKeysKeyEntry xs).matchesKey 0 [] [] [] [] [] [] [] [] ys [] []
        | _, _ => false) := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && true && true &&
          ((normDynAssocValKeys x == normDynAssocValKeys y) && true) && true && true) =
        ((normDynAssocValKeys x == normDynAssocValKeys y) && true)
      cases (normDynAssocValKeys x == normDynAssocValKeys y) <;> rfl
    | cons _ _ =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && true && true &&
          ((normDynAssocValKeys x == normDynAssocValKeys y) && false) && true && true) =
        ((normDynAssocValKeys x == normDynAssocValKeys y) && false)
      cases (normDynAssocValKeys x == normDynAssocValKeys y) <;> rfl
  | cons _ _ =>
    cases ys with
    | nil =>
      unfold OracleEntry.matchesKey
      change (true && true && true && true && true && true && true && true && true &&
          ((normDynAssocValKeys x == normDynAssocValKeys y) && false) && true && true) =
        ((normDynAssocValKeys x == normDynAssocValKeys y) && false)
      cases (normDynAssocValKeys x == normDynAssocValKeys y) <;> rfl
    | cons y' ys' =>
      have hstrip : ∀ (a b : Bool),
          (true && true && true && true && true && true && true && true && true && (a && b) && true && true) =
            (a && (true && true && true && true && true && true && true && true && true && b && true && true)) := by
        intro a b; cases a <;> cases b <;> rfl
      exact hstrip _ _

private theorem dynAssocValKeys_raw_match_rel_congr :
    ∀ (a : List (List NominalTyKey)) {r₁ r₂ : List ResolvedTy},
      MetaListRel ResolvedTyMetaEq r₁ r₂ →
      (mkDynAssocValKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] [] (r₁.map (·.dynAssocValKeys)) [] [] =
      (mkDynAssocValKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] [] (r₂.map (·.dynAssocValKeys)) [] []
  | [], r₁, r₂, h => by
    rw [matchesKey_dynAssocValKeys_nil_eq [] _ rfl, matchesKey_dynAssocValKeys_nil_eq [] _ rfl]
    exact dynAssocValKeys_all_unknown_eq r₁ r₂ h
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h => False.elim h
  | _ :: _, [], _ :: _, h => False.elim h
  | x :: xs, u :: us, v :: vs, h => by
    simp only [List.map_cons, matchesKey_dynAssocValKeys_step]
    rw [h.1.2.2.2.2.2.2.2.1]
    cases xs with
    | nil =>
      cases us with
      | nil => cases vs with | nil => rfl | cons _ _ => cases h.2
      | cons _ _ => cases vs with | nil => cases h.2 | cons _ _ => rfl
    | cons x' xs' =>
      cases us with
      | nil => cases vs with | nil => rfl | cons _ _ => cases h.2
      | cons _ _ =>
        cases vs with
        | nil => cases h.2
        | cons _ _ => exact congrArg (_ && ·) (dynAssocValKeys_raw_match_rel_congr (x' :: xs') h.2)

private theorem oracle_lookup?_metaEq_congr (oracle : LayoutOracle) (declId : Nat)
    {rTys₁ rTys₂ : List ResolvedTy} {mConsts : List Int} {rTrs₁ rTrs₂ : List ResolvedTraitRef}
    (hTys : MetaListRel ResolvedTyMetaEq rTys₁ rTys₂)
    (hTrs : ResolvedTraitRefListNoDynMetaEq rTrs₁ rTrs₂) :
    oracle.lookup? declId (rTys₁.map (·.ty)) mConsts (rTys₁.map (·.pointee)) rTrs₁
      (rTys₁.map (·.isPointeeOnly)) (normNicheTrees (rTys₁.map (·.nicheTree)))
      (normDynAssocs (rTys₁.map (·.dynAssocs)))
      (normDynAssocArgKeysList (rTys₁.map (·.dynAssocArgKeys)))
      (rTys₁.map (·.dynAssocValKeys)) (rTys₁.map (·.nominalKey))
      (normRawMarkers (rTys₁.map ResolvedTy.rawMarkersOpt)) =
    oracle.lookup? declId (rTys₂.map (·.ty)) mConsts (rTys₂.map (·.pointee)) rTrs₂
      (rTys₂.map (·.isPointeeOnly)) (normNicheTrees (rTys₂.map (·.nicheTree)))
      (normDynAssocs (rTys₂.map (·.dynAssocs)))
      (normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys)))
      (rTys₂.map (·.dynAssocValKeys)) (rTys₂.map (·.nominalKey))
      (normRawMarkers (rTys₂.map ResolvedTy.rawMarkersOpt)) := by
  have hmTy : rTys₁.map (·.ty) = rTys₂.map (·.ty) :=
    metaListRel_map_eq (fun _ _ h => h.1) hTys
  have hmPt : rTys₁.map (·.pointee) = rTys₂.map (·.pointee) :=
    metaListRel_map_eq (fun _ _ h => h.2.1) hTys
  have hmPo : rTys₁.map (·.isPointeeOnly) = rTys₂.map (·.isPointeeOnly) :=
    metaListRel_map_eq (fun _ _ h => h.2.2.1) hTys
  have hmNt : rTys₁.map (·.nicheTree) = rTys₂.map (·.nicheTree) :=
    metaListRel_map_eq (fun _ _ h => h.2.2.2.1) hTys
  have hmNk : rTys₁.map (·.nominalKey) = rTys₂.map (·.nominalKey) :=
    metaListRel_map_eq (fun _ _ h => h.2.2.2.2.2.2.2.2.1) hTys
  have hmRm : rTys₁.map ResolvedTy.rawMarkersOpt = rTys₂.map ResolvedTy.rawMarkersOpt :=
    metaListRel_map_eq (fun _ _ h => h.2.2.2.2.2.2.2.2.2) hTys
  have hlenTr : rTrs₁.length = rTrs₂.length := resolvedTraitRefListNoDynMetaEq_length_eq hTrs
  have hdaAllEq : (rTys₁.map (·.dynAssocs)).all List.isEmpty = (rTys₂.map (·.dynAssocs)).all List.isEmpty :=
    dynAssocs_norm_isEmpty_eq rTys₁ rTys₂ hTys
  have hdakAllEq : (rTys₁.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone) =
      (rTys₂.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone) :=
    dynAssocArgKeys_all_isNone_eq rTys₁ rTys₂ hTys
  have hdaMatch : ∀ (a : List (List (Nat × Nat × List Nat × Option DynAssocVal))),
      (mkDynAssocsKeyEntry a).matchesKey 0 [] [] [] [] [] [] (normDynAssocs (rTys₁.map (·.dynAssocs))) [] [] [] [] =
      (mkDynAssocsKeyEntry a).matchesKey 0 [] [] [] [] [] [] (normDynAssocs (rTys₂.map (·.dynAssocs))) [] [] [] [] := by
    intro a
    cases ha_all : (rTys₁.map (·.dynAssocs)).all List.isEmpty
    · have hb_all : (rTys₂.map (·.dynAssocs)).all List.isEmpty = false := by rw [← hdaAllEq, ha_all]
      have hn1 : normDynAssocs (rTys₁.map (·.dynAssocs)) = rTys₁.map (·.dynAssocs) := by
        simp [normDynAssocs, ha_all]
      have hn2 : normDynAssocs (rTys₂.map (·.dynAssocs)) = rTys₂.map (·.dynAssocs) := by
        simp [normDynAssocs, hb_all]
      rw [hn1, hn2]
      exact dynAssocs_raw_match_rel_congr a hTys
    · have hb_all : (rTys₂.map (·.dynAssocs)).all List.isEmpty = true := by rw [← hdaAllEq, ha_all]
      have hn1 : normDynAssocs (rTys₁.map (·.dynAssocs)) = [] := by simp [normDynAssocs, ha_all]
      have hn2 : normDynAssocs (rTys₂.map (·.dynAssocs)) = [] := by simp [normDynAssocs, hb_all]
      rw [hn1, hn2]
  have hdakMatch : ∀ (a : List (List (Option DynTraitArgKey))),
      (mkDynAssocArgKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] (normDynAssocArgKeysList (rTys₁.map (·.dynAssocArgKeys))) [] [] [] =
      (mkDynAssocArgKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] (normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys))) [] [] [] := by
    intro a
    cases ha_all : (rTys₁.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone)
    · have hb_all : (rTys₂.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone) = false := by
        rw [← hdakAllEq, ha_all]
      have hn1 : normDynAssocArgKeysList (rTys₁.map (·.dynAssocArgKeys)) = rTys₁.map (·.dynAssocArgKeys) := by
        simp [normDynAssocArgKeysList, ha_all]
      have hn2 : normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys)) = rTys₂.map (·.dynAssocArgKeys) := by
        simp [normDynAssocArgKeysList, hb_all]
      rw [hn1, hn2]
      exact dynAssocArgKeys_raw_match_rel_congr a hTys
    · have hb_all : (rTys₂.map (·.dynAssocArgKeys)).all (fun ys => ys.all Option.isNone) = true := by
        rw [← hdakAllEq, ha_all]
      have hn1 : normDynAssocArgKeysList (rTys₁.map (·.dynAssocArgKeys)) = [] := by
        simp [normDynAssocArgKeysList, ha_all]
      have hn2 : normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys)) = [] := by
        simp [normDynAssocArgKeysList, hb_all]
      rw [hn1, hn2]
  have hmatchKey : ∀ e ∈ oracle.entries,
      e.matchesKey declId (rTys₁.map (·.ty)) mConsts (rTys₁.map (·.pointee)) rTrs₁
        (rTys₁.map (·.isPointeeOnly)) (normNicheTrees (rTys₁.map (·.nicheTree)))
        (normDynAssocs (rTys₁.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys₁.map (·.dynAssocArgKeys)))
        (rTys₁.map (·.dynAssocValKeys)) (rTys₁.map (·.nominalKey))
        (normRawMarkers (rTys₁.map ResolvedTy.rawMarkersOpt)) =
      e.matchesKey declId (rTys₂.map (·.ty)) mConsts (rTys₂.map (·.pointee)) rTrs₂
        (rTys₂.map (·.isPointeeOnly)) (normNicheTrees (rTys₂.map (·.nicheTree)))
        (normDynAssocs (rTys₂.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys)))
        (rTys₂.map (·.dynAssocValKeys)) (rTys₂.map (·.nominalKey))
        (normRawMarkers (rTys₂.map ResolvedTy.rawMarkersOpt)) := by
    intro e he
    unfold OracleEntry.matchesKey
    rw [hmTy, hmPt, hmPo, hmNt, hmNk, hmRm,
      resolvedTraitRefListNoDynMetaEq_listBeq_congr hTrs e.resolvedTraitArgs]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            exact bool_strip_mid8 (hdaMatch e.typeArgDynAssocs)
          · exact bool_strip_mid9 (hdakMatch e.typeArgDynAssocArgKeys)
        · exact bool_strip_mid10 (dynAssocValKeys_raw_match_rel_congr e.typeArgDynAssocValKeys hTys)
  have hmatchCompat : ∀ e ∈ oracle.entries,
      e.matchesKeyDestructCompat declId (rTys₁.map (·.ty)) mConsts (rTys₁.map (·.pointee)) rTrs₁
        (rTys₁.map (·.isPointeeOnly)) (normNicheTrees (rTys₁.map (·.nicheTree)))
        (normDynAssocs (rTys₁.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys₁.map (·.dynAssocArgKeys)))
        (rTys₁.map (·.dynAssocValKeys)) (rTys₁.map (·.nominalKey))
        (normRawMarkers (rTys₁.map ResolvedTy.rawMarkersOpt)) =
      e.matchesKeyDestructCompat declId (rTys₂.map (·.ty)) mConsts (rTys₂.map (·.pointee)) rTrs₂
        (rTys₂.map (·.isPointeeOnly)) (normNicheTrees (rTys₂.map (·.nicheTree)))
        (normDynAssocs (rTys₂.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys)))
        (rTys₂.map (·.dynAssocValKeys)) (rTys₂.map (·.nominalKey))
        (normRawMarkers (rTys₂.map ResolvedTy.rawMarkersOpt)) := by
    intro e he
    unfold OracleEntry.matchesKeyDestructCompat
    rw [hmTy, hmPt, hmPo, hmNt, hmNk, hmRm, hlenTr]
    have hzip : ((e.resolvedTraitArgs.length == rTrs₂.length &&
          (e.resolvedTraitArgs.zip rTrs₁).all (fun (a, b) => a.destructCompat b)) =
        (e.resolvedTraitArgs.length == rTrs₂.length &&
          (e.resolvedTraitArgs.zip rTrs₂).all (fun (a, b) => a.destructCompat b))) := by
      cases hlen : (e.resolvedTraitArgs.length == rTrs₂.length)
      · simp
      · simp only [Bool.true_and, beq_iff_eq] at hlen ⊢
        rw [list_zip_all_destructCompat_eq_destructCompatList e.resolvedTraitArgs rTrs₁ (hlen.trans hlenTr.symm),
            list_zip_all_destructCompat_eq_destructCompatList e.resolvedTraitArgs rTrs₂ hlen]
        exact resolvedTraitRefListNoDynMetaEq_destructCompatList_congr hTrs e.resolvedTraitArgs
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · rw [hzip]
            · exact bool_strip_mid8 (hdaMatch e.typeArgDynAssocs)
          · exact bool_strip_mid9 (hdakMatch e.typeArgDynAssocArgKeys)
        · exact bool_strip_mid10 (dynAssocValKeys_raw_match_rel_congr e.typeArgDynAssocValKeys hTys)
  unfold LayoutOracle.lookup?
  rw [list_find?_congr_mem hmatchKey, list_filter_congr_mem hmatchCompat]

private theorem selfId_matchSelf_metaEq (bundle : PolyBundle) (tid : Nat)
    {a b : ResolvedTraitRef} (hab : ResolvedTraitRefNoDynMetaEq a b) :
    let matchSelf : ResolvedTraitRef → Option ResolvedTraitRef
      | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
      | tr@(.Impl implId _ _ _) =>
        match findTraitImpl? bundle implId with
        | .ok timpl => if timpl.traitId == tid then some tr else none
        | .error _ => none
      | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
      | _ => none
    match matchSelf a, matchSelf b with
    | some x, some y => ResolvedTraitRefNoDynMetaEq x y
    | none, none => True
    | _, _ => False := by
  intro matchSelf
  cases a with
  | Dyn _ _ _ _ _ _ _ _ _ => cases b <;> exact False.elim hab
  | NoopDestruct => cases b <;> first | exact False.elim hab | exact trivial
  | UnknownDestruct => cases b <;> first | exact False.elim hab | exact trivial
  | UnsupportedDynAssocBound _ => cases b <;> first | exact False.elim hab | exact trivial
  | Impl implId _ _ _ =>
    cases b with
    | Impl _ _ _ _ =>
      obtain ⟨rfl, hrest⟩ := hab
      dsimp only [matchSelf]
      cases findTraitImpl? bundle implId with
      | error _ => exact trivial
      | ok timpl =>
        by_cases htid : (timpl.traitId == tid) = true
        · simp only [htid, ↓reduceIte]; exact ⟨rfl, hrest⟩
        · simp only [htid, Bool.false_eq_true, ↓reduceIte]
    | _ => exact False.elim hab
  | Builtin bTid _ _ =>
    cases b with
    | Builtin _ _ _ =>
      obtain ⟨rfl, hrest⟩ := hab
      dsimp only [matchSelf]
      by_cases htid : (bTid == tid) = true
      · simp only [htid, ↓reduceIte]; exact ⟨rfl, hrest⟩
      · simp only [htid, Bool.false_eq_true, ↓reduceIte]
    | _ => exact False.elim hab

private theorem selfId_findSome_metaEq (bundle : PolyBundle) (tid : Nat)
    {trs₁ trs₂ : List ResolvedTraitRef}
    (htrs : ResolvedTraitRefListNoDynMetaEq trs₁ trs₂) :
    let matchSelf : ResolvedTraitRef → Option ResolvedTraitRef
      | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
      | tr@(.Impl implId _ _ _) =>
        match findTraitImpl? bundle implId with
        | .ok timpl => if timpl.traitId == tid then some tr else none
        | .error _ => none
      | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
      | _ => none
    match trs₁.findSome? matchSelf, trs₂.findSome? matchSelf with
    | some a, some b => ResolvedTraitRefNoDynMetaEq a b
    | none, none => True
    | _, _ => False := by
  intro matchSelf
  induction trs₁ generalizing trs₂ with
  | nil =>
    cases trs₂ with
    | nil => simp
    | cons _ _ => cases htrs
  | cons a as ih =>
    cases trs₂ with
    | nil => cases htrs
    | cons b bs =>
      simp only [List.findSome?_cons]
      have hhd := selfId_matchSelf_metaEq bundle tid htrs.1
      change (match matchSelf a, matchSelf b with
        | some x, some y => ResolvedTraitRefNoDynMetaEq x y
        | none, none => True
        | _, _ => False) at hhd
      cases hm₁ : matchSelf a <;> cases hm₂ : matchSelf b <;> rw [hm₁, hm₂] at hhd
      · exact ih htrs.2
      · exact False.elim hhd
      · exact False.elim hhd
      · exact hhd

private theorem selfId_result_metaEq (bundle : PolyBundle) (tid : Nat)
    {env₁ env₂ : MonoEnv} (henv : MonoEnvMetaEq env₁ env₂) :
    let matchSelf : ResolvedTraitRef → Option ResolvedTraitRef
      | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
      | tr@(.Impl implId _ _ _) =>
        match findTraitImpl? bundle implId with
        | .ok timpl => if timpl.traitId == tid then some tr else none
        | .error _ => none
      | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
      | _ => none
    ExceptRel ResolvedTraitRefNoDynMetaEq
      (match env₁.selfTraitRef? with
       | some selfTr =>
         match matchSelf selfTr with
         | some tr => pure tr
         | none => pure (.Builtin tid)
       | none =>
         match env₁.traitArgs.findSome? matchSelf with
         | some tr => pure tr
         | none => pure (.Builtin tid))
      (match env₂.selfTraitRef? with
       | some selfTr =>
         match matchSelf selfTr with
         | some tr => pure tr
         | none => pure (.Builtin tid)
       | none =>
         match env₂.traitArgs.findSome? matchSelf with
         | some tr => pure tr
         | none => pure (.Builtin tid)) := by
  intro matchSelf
  have hst := henv.2.2.2
  cases hs₁ : env₁.selfTraitRef? with
  | none =>
    cases hs₂ : env₂.selfTraitRef? with
    | none =>
      have hf := selfId_findSome_metaEq bundle tid henv.2.2.1
      change (match env₁.traitArgs.findSome? matchSelf, env₂.traitArgs.findSome? matchSelf with
        | some a, some b => ResolvedTraitRefNoDynMetaEq a b
        | none, none => True
        | _, _ => False) at hf
      cases hm₁ : env₁.traitArgs.findSome? matchSelf <;>
        cases hm₂ : env₂.traitArgs.findSome? matchSelf <;> rw [hm₁, hm₂] at hf
      · exact ⟨rfl, rfl, trivial⟩
      · exact False.elim hf
      · exact False.elim hf
      · exact hf
    | some _ => rw [hs₁, hs₂] at hst; exact False.elim hst
  | some self₁ =>
    cases hs₂ : env₂.selfTraitRef? with
    | none => rw [hs₁, hs₂] at hst; exact False.elim hst
    | some self₂ =>
      rw [hs₁, hs₂] at hst
      have hm := selfId_matchSelf_metaEq bundle tid hst
      change (match matchSelf self₁, matchSelf self₂ with
        | some x, some y => ResolvedTraitRefNoDynMetaEq x y
        | none, none => True
        | _, _ => False) at hm
      change ExceptRel ResolvedTraitRefNoDynMetaEq
        (match matchSelf self₁ with | some tr => pure tr | none => pure (.Builtin tid))
        (match matchSelf self₂ with | some tr => pure tr | none => pure (.Builtin tid))
      cases hm₁ : matchSelf self₁ <;> cases hm₂ : matchSelf self₂ <;> rw [hm₁, hm₂] at hm
      · exact ⟨rfl, rfl, trivial⟩
      · exact False.elim hm
      · exact False.elim hm
      · exact hm

private theorem builtin_assoc_find?_metaEq (assocId : Nat)
    {as₁ as₂ : List (Nat × ResolvedTy)}
    (has : MetaListRel (fun p q => p.1 = q.1 ∧ ResolvedTyMetaEq p.2 q.2) as₁ as₂) :
    match as₁.find? (fun p => p.1 == assocId), as₂.find? (fun p => p.1 == assocId) with
    | some p₁, some p₂ => p₁.1 = p₂.1 ∧ ResolvedTyMetaEq p₁.2 p₂.2
    | none, none => True
    | _, _ => False := by
  induction as₁ generalizing as₂ with
  | nil =>
    cases as₂ with
    | nil => simp
    | cons _ _ => cases has
  | cons a as ih =>
    cases as₂ with
    | nil => cases has
    | cons b bs =>
      simp only [List.find?_cons]
      rw [has.1.1]
      cases (b.1 == assocId) with
      | true => exact has.1
      | false => exact ih has.2

private theorem builtin_filterMap_metaEq
    (assocTypes : List (Nat × PolyTyId))
    (f₁ f₂ : PolyTyId → Bool → Except String ResolvedTy)
    (hf : ∀ pid b, ExceptRel ResolvedTyMetaEq (f₁ pid b) (f₂ pid b)) :
    MetaListRel (fun p q => p.1 = q.1 ∧ ResolvedTyMetaEq p.2 q.2)
      (assocTypes.filterMap fun x =>
        match f₁ x.2 false with
        | .ok r => some (x.1, r)
        | .error _ =>
          match f₁ x.2 true with
          | .ok r => some (x.1, r)
          | .error _ => none)
      (assocTypes.filterMap fun x =>
        match f₂ x.2 false with
        | .ok r => some (x.1, r)
        | .error _ =>
          match f₂ x.2 true with
          | .ok r => some (x.1, r)
          | .error _ => none) := by
  induction assocTypes with
  | nil => simp [MetaListRel]
  | cons hd tl ih =>
    rcases hd with ⟨aid, pty⟩
    simp only [List.filterMap_cons]
    have hF := hf pty false
    have hT := hf pty true
    cases h₁ : f₁ pty false <;> cases h₂ : f₂ pty false <;> rw [h₁, h₂] at hF
    · cases h₁t : f₁ pty true <;> cases h₂t : f₂ pty true <;> rw [h₁t, h₂t] at hT
      · exact ih
      · cases hT
      · cases hT
      · exact ⟨⟨rfl, hT⟩, ih⟩
    · cases hF
    · cases hF
    · exact ⟨⟨rfl, hF⟩, ih⟩

private theorem evalSizedTypePropInt?_metaEq (T : Type) [Target T] (name : String)
    {implTys₁ implTys₂ : List ResolvedTy} (expectedTy : Ty)
    (h : MetaListRel ResolvedTyMetaEq implTys₁ implTys₂) :
    evalSizedTypePropInt? T name implTys₁ expectedTy = evalSizedTypePropInt? T name implTys₂ expectedTy := by
  cases implTys₁ with
  | nil => cases implTys₂ with | nil => rfl | cons _ _ => cases h
  | cons r₁ rs₁ =>
    cases implTys₂ with
    | nil => cases h
    | cons r₂ rs₂ =>
      simp only [evalSizedTypePropInt?, h.1.2.1]

private theorem getTraitRefDef?_mem_list {bundle : PolyBundle} {id : TraitRefId} {tr : PolyTraitRefDef}
    (h : getTraitRefDef? bundle id = .ok tr) : tr ∈ bundle.traitRefs.toList := by
  unfold getTraitRefDef? at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Array.getElem_mem_toList (by assumption)
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem exceptRel_refl_eq {α : Type} (x : Except String α) : ExceptRel Eq x x := by
  cases x with
  | error _ => trivial
  | ok a => rfl

private theorem metaListRel_eq_eq {α : Type} : ∀ {xs ys : List α}, MetaListRel Eq xs ys → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | _ :: _, _ :: _, h => by rw [h.1, metaListRel_eq_eq h.2]

private theorem exceptRel_of_isError {α : Type} {R : α → α → Prop}
    {x₁ x₂ : Except String α} (h₁ : ∃ e₁, x₁ = .error e₁) (h₂ : ∃ e₂, x₂ = .error e₂) :
    ExceptRel R x₁ x₂ := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  trivial

private theorem except_isError_bind {α β : Type} {x : Except String α}
    {k : α → Except String β} (hk : ∀ a, ∃ e, k a = .error e) :
    ∃ e, (x >>= k) = .error e := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact hk a

private theorem metaEq_constInt_step {T : Type} [Target T] {bundle : PolyBundle} {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (env₁ env₂ : MonoEnv) (c : PolyConst) (henv : MonoEnvMetaEq env₁ env₂) :
    ExceptRel Eq (resolveConstInt? T bundle env₁ c (fuel' + 1))
      (resolveConstInt? T bundle env₂ c (fuel' + 1)) := by
  unfold resolveConstInt?
  cases c with
  | Bool b | Int _ _ => exact rfl
  | Var depth id =>
    dsimp only
    split
    · exact exceptRel_refl_err Eq _
    · rw [henv.2.1]
      exact exceptRel_refl_eq _
  | SizeOf pty =>
    dsimp only
    refine exceptRel_bind (ihP env₁ env₂ pty false true true henv) ?_
    intro r₁ r₂ hr
    rw [hr.2.1]
    exact exceptRel_refl_eq _
  | AlignOf pty =>
    dsimp only
    refine exceptRel_bind (ihP env₁ env₂ pty false true true henv) ?_
    intro r₁ r₂ hr
    rw [hr.2.1]
    exact exceptRel_refl_eq _
  | OffsetOf adtTy variantIdx? fieldIdx =>
    dsimp only
    refine exceptRel_bind (ihP env₁ env₂ adtTy false true true henv) ?_
    intro r₁ r₂ hr
    rw [hr.1]
    exact exceptRel_refl_eq _
  | TraitConst trId cid =>
    dsimp only
    refine exceptRel_bind (ihTr env₁ env₂ trId henv) ?_
    intro tr₁ tr₂ htr
    cases tr₁ <;> cases tr₂ <;> first | exact False.elim htr | dsimp only
    · obtain ⟨rfl, hts, rfl, htrs⟩ := htr
      refine exceptRel_bind (exceptRel_refl_eq (findTraitImpl? bundle _)) ?_
      intro timpl _ rfl
      cases timpl.consts.find? (fun p => p.1 == cid) with
      | none => exact exceptRel_refl_err Eq _
      | some p =>
        dsimp only
        cases bundle.globals.find? (·.id == p.2.declId) with
        | none => exact exceptRel_refl_err Eq _
        | some g =>
          dsimp only
          refine exceptRel_bind (exceptRel_forIn_append ResolvedTyMetaEq p.2.typeArgs
            (fun t => resolvePoly? T bundle { tyArgs := _, constArgs := _, traitArgs := _ } t true fuel')
            (fun t => resolvePoly? T bundle { tyArgs := _, constArgs := _, traitArgs := _ } t true fuel')
            (fun t _ => ihP _ _ t true true true ⟨hts, rfl, htrs, trivial⟩) [] [] trivial) ?_
          intro gTys₁ gTys₂ hgTys
          refine exceptRel_bind (exceptRel_forIn_append Eq p.2.constArgs
            (fun c => resolveConstInt? T bundle { tyArgs := _, constArgs := _, traitArgs := _ } c fuel')
            (fun c => resolveConstInt? T bundle { tyArgs := _, constArgs := _, traitArgs := _ } c fuel')
            (fun c _ => ihC _ _ c ⟨hts, rfl, htrs, trivial⟩) [] [] trivial) ?_
          intro gConsts₁ gConsts₂ hgConsts
          have hgConstsEq := metaListRel_eq_eq hgConsts
          subst hgConstsEq
          refine exceptRel_bind (exceptRel_forIn_append_tr p.2.traitRefs
            (fun tr => resolveTraitRef? T bundle { tyArgs := _, constArgs := _, traitArgs := _ } tr fuel')
            (fun tr => resolveTraitRef? T bundle { tyArgs := _, constArgs := _, traitArgs := _ } tr fuel')
            (fun tr _ => ihTr _ _ tr ⟨hts, rfl, htrs, trivial⟩) [] [] trivial) ?_
          intro gTrs₁ gTrs₂ hgTrs
          cases g.bytes with
          | none =>
            dsimp only
            split
            · exact exceptRel_refl_err Eq _
            · refine exceptRel_bind (ihP { tyArgs := gTys₁, constArgs := gConsts₁, traitArgs := gTrs₁ }
                { tyArgs := gTys₂, constArgs := gConsts₁, traitArgs := gTrs₂ }
                g.ty false true true ⟨hgTys, rfl, hgTrs, trivial⟩) ?_
              intro gr₁ gr₂ hgr
              rw [hgr.1, evalSizedTypePropInt?_metaEq T g.name gr₂.ty hts]
              exact exceptRel_refl_eq _
          | some bytes =>
            dsimp only
            split
            · exact exceptRel_refl_err Eq _
            · refine exceptRel_bind (ihP { tyArgs := gTys₁, constArgs := gConsts₁, traitArgs := gTrs₁ }
                { tyArgs := gTys₂, constArgs := gConsts₁, traitArgs := gTrs₂ }
                g.ty false true true ⟨hgTys, rfl, hgTrs, trivial⟩) ?_
              intro gr₁ gr₂ hgr
              rw [hgr.1]
              exact exceptRel_refl_eq _
    · exact exceptRel_refl_err Eq _
    · exact exceptRel_refl_err Eq _
    · obtain rfl := htr; exact exceptRel_refl_err Eq _
    · exact exceptRel_err Eq _ _
  | _ => exact exceptRel_refl_err Eq _

private theorem metaKind_underArgs_step {T : Type} [Target T] {bundle : PolyBundle} {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihM : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveMetaKind? T bundle env₁ id fuel') (resolveMetaKind? T bundle env₂ id fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (env₁ env₂ : MonoEnv) (henv : MonoEnvMetaEq env₁ env₂)
    (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId) (inner : PolyTyId) :
    ExceptRel Eq
      (do
        match ← getPolyTy? bundle inner with
        | .TypeVar 0 vid =>
          match tArgs[vid]? with
          | some argId => resolveMetaKind? T bundle env₁ argId fuel'
          | none => throw s!"missing type arg {vid} while resolving pointer metadata"
        | .Slice _ => return .ElementCount
        | .DynTrait tid _ _ _ _ => return .VTablePointer ⟨mkName tid⟩
        | _ =>
          let mut rTys : List ResolvedTy := []
          for t in tArgs do
            match resolvePoly? T bundle env₁ t true fuel' with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              let mk ← resolveMetaKind? T bundle env₁ t fuel'
              let lay : LayoutStrategy := match mk with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              rTys := rTys ++ [{ ty := MiniRust.Poly.unitTy, pointee := { layout := lay, inhabited := true, unsafe_cells := cells, freeze := true, unpin := true }, isPointeeOnly := true }]
          let mut mConsts : List Int := []
          for c in cArgs do
            mConsts := mConsts ++ [← resolveConstInt? T bundle env₁ c fuel']
          let mut rTraits : List ResolvedTraitRef := []
          for tr in trArgs do
            rTraits := rTraits ++ [← resolveTraitRef? T bundle env₁ tr fuel']
          resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel')
      (do
        match ← getPolyTy? bundle inner with
        | .TypeVar 0 vid =>
          match tArgs[vid]? with
          | some argId => resolveMetaKind? T bundle env₂ argId fuel'
          | none => throw s!"missing type arg {vid} while resolving pointer metadata"
        | .Slice _ => return .ElementCount
        | .DynTrait tid _ _ _ _ => return .VTablePointer ⟨mkName tid⟩
        | _ =>
          let mut rTys : List ResolvedTy := []
          for t in tArgs do
            match resolvePoly? T bundle env₂ t true fuel' with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              let mk ← resolveMetaKind? T bundle env₂ t fuel'
              let lay : LayoutStrategy := match mk with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              rTys := rTys ++ [{ ty := MiniRust.Poly.unitTy, pointee := { layout := lay, inhabited := true, unsafe_cells := cells, freeze := true, unpin := true }, isPointeeOnly := true }]
          let mut mConsts : List Int := []
          for c in cArgs do
            mConsts := mConsts ++ [← resolveConstInt? T bundle env₂ c fuel']
          let mut rTraits : List ResolvedTraitRef := []
          for tr in trArgs do
            rTraits := rTraits ++ [← resolveTraitRef? T bundle env₂ tr fuel']
          resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel') := by
  refine exceptRel_bind (exceptRel_refl_eq (getPolyTy? bundle inner)) ?_
  intro pin _ rfl
  have hbody : ExceptRel Eq
      (do
        let mut rTys : List ResolvedTy := []
        for t in tArgs do
          match resolvePoly? T bundle env₁ t true fuel' with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            let mk ← resolveMetaKind? T bundle env₁ t fuel'
            let lay : LayoutStrategy := match mk with
              | .None => .Sized Size.ZERO Align.ONE
              | .ElementCount => .Slice Size.ZERO Align.ONE
              | .VTablePointer tn => .TraitObject tn
            let cells : UnsafeCellStrategy := match mk with
              | .None => .Sized []
              | .ElementCount => .Slice []
              | .VTablePointer _ => .TraitObject
            rTys := rTys ++ [{ ty := MiniRust.Poly.unitTy, pointee := { layout := lay, inhabited := true, unsafe_cells := cells, freeze := true, unpin := true }, isPointeeOnly := true }]
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env₁ c fuel']
        let mut rTraits : List ResolvedTraitRef := []
        for tr in trArgs do
          rTraits := rTraits ++ [← resolveTraitRef? T bundle env₁ tr fuel']
        resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel')
      (do
        let mut rTys : List ResolvedTy := []
        for t in tArgs do
          match resolvePoly? T bundle env₂ t true fuel' with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            let mk ← resolveMetaKind? T bundle env₂ t fuel'
            let lay : LayoutStrategy := match mk with
              | .None => .Sized Size.ZERO Align.ONE
              | .ElementCount => .Slice Size.ZERO Align.ONE
              | .VTablePointer tn => .TraitObject tn
            let cells : UnsafeCellStrategy := match mk with
              | .None => .Sized []
              | .ElementCount => .Slice []
              | .VTablePointer _ => .TraitObject
            rTys := rTys ++ [{ ty := MiniRust.Poly.unitTy, pointee := { layout := lay, inhabited := true, unsafe_cells := cells, freeze := true, unpin := true }, isPointeeOnly := true }]
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env₂ c fuel']
        let mut rTraits : List ResolvedTraitRef := []
        for tr in trArgs do
          rTraits := rTraits ++ [← resolveTraitRef? T bundle env₂ tr fuel']
        resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel') := by
    have htLoop : ∀ (xs : List PolyTyId) acc₁ acc₂, MetaListRel ResolvedTyMetaEq acc₁ acc₂ →
        ExceptRel (MetaListRel ResolvedTyMetaEq)
          (forIn xs acc₁ (fun t acc =>
            match resolvePoly? T bundle env₁ t true fuel' with
            | .ok r => pure (.yield (acc ++ [r]))
            | .error _ => do
              let mk ← resolveMetaKind? T bundle env₁ t fuel'
              let lay : LayoutStrategy := match mk with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              pure (.yield (acc ++ [{ ty := MiniRust.Poly.unitTy, pointee := { layout := lay, inhabited := true, unsafe_cells := cells, freeze := true, unpin := true }, isPointeeOnly := true }]))))
          (forIn xs acc₂ (fun t acc =>
            match resolvePoly? T bundle env₂ t true fuel' with
            | .ok r => pure (.yield (acc ++ [r]))
            | .error _ => do
              let mk ← resolveMetaKind? T bundle env₂ t fuel'
              let lay : LayoutStrategy := match mk with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              pure (.yield (acc ++ [{ ty := MiniRust.Poly.unitTy, pointee := { layout := lay, inhabited := true, unsafe_cells := cells, freeze := true, unpin := true }, isPointeeOnly := true }])))) := by
      intro xs
      induction xs with
      | nil => intro acc₁ acc₂ hacc; exact hacc
      | cons t ts ihs =>
        intro acc₁ acc₂ hacc
        simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
        have hp := ihP env₁ env₂ t true true true henv
        cases h₁ : resolvePoly? T bundle env₁ t true fuel' <;>
          cases h₂ : resolvePoly? T bundle env₂ t true fuel' <;> rw [h₁, h₂] at hp <;> dsimp only
        · have hm := ihM env₁ env₂ t henv
          cases hm₁ : resolveMetaKind? T bundle env₁ t fuel' <;>
            cases hm₂ : resolveMetaKind? T bundle env₂ t fuel' <;> rw [hm₁, hm₂] at hm <;> dsimp only
          · exact hm
          · cases hm
          · cases hm
          · subst hm
            exact ihs _ _ (metaListRel_append hacc ⟨resolvedTyMetaEq_refl _, trivial⟩)
        · cases hp
        · cases hp
        · exact ihs _ _ (metaListRel_append hacc ⟨hp, trivial⟩)
    refine exceptRel_bind (htLoop tArgs [] [] trivial) ?_
    intro rTys₁ rTys₂ hrTys
    refine exceptRel_bind (exceptRel_forIn_append Eq cArgs (fun c => resolveConstInt? T bundle env₁ c fuel')
      (fun c => resolveConstInt? T bundle env₂ c fuel') (fun c _ => ihC env₁ env₂ c henv) [] [] trivial) ?_
    intro mc₁ mc₂ hmc
    have hmcEq := metaListRel_eq_eq hmc
    subst hmcEq
    refine exceptRel_bind (exceptRel_forIn_append_tr trArgs (fun tr => resolveTraitRef? T bundle env₁ tr fuel')
      (fun tr => resolveTraitRef? T bundle env₂ tr fuel') (fun tr _ => ihTr env₁ env₂ tr henv) [] [] trivial) ?_
    intro rTrs₁ rTrs₂ hrTrs
    exact ihM _ _ inner ⟨hrTys, rfl, hrTrs, trivial⟩
  cases pin with
  | TypeVar depth vid =>
    cases depth with
    | zero =>
      change ExceptRel Eq
        (match tArgs[vid]? with
         | some argId => resolveMetaKind? T bundle env₁ argId fuel'
         | none => throw s!"missing type arg {vid} while resolving pointer metadata")
        (match tArgs[vid]? with
         | some argId => resolveMetaKind? T bundle env₂ argId fuel'
         | none => throw s!"missing type arg {vid} while resolving pointer metadata")
      cases tArgs[vid]? with
      | none => exact exceptRel_refl_err Eq _
      | some argId => exact ihM env₁ env₂ argId henv
    | succ _ => exact hbody
  | Slice _ => exact rfl
  | DynTrait _ _ _ _ => exact rfl
  | _ => exact hbody

private theorem metaEq_metaKind_step {T : Type} [Target T] {bundle : PolyBundle} {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihM : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveMetaKind? T bundle env₁ id fuel') (resolveMetaKind? T bundle env₂ id fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (env₁ env₂ : MonoEnv) (id : PolyTyId) (henv : MonoEnvMetaEq env₁ env₂) :
    ExceptRel Eq (resolveMetaKind? T bundle env₁ id (fuel' + 1))
      (resolveMetaKind? T bundle env₂ id (fuel' + 1)) := by
  unfold resolveMetaKind?
  dsimp only
  refine exceptRel_bind (exceptRel_refl_eq (getPolyTy? bundle id)) ?_
  intro pty _ rfl
  cases pty with
  | Slice _ | DynTrait _ _ _ _ | Int _ | Bool | Char | RawByte | Ref _ _ | Box _ _
  | RawPtr _ | FnDef | FnPtr | Never | Array _ _ | PtrMetadata _ | DynMetadata _ | VTablePtr _ =>
    exact rfl
  | Unsupported _ => exact exceptRel_refl_err Eq _
  | Pattern base _ => exact ihM env₁ env₂ base henv
  | TypeVar depth vid =>
    dsimp only
    split
    · exact exceptRel_refl_err Eq _
    · have hrel := metaListRel_getElem?_rel henv.1 vid
      cases h₁ : env₁.tyArgs[vid]? <;> cases h₂ : env₂.tyArgs[vid]? <;> rw [h₁, h₂] at hrel
      · exact exceptRel_refl_err Eq _
      · cases hrel
      · cases hrel
      · simp only [hrel.2.1]; exact rfl
  | TraitType trId assocId extraTys extraConsts extraTrs =>
    dsimp only
    refine exceptRel_bind (ihTr env₁ env₂ trId henv) ?_
    intro tr₁ tr₂ htr
    cases tr₁ <;> cases tr₂ <;> first | exact False.elim htr | dsimp only
    · obtain ⟨rfl, hts, rfl, htrs⟩ := htr
      refine exceptRel_bind (exceptRel_refl_eq (findTraitImpl? bundle _)) ?_
      intro timpl _ rfl
      cases timpl.types.find? (fun p => p.1 == assocId) with
      | none => exact exceptRel_refl_err Eq _
      | some p =>
        dsimp only
        refine exceptRel_bind (exceptRel_forIn_append ResolvedTyMetaEq extraTys
          (fun t => resolvePoly? T bundle env₁ t true fuel')
          (fun t => resolvePoly? T bundle env₂ t true fuel')
          (fun t _ => ihP env₁ env₂ t true true true henv) [] [] trivial) ?_
        intro rEx₁ rEx₂ hrEx
        refine exceptRel_bind (exceptRel_forIn_append Eq extraConsts
          (fun c => resolveConstInt? T bundle env₁ c fuel')
          (fun c => resolveConstInt? T bundle env₂ c fuel')
          (fun c _ => ihC env₁ env₂ c henv) [] [] trivial) ?_
        intro mEx₁ mEx₂ hmEx
        have hmExEq := metaListRel_eq_eq hmEx
        subst hmExEq
        refine exceptRel_bind (exceptRel_forIn_append_tr extraTrs
          (fun tr => resolveTraitRef? T bundle env₁ tr fuel')
          (fun tr => resolveTraitRef? T bundle env₂ tr fuel')
          (fun tr _ => ihTr env₁ env₂ tr henv) [] [] trivial) ?_
        intro rExTr₁ rExTr₂ hrExTr
        exact ihM _ _ p.2 ⟨metaListRel_append hts hrEx, rfl, resolvedTraitRefListNoDynMetaEq_append htrs hrExTr, trivial⟩
    · exact exceptRel_refl_err Eq _
    · exact exceptRel_refl_err Eq _
    · obtain rfl := htr; exact exceptRel_refl_err Eq _
    · rename_i _tid₁ as₁ _cc₁ _tid₂ as₂ _cc₂
      obtain ⟨rfl, rfl, has⟩ := htr
      have hf := builtin_assoc_find?_metaEq assocId has
      cases h₁ : as₁.find? (fun p => p.1 == assocId) <;>
        cases h₂ : as₂.find? (fun p => p.1 == assocId) <;> rw [h₁, h₂] at hf
      · exact exceptRel_refl_err Eq _
      · cases hf
      · cases hf
      · simp only [hf.2.2.1]; exact rfl
  | Adt declId tArgs cArgs trArgs =>
    dsimp only
    refine exceptRel_bind (exceptRel_refl_eq (findAdt? bundle declId)) ?_
    intro adt _ rfl
    cases adt.ptrMetadata with
    | some pm =>
      cases pm with
      | None | Length | VTable _ => exact rfl
      | InheritFrom inner => exact metaKind_underArgs_step ihC ihM ihTr ihP env₁ env₂ henv tArgs cArgs trArgs inner
    | none =>
      dsimp only
      cases adt.kind with
      | Alias inner => dsimp only; exact metaKind_underArgs_step ihC ihM ihTr ihP env₁ env₂ henv tArgs cArgs trArgs inner
      | Struct fields =>
        dsimp only
        cases fields.getLast? with
        | none => exact rfl
        | some last => exact metaKind_underArgs_step ihC ihM ihTr ihP env₁ env₂ henv tArgs cArgs trArgs last
      | Union _ | Enum _ => dsimp only; exact rfl
      | Opaque =>
        dsimp only
        split
        · cases tArgs.head? with
          | none => exact exceptRel_refl_err Eq _
          | some inner => exact ihM env₁ env₂ inner henv
        · exact exceptRel_refl_err Eq _

private theorem metaEq_traitRef_itemClause_impl_step {T : Type} [Target T] {bundle : PolyBundle}
    {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (env₁ env₂ : MonoEnv) (henv : MonoEnvMetaEq env₁ env₂)
    (assocId cid _tid : Nat)
    (extraTys : List PolyTyId) (extraConsts : List PolyConst) (extraTrs : List TraitRefId)
    {implId₁ implId₂ : Nat} {implTys₁ implTys₂ : List ResolvedTy}
    {implConsts₁ implConsts₂ : List Int} {implTrs₁ implTrs₂ : List ResolvedTraitRef}
    (hb : ResolvedTraitRefNoDynMetaEq
      (.Impl implId₁ implTys₁ implConsts₁ implTrs₁)
      (.Impl implId₂ implTys₂ implConsts₂ implTrs₂)) :
    ExceptRel ResolvedTraitRefNoDynMetaEq
      (do
        let timpl ← findTraitImpl? bundle implId₁
        let mut rExtra : List ResolvedTy := []
        for t in extraTys do rExtra := rExtra ++ [← resolvePoly? T bundle env₁ t true fuel']
        let mut mExtraConsts : List Int := []
        for c in extraConsts do mExtraConsts := mExtraConsts ++ [← resolveConstInt? T bundle env₁ c fuel']
        let mut rExtraTrs : List ResolvedTraitRef := []
        for tr in extraTrs do rExtraTrs := rExtraTrs ++ [← resolveTraitRef? T bundle env₁ tr fuel']
        match timpl.typeClauses.find? (fun p => p.1 == assocId) with
        | some (_, clauses) =>
          match clauses[cid]? with
          | some clauseId =>
            resolveTraitRef? T bundle { tyArgs := implTys₁ ++ rExtra, constArgs := implConsts₁ ++ mExtraConsts, traitArgs := implTrs₁ ++ rExtraTrs } clauseId fuel'
          | none =>
            throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
        | none =>
          throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}")
      (do
        let timpl ← findTraitImpl? bundle implId₂
        let mut rExtra : List ResolvedTy := []
        for t in extraTys do rExtra := rExtra ++ [← resolvePoly? T bundle env₂ t true fuel']
        let mut mExtraConsts : List Int := []
        for c in extraConsts do mExtraConsts := mExtraConsts ++ [← resolveConstInt? T bundle env₂ c fuel']
        let mut rExtraTrs : List ResolvedTraitRef := []
        for tr in extraTrs do rExtraTrs := rExtraTrs ++ [← resolveTraitRef? T bundle env₂ tr fuel']
        match timpl.typeClauses.find? (fun p => p.1 == assocId) with
        | some (_, clauses) =>
          match clauses[cid]? with
          | some clauseId =>
            resolveTraitRef? T bundle { tyArgs := implTys₂ ++ rExtra, constArgs := implConsts₂ ++ mExtraConsts, traitArgs := implTrs₂ ++ rExtraTrs } clauseId fuel'
          | none =>
            throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
        | none =>
          throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}") := by
  obtain ⟨rfl, hts, rfl, htrs⟩ := hb
  refine exceptRel_bind (exceptRel_refl_eq (findTraitImpl? bundle implId₁)) ?_
  intro timpl _ rfl
  refine exceptRel_bind (exceptRel_forIn_append ResolvedTyMetaEq extraTys
    (fun t => resolvePoly? T bundle env₁ t true fuel')
    (fun t => resolvePoly? T bundle env₂ t true fuel')
    (fun t _ => ihP env₁ env₂ t true true true henv) [] [] trivial) ?_
  intro rEx₁ rEx₂ hrEx
  refine exceptRel_bind (exceptRel_forIn_append Eq extraConsts
    (fun c => resolveConstInt? T bundle env₁ c fuel')
    (fun c => resolveConstInt? T bundle env₂ c fuel')
    (fun c _ => ihC env₁ env₂ c henv) [] [] trivial) ?_
  intro mEx₁ mEx₂ hmEx
  have hmExEq := metaListRel_eq_eq hmEx
  subst hmExEq
  refine exceptRel_bind (exceptRel_forIn_append_tr extraTrs
    (fun tr => resolveTraitRef? T bundle env₁ tr fuel')
    (fun tr => resolveTraitRef? T bundle env₂ tr fuel')
    (fun tr _ => ihTr env₁ env₂ tr henv) [] [] trivial) ?_
  intro rExTr₁ rExTr₂ hrExTr
  cases htc : timpl.typeClauses.find? (fun p => p.1 == assocId) with
  | none => exact exceptRel_refl_err _ _
  | some p =>
    dsimp only
    split
    · exact ihTr _ _ _ ⟨metaListRel_append hts hrEx, rfl, resolvedTraitRefListNoDynMetaEq_append htrs hrExTr, trivial⟩
    · exact exceptRel_refl_err _ _

private theorem metaEq_traitRef_parentClause_impl_step {T : Type} [Target T] {bundle : PolyBundle}
    {fuel' : Nat}
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (cid : Nat)
    {implId₁ implId₂ : Nat} {implTys₁ implTys₂ : List ResolvedTy}
    {implConsts₁ implConsts₂ : List Int} {implTrs₁ implTrs₂ : List ResolvedTraitRef}
    (hb : ResolvedTraitRefNoDynMetaEq
      (.Impl implId₁ implTys₁ implConsts₁ implTrs₁)
      (.Impl implId₂ implTys₂ implConsts₂ implTrs₂)) :
    ExceptRel ResolvedTraitRefNoDynMetaEq
      (do
        let timpl ← findTraitImpl? bundle implId₁
        match timpl.impliedTraitRefs[cid]? with
        | some parentId =>
          resolveTraitRef? T bundle { tyArgs := implTys₁, constArgs := implConsts₁, traitArgs := implTrs₁ } parentId fuel'
        | none => throw s!"TraitImpl {timpl.name} missing implied_trait_ref {cid}")
      (do
        let timpl ← findTraitImpl? bundle implId₂
        match timpl.impliedTraitRefs[cid]? with
        | some parentId =>
          resolveTraitRef? T bundle { tyArgs := implTys₂, constArgs := implConsts₂, traitArgs := implTrs₂ } parentId fuel'
        | none => throw s!"TraitImpl {timpl.name} missing implied_trait_ref {cid}") := by
  obtain ⟨rfl, hts, rfl, htrs⟩ := hb
  refine exceptRel_bind (exceptRel_refl_eq (findTraitImpl? bundle implId₁)) ?_
  intro timpl _ rfl
  cases hp : timpl.impliedTraitRefs[cid]? with
  | none => exact exceptRel_refl_err _ _
  | some parentId => exact ihTr _ _ parentId ⟨hts, rfl, htrs, trivial⟩

private theorem exceptRel_traitRef_parent_pointee {T : Type} [Target T] (bundle : PolyBundle)
    (tid : Nat) (baseTid : Nat) {as₁ as₂ : List (Nat × ResolvedTy)}
    (has : MetaListRel (fun p q => p.1 = q.1 ∧ ResolvedTyMetaEq p.2 q.2) as₁ as₂) :
    let run := fun (as : List (Nat × ResolvedTy)) => do
      let isPointee := match bundle.traits.find? (·.id == baseTid) with
        | some td => td.langItem == some "PointeeTrait"
        | none => false
      let mut resolved? : Option ResolvedTraitRef := none
      if isPointee then
        if let some (_, rMeta) := as.find? (fun p => p.1 == 0) then
          let wantKind? : Option PointeeSelfKind :=
            if rMeta.ty == Poly.unitTy then some .unit
            else if rMeta.ty == .Int (IntType.usizeTy T) then some .usize
            else none
          if let some wantKind := wantKind? then
            for cand in bundle.traitImpls do
              if resolved?.isNone && !cand.isNegative && cand.traitId == tid &&
                 cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
                 cand.implTypeArgs.length == 1 && cand.pointeeSelfKind? == some wantKind then
                resolved? := some (.Impl cand.id [] [] [])
      match resolved? with
      | some r => pure r
      | none => pure (.Builtin tid)
    ExceptRel ResolvedTraitRefNoDynMetaEq (run as₁) (run as₂) := by
  intro run
  dsimp only [run]
  have hfind := builtin_assoc_find?_metaEq 0 has
  cases hf₁ : as₁.find? (fun p => p.1 == 0) <;>
    cases hf₂ : as₂.find? (fun p => p.1 == 0) <;> rw [hf₁, hf₂] at hfind
  · cases (match bundle.traits.find? (·.id == baseTid) with
      | some td => td.langItem == some "PointeeTrait" | none => false) <;>
      exact ⟨rfl, rfl, trivial⟩
  · cases hfind
  · cases hfind
  · dsimp only
    rw [hfind.2.1]
    have hforIn : ∀ (wantKind : PointeeSelfKind) (cands : List PolyTraitImpl) (init : Option ResolvedTraitRef),
        (match init with | none => True | some (.Impl _ [] [] []) => True | _ => False) →
        ∃ res, forIn (m := Except String) cands init (fun cand r =>
          if (r.isNone && !cand.isNegative && cand.traitId == tid &&
              cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
              cand.implTypeArgs.length == 1 && cand.pointeeSelfKind? == some wantKind) = true then
            pure (.yield (some (.Impl cand.id [] [] [])))
          else pure (.yield r)) = .ok res ∧
          (match res with | none => True | some (.Impl _ [] [] []) => True | _ => False) := by
      intro wantKind cands
      induction cands with
      | nil => intro init hinit; exact ⟨init, rfl, hinit⟩
      | cons cand cs ih =>
        intro init hinit
        simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind]
        by_cases hcond : (init.isNone && !cand.isNegative && cand.traitId == tid &&
            cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
            cand.implTypeArgs.length == 1 && cand.pointeeSelfKind? == some wantKind) = true
        · simp only [hcond, ↓reduceIte]
          exact ih (some (.Impl cand.id [] [] [])) trivial
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ih init hinit
    cases (match bundle.traits.find? (·.id == baseTid) with
      | some td => td.langItem == some "PointeeTrait" | none => false)
    · exact ⟨rfl, rfl, trivial⟩
    · generalize hwk : (if _ == Poly.unitTy then some PointeeSelfKind.unit
        else if _ == Ty.Int (IntType.usizeTy T) then some PointeeSelfKind.usize
        else none : Option PointeeSelfKind) = wk?
      cases wk? with
      | none => exact ⟨rfl, rfl, trivial⟩
      | some wk =>
        obtain ⟨res, hfor, hres⟩ := hforIn wk bundle.traitImpls.toList none trivial
        simp only [← Array.forIn_toList, hfor, bind, Except.bind, ↓reduceIte]
        cases res with
        | none => exact ⟨rfl, rfl, trivial⟩
        | some r =>
          cases r with
          | Impl _ ts cs trs =>
            cases ts <;> cases cs <;> cases trs <;> first | exact False.elim hres | exact ⟨rfl, trivial, rfl, trivial⟩
          | _ => exact False.elim hres

private theorem exceptRel_ite_bool {α : Type} {R : α → α → Prop} {c₁ c₂ : Bool}
    (hc : c₁ = c₂) (t₁ t₂ e₁ e₂ : Except String α)
    (ht : c₁ = true → ExceptRel R t₁ t₂) (he : c₁ = false → ExceptRel R e₁ e₂) :
    ExceptRel R (if c₁ = true then t₁ else e₁) (if c₂ = true then t₂ else e₂) := by
  subst hc; cases c₁ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact he rfl
  · exact ht rfl

private theorem metaEq_evalNom_step {T : Type} [Target T] {bundle : PolyBundle}
    {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihM : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveMetaKind? T bundle env₁ id fuel') (resolveMetaKind? T bundle env₂ id fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (ihNom : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ → PolyNomKeyPure bundle id →
      evalPolyNominalTyKey T bundle env₁ id fuel' = evalPolyNominalTyKey T bundle env₂ id fuel')
    (env₁ env₂ : MonoEnv) (id : PolyTyId) (henv : MonoEnvMetaEq env₁ env₂)
    (hpure : PolyNomKeyPure bundle id) :
    evalPolyNominalTyKey T bundle env₁ id (fuel' + 1) =
      evalPolyNominalTyKey T bundle env₂ id (fuel' + 1) := by
  unfold evalPolyNominalTyKey
  cases hpure with
  | none_id hnone => rw [hnone]
  | leaf hsome hleaf =>
    rw [hsome]
    cases hd : ‹PolyTyDef› with
    | Int _ | Bool | Char | RawByte | Never | RawPtr _ | FnDef | FnPtr | VTablePtr _
    | DynTrait _ _ _ _ _ | Unsupported _ => rfl
    | TypeVar depth vid =>
      dsimp only
      cases depth with
      | succ _ => rfl
      | zero =>
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := metaListRel_getElem?_rel henv.1 vid
        cases h₁ : env₁.tyArgs[vid]? <;> cases h₂ : env₂.tyArgs[vid]?
        · rfl
        · rw [h₁, h₂] at hrel; cases hrel
        · rw [h₁, h₂] at hrel; cases hrel
        · rw [h₁, h₂] at hrel
          simp only [Option.map_some, Option.getD_some]
          exact hrel.2.2.2.2.2.2.2.2.1
    | _ => simp [hd] at hleaf
  | unary hsome hun hpSub =>
    rw [hsome]
    cases hd : ‹PolyTyDef› with
    | Ref rk pt =>
      simp only [hd] at hun; rw [hun] at hpSub
      dsimp only; rw [ihNom env₁ env₂ pt henv hpSub]
    | PtrMetadata pt =>
      simp only [hd] at hun; rw [hun] at hpSub; dsimp only
      have ih1 := ihNom env₁ env₂ pt henv hpSub
      have hm := ihM env₁ env₂ pt henv
      cases hm₁ : resolveMetaKind? T bundle env₁ pt fuel' <;>
        cases hm₂ : resolveMetaKind? T bundle env₂ pt fuel'
      · dsimp only; rw [ih1]
      · rw [hm₁, hm₂] at hm; cases hm
      · rw [hm₁, hm₂] at hm; cases hm
      · rw [hm₁, hm₂] at hm; subst hm; dsimp only; rw [ih1]
    | DynMetadata pt =>
      simp only [hd] at hun; rw [hun] at hpSub
      dsimp only; rw [ihNom env₁ env₂ pt henv hpSub]
    | Array pt c =>
      simp only [hd] at hun; rw [hun] at hpSub; dsimp only
      have ih1 := ihNom env₁ env₂ pt henv hpSub
      have hc := ihC env₁ env₂ c henv
      cases hc₁ : resolveConstInt? T bundle env₁ c fuel' <;>
        cases hc₂ : resolveConstInt? T bundle env₂ c fuel'
      · rfl
      · rw [hc₁, hc₂] at hc; cases hc
      · rw [hc₁, hc₂] at hc; cases hc
      · rw [hc₁, hc₂] at hc; subst hc; dsimp only; rw [ih1]
    | Slice pt =>
      simp only [hd] at hun; rw [hun] at hpSub
      dsimp only; rw [ihNom env₁ env₂ pt henv hpSub]
    | _ => simp [hd] at hun
  | box_none hsome hpPt =>
    rw [hsome]
    dsimp only [Option.bind]; rw [ihNom env₁ env₂ _ henv hpPt]
  | box_some hsome hpPt hpA =>
    rw [hsome]
    dsimp only [Option.bind]; rw [ihNom env₁ env₂ _ henv hpPt, ihNom env₁ env₂ _ henv hpA]
  | pattern_nonnull hsome hraw hpPt =>
    rw [hsome]
    dsimp only
    rw [hraw]
    exact congrArg NominalTyKey.nonNull (ihNom env₁ env₂ _ henv hpPt)
  | @pattern_other _ base patOpt hsome hcond hpBase =>
    rw [hsome]
    dsimp only
    have ihB := ihNom env₁ env₂ base henv hpBase
    cases hpat : patOpt with
    | none => exact congrArg (fun k => NominalTyKey.pattern k none) ihB
    | some pat =>
      cases pat with
      | PatternedInt n => exact congrArg (fun k => NominalTyKey.pattern k (some (.PatternedInt n))) ihB
      | PatternedPtrNonNull =>
        rcases hcond with hne | hnoRaw
        · exact absurd hpat hne
        · cases hbase : bundle.polyTypes[base]? with
          | none => exact congrArg (fun k => NominalTyKey.pattern k (some .PatternedPtrNonNull)) ihB
          | some bd =>
            cases bd with
            | RawPtr pt => exact absurd hbase (hnoRaw pt)
            | _ => exact congrArg (fun k => NominalTyKey.pattern k (some .PatternedPtrNonNull)) ihB
  | @adt_nonAlias _ declId tArgs cArgs _ hsome hnotAlias hpArgs =>
    rw [hsome]
    dsimp only
    have hcm : ∀ cs : List PolyConst,
        cs.mapM (fun c => (resolveConstInt? T bundle env₁ c fuel').toOption) =
        cs.mapM (fun c => (resolveConstInt? T bundle env₂ c fuel').toOption) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs' ihc =>
        simp only [List.mapM_cons]
        have hci := ihC env₁ env₂ c henv
        cases hc₁ : resolveConstInt? T bundle env₁ c fuel' <;>
          cases hc₂ : resolveConstInt? T bundle env₂ c fuel'
        · dsimp only [Except.toOption, bind, Option.bind]
        · rw [hc₁, hc₂] at hci; cases hci
        · rw [hc₁, hc₂] at hci; cases hci
        · rw [hc₁, hc₂] at hci; subst hci
          dsimp only [Except.toOption, bind, Option.bind]
          simp only [Except.toOption] at ihc
          rw [ihc]
    have htail :
        (match cArgs.mapM (fun c => (resolveConstInt? T bundle env₁ c fuel').toOption) with
         | some cs => NominalTyKey.adt declId (tArgs.map fun x => evalPolyNominalTyKey T bundle env₁ x fuel') cs
         | none => NominalTyKey.unknown) =
        (match cArgs.mapM (fun c => (resolveConstInt? T bundle env₂ c fuel').toOption) with
         | some cs => NominalTyKey.adt declId (tArgs.map fun x => evalPolyNominalTyKey T bundle env₂ x fuel') cs
         | none => NominalTyKey.unknown) := by
      rw [hcm]
      cases cArgs.mapM (fun c => (resolveConstInt? T bundle env₂ c fuel').toOption) with
      | none => rfl
      | some cs =>
        refine congrArg (fun ts => NominalTyKey.adt declId ts cs) ?_
        clear hcm hsome hnotAlias
        revert hpArgs
        induction tArgs with
        | nil => intro _; rfl
        | cons t ts iht =>
          intro hpArgs
          simp only [List.map_cons]
          rw [ihNom env₁ env₂ t henv (hpArgs t (List.Mem.head _)),
            iht (fun u hu => hpArgs u (List.Mem.tail _ hu))]
    cases hf : bundle.adts.find? (·.id == declId) with
    | none => exact htail
    | some adt =>
      dsimp only
      cases hk : adt.kind with
      | Alias inner => exact absurd hk (hnotAlias adt hf inner)
      | _ => exact htail
  | @adt_alias _ _ tArgs trArgs _ _ hsome hfind hkind hpArgs hpInner =>
    rw [hsome]
    dsimp only
    rw [hfind]
    dsimp only
    rw [hkind]
    dsimp only [List.mapM_nil, pure]
    refine ihNom _ _ _ ⟨?_, rfl, ?_, trivial⟩ hpInner
    · clear hsome hfind hkind hpInner
      dsimp only
      revert hpArgs
      induction tArgs with
      | nil => intro _; trivial
      | cons t ts iht =>
        intro hpArgs
        refine ⟨?_, iht (fun u hu => hpArgs u (List.Mem.tail _ hu))⟩
        dsimp only
        have hp := ihP env₁ env₂ t true false false henv
        cases h₁ : resolvePoly? T bundle env₁ t true fuel' false false <;>
          cases h₂ : resolvePoly? T bundle env₂ t true fuel' false false
        · dsimp only
          rw [ihNom env₁ env₂ t henv (hpArgs t (List.Mem.head _))]
          exact resolvedTyMetaEq_refl _
        · rw [h₁, h₂] at hp; cases hp
        · rw [h₁, h₂] at hp; cases hp
        · rw [h₁, h₂] at hp; dsimp only; exact hp
    · clear hsome hfind hkind hpArgs hpInner
      dsimp only
      induction trArgs with
      | nil => trivial
      | cons tr trs ihtr =>
        refine ⟨?_, ihtr⟩
        dsimp only
        have htr := ihTr env₁ env₂ tr henv
        cases h₁ : resolveTraitRef? T bundle env₁ tr fuel' <;>
          cases h₂ : resolveTraitRef? T bundle env₂ tr fuel'
        · dsimp only; exact ⟨rfl, rfl, trivial⟩
        · rw [h₁, h₂] at htr; cases htr
        · rw [h₁, h₂] at htr; cases htr
        · rw [h₁, h₂] at htr; dsimp only; exact htr

private theorem metaEq_traitRef_step {T : Type} [Target T] {bundle : PolyBundle}
    (hnoDynRef : ∀ tr ∈ bundle.traitRefs.toList, match tr with | .Dyn .. => False | _ => True)
    (hnomPure : PolyBundle.nomKeyPure bundle)
    {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihM : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveMetaKind? T bundle env₁ id fuel') (resolveMetaKind? T bundle env₂ id fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (ihNom : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ → PolyNomKeyPure bundle id →
      evalPolyNominalTyKey T bundle env₁ id fuel' = evalPolyNominalTyKey T bundle env₂ id fuel')
    (env₁ env₂ : MonoEnv) (id : TraitRefId) (henv : MonoEnvMetaEq env₁ env₂) :
    ExceptRel ResolvedTraitRefNoDynMetaEq
      (resolveTraitRef? T bundle env₁ id (fuel' + 1))
      (resolveTraitRef? T bundle env₂ id (fuel' + 1)) := by
  unfold resolveTraitRef?
  dsimp only
  cases hg : getTraitRefDef? bundle id with
  | error e =>
    simp only [bind, Except.bind]
    exact exceptRel_refl_err _ e
  | ok trDef =>
    simp only [bind, Except.bind]
    have hmem := getTraitRefDef?_mem_list hg
    have hnotDyn := hnoDynRef trDef hmem
    cases trDef with
    | Dyn _ _ _ => exact False.elim hnotDyn
    | Unsupported _ => exact exceptRel_refl_err _ _
    | TraitImpl implId _ tArgs cArgs trArgs =>
      dsimp only
      refine exceptRel_bind (exceptRel_forIn_append ResolvedTyMetaEq tArgs
        (fun t => resolvePoly? T bundle env₁ t true fuel')
        (fun t => resolvePoly? T bundle env₂ t true fuel')
        (fun t _ => ihP env₁ env₂ t true true true henv) [] [] trivial) ?_
      intro rTys₁ rTys₂ hrTys
      refine exceptRel_bind (exceptRel_forIn_append Eq cArgs
        (fun c => resolveConstInt? T bundle env₁ c fuel')
        (fun c => resolveConstInt? T bundle env₂ c fuel')
        (fun c _ => ihC env₁ env₂ c henv) [] [] trivial) ?_
      intro mc₁ mc₂ hmc
      have hmcEq := metaListRel_eq_eq hmc
      subst hmcEq
      refine exceptRel_bind (exceptRel_forIn_append_tr trArgs
        (fun tr => resolveTraitRef? T bundle env₁ tr fuel')
        (fun tr => resolveTraitRef? T bundle env₂ tr fuel')
        (fun tr _ => ihTr env₁ env₂ tr henv) [] [] trivial) ?_
      intro mTr₁ mTr₂ hmTr
      exact ⟨rfl, hrTys, rfl, hmTr⟩
    | Clause depth cid _ =>
      dsimp only
      split
      · exact exceptRel_refl_err _ _
      · have hrel := resolvedTraitRefListNoDynMetaEq_getElem?_rel henv.2.2.1 cid
        cases h₁ : env₁.traitArgs[cid]? <;> cases h₂ : env₂.traitArgs[cid]? <;> rw [h₁, h₂] at hrel
        · exact exceptRel_refl_err _ _
        · cases hrel
        · cases hrel
        · exact hrel
    | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
      dsimp only
      split
      · exact trivial
      · have hfm := builtin_filterMap_metaEq assocTypes
          (fun pty b => resolvePoly? T bundle env₁ pty b fuel')
          (fun pty b => resolvePoly? T bundle env₂ pty b fuel')
          (fun pty b => ihP env₁ env₂ pty b true true henv)
        cases pointeeSelfTy? with
        | none => exact ⟨rfl, rfl, hfm⟩
        | some selfPolyTy =>
          dsimp only
          have hany' : ∀ {xs₁ xs₂ : List (Nat × ResolvedTy)},
              MetaListRel (fun p q => p.1 = q.1 ∧ ResolvedTyMetaEq p.2 q.2) xs₁ xs₂ →
              xs₁.any (·.1 == 0) = xs₂.any (·.1 == 0) := by
            intro xs₁ xs₂ hxs
            induction xs₁ generalizing xs₂ with
            | nil => cases xs₂ with | nil => rfl | cons _ _ => cases hxs
            | cons _ _ ih =>
              cases xs₂ with
              | nil => cases hxs
              | cons _ _ => simp only [List.any_cons, hxs.1.1, ih hxs.2]
          refine exceptRel_ite_bool (congrArg Bool.not (hany' hfm)) _ _ _ _ (fun _ => ?_) (fun _ => ⟨rfl, rfl, hfm⟩)
          have hm := ihM env₁ env₂ selfPolyTy henv
          cases hm₁ : resolveMetaKind? T bundle env₁ selfPolyTy fuel' <;>
            cases hm₂ : resolveMetaKind? T bundle env₂ selfPolyTy fuel' <;> rw [hm₁, hm₂] at hm <;> dsimp only
          · exact ⟨rfl, rfl, hfm⟩
          · cases hm
          · cases hm
          · subst hm
            split
            · rename_i r₁ _
              have hpure : PolyNomKeyPure bundle selfPolyTy := hnomPure.2 _ hmem
              have heq := ihNom env₁ env₂ selfPolyTy henv hpure
              refine ⟨rfl, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, dynAssocListRel_refl r₁.dynAssocs, rfl, rfl, ?_, rfl⟩⟩, hfm⟩⟩
              rw [heq]
            · exact ⟨rfl, rfl, hfm⟩
    | SelfId tid =>
      dsimp only
      exact selfId_result_metaEq bundle tid henv
    | ItemClause baseId assocId cid tid extraTys extraConsts extraTrs _ _ =>
      dsimp only
      refine exceptRel_bind (ihTr env₁ env₂ baseId henv) ?_
      intro b₁ b₂ hb
      cases b₁ <;> cases b₂ <;> first | exact False.elim hb | dsimp only
      · exact metaEq_traitRef_itemClause_impl_step ihC ihTr ihP env₁ env₂ henv
          assocId cid tid extraTys extraConsts extraTrs hb
      · exact ⟨rfl, rfl, trivial⟩
      · exact ⟨rfl, rfl, trivial⟩
      · split
        · exact ⟨rfl, rfl, trivial⟩
        · split
          · exact trivial
          · exact rfl
      · exact ⟨rfl, rfl, trivial⟩
    | ParentClause baseId cid tid pTypeArgs pConstArgs =>
      dsimp only
      refine exceptRel_bind (ihTr env₁ env₂ baseId henv) ?_
      intro b₁ b₂ hb
      cases b₁ <;> cases b₂ <;> first | exact False.elim hb | dsimp only
      · exact metaEq_traitRef_parentClause_impl_step ihTr cid hb
      · exact ⟨rfl, rfl, trivial⟩
      · exact ⟨rfl, rfl, trivial⟩
      · obtain rfl := hb
        split
        · exact ⟨rfl, rfl, trivial⟩
        · split
          · exact trivial
          · exact rfl
      · rename_i baseTid as₁ _cc₁ _ as₂ _
        obtain ⟨rfl, rfl, has⟩ := hb
        refine exceptRel_bind (exceptRel_refl_eq (getTraitRefDef? bundle baseId)) ?_
        intro br _ rfl
        cases br with
        | BuiltinOrAuto _ _ parents _ _ _ =>
          dsimp only
          cases parents[cid]? with
          | none => exact exceptRel_traitRef_parent_pointee bundle tid baseTid has
          | some parentId => exact ihTr env₁ env₂ parentId henv
        | _ => exact exceptRel_traitRef_parent_pointee bundle tid baseTid has

private theorem exceptRel_refl_resolvedTyMetaEq (x : Except String ResolvedTy) :
    ExceptRel ResolvedTyMetaEq x x := by
  cases x with
  | error _ => trivial
  | ok r => exact resolvedTyMetaEq_refl r

private theorem metaListRel_any_isCycleStub_eq (r₁ r₂ : List ResolvedTy)
    (h : MetaListRel ResolvedTyMetaEq r₁ r₂) :
    r₁.any (·.isCycleStub) = r₂.any (·.isCycleStub) := by
  induction r₁ generalizing r₂ with
  | nil => cases r₂ with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases r₂ with
    | nil => cases h
    | cons b bs => simp only [List.any_cons, h.1.2.2.2.2.1, ih bs h.2]

private theorem polyTypes_typeVar_isCycleStub_eq (bundle : PolyBundle) {env₁ env₂ : MonoEnv}
    (henv : MonoEnvMetaEq env₁ env₂) (id : PolyTyId) :
    (match bundle.polyTypes[id]? with
      | some (.TypeVar 0 vid) => (env₁.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
      | _ => false) =
    (match bundle.polyTypes[id]? with
      | some (.TypeVar 0 vid) => (env₂.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
      | _ => false) := by
  cases hpt : bundle.polyTypes[id]? with
  | none => rfl
  | some p =>
    cases p with
    | TypeVar depth vid =>
      cases depth with
      | zero =>
        have hrel := metaListRel_getElem?_rel henv.1 vid
        cases h₁ : env₁.tyArgs[vid]? <;> cases h₂ : env₂.tyArgs[vid]? <;> rw [h₁, h₂] at hrel
        · change (Option.map ResolvedTy.isCycleStub env₁.tyArgs[vid]?).getD false =
            (Option.map ResolvedTy.isCycleStub env₂.tyArgs[vid]?).getD false
          rw [h₁, h₂]
        · cases hrel
        · cases hrel
        · rename_i v₁ v₂
          change (Option.map ResolvedTy.isCycleStub env₁.tyArgs[vid]?).getD false =
            (Option.map ResolvedTy.isCycleStub env₂.tyArgs[vid]?).getD false
          rw [h₁, h₂]
          exact hrel.2.2.2.2.1
      | succ _ => rfl
    | _ => rfl

private theorem exceptRel_exists_ok_split {α : Type} {R : α → α → Prop}
    (P₁ P₂ : α → Prop) (hPR : ∀ x₁ x₂, P₁ x₁ → P₂ x₂ → R x₁ x₂)
    {e₁ e₂ : Except String α}
    (h₁ : ∃ x₁, e₁ = .ok x₁ ∧ P₁ x₁) (h₂ : ∃ x₂, e₂ = .ok x₂ ∧ P₂ x₂) :
    ExceptRel R e₁ e₂ := by
  rcases h₁ with ⟨x₁, rfl, hx₁⟩
  rcases h₂ with ⟨x₂, rfl, hx₂⟩
  exact hPR x₁ x₂ hx₁ hx₂

private theorem exceptRel_forIn_adt_tys {T : Type} [Target T] {bundle : PolyBundle}
    {adt : PolyAdtDecl} {boxErr₁? boxErr₂? : Option String} {fuel' : Nat}
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (env₁ env₂ : MonoEnv) (allowPo needSelfTrees : Bool) (henv : MonoEnvMetaEq env₁ env₂)
    (xs : List (PolyTyId × Nat)) (acc₁ acc₂ : List ResolvedTy) (hacc : MetaListRel ResolvedTyMetaEq acc₁ acc₂) :
    ExceptRel (MetaListRel ResolvedTyMetaEq)
      (forIn xs acc₁ (fun (t, idx) rTys => do
        let byVal := adtUsesTypeVarByValue bundle adt idx
        let argPo := allowPo || !byVal
        let needArgPoTree := needSelfTrees && bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
        let rArg ← match resolvePoly? T bundle env₁ t argPo fuel' needArgPoTree true with
          | .ok r => pure r
          | .error err =>
            if err.startsWith "LayoutOracle missing entry" ||
                err.startsWith "LayoutOracle entry for Adt " then
              if let some boxErr := boxErr₁? then
                throw boxErr
            throw err
        pure (.yield (rTys ++ [rArg]))))
      (forIn xs acc₂ (fun (t, idx) rTys => do
        let byVal := adtUsesTypeVarByValue bundle adt idx
        let argPo := allowPo || !byVal
        let needArgPoTree := needSelfTrees && bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
        let rArg ← match resolvePoly? T bundle env₂ t argPo fuel' needArgPoTree true with
          | .ok r => pure r
          | .error err =>
            if err.startsWith "LayoutOracle missing entry" ||
                err.startsWith "LayoutOracle entry for Adt " then
              if let some boxErr := boxErr₂? then
                throw boxErr
            throw err
        pure (.yield (rTys ++ [rArg])))) := by
  induction xs generalizing acc₁ acc₂ with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨t, idx⟩
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
    have hp := ihP env₁ env₂ t (allowPo || !adtUsesTypeVarByValue bundle adt idx)
      (needSelfTrees && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true henv
    cases h₁ : resolvePoly? T bundle env₁ t (allowPo || !adtUsesTypeVarByValue bundle adt idx) fuel'
        (needSelfTrees && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true with
    | ok r₁ =>
      cases h₂ : resolvePoly? T bundle env₂ t (allowPo || !adtUsesTypeVarByValue bundle adt idx) fuel'
          (needSelfTrees && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true with
      | error _ => rw [h₁, h₂] at hp; cases hp
      | ok r₂ =>
        rw [h₁, h₂] at hp
        dsimp only
        exact ih (acc₁ ++ [r₁]) (acc₂ ++ [r₂]) (metaListRel_append hacc ⟨hp, trivial⟩)
    | error e₁ =>
      cases h₂ : resolvePoly? T bundle env₂ t (allowPo || !adtUsesTypeVarByValue bundle adt idx) fuel'
          (needSelfTrees && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true with
      | ok _ => rw [h₁, h₂] at hp; cases hp
      | error e₂ =>
        by_cases hsw1 : (e₁.startsWith "LayoutOracle missing entry" || e₁.startsWith "LayoutOracle entry for Adt ") = true <;>
          by_cases hsw2 : (e₂.startsWith "LayoutOracle missing entry" || e₂.startsWith "LayoutOracle entry for Adt ") = true <;>
          cases boxErr₁? <;> cases boxErr₂? <;>
          simp [hsw1, hsw2, throw, throwThe, MonadExceptOf.throw, ExceptRel]

private theorem metaEq_poly_adt_step {T : Type} [Target T] {bundle : PolyBundle}
    (boxErr₁? boxErr₂? : Option String)
    {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree))
    (env₁ env₂ : MonoEnv) (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
    (trArgs : List TraitRefId) (allowPo needSelfTrees needNicheTree : Bool)
    (henv : MonoEnvMetaEq env₁ env₂) :
    ExceptRel ResolvedTyMetaEq
      (do
        let adt ← findAdt? bundle declId
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          let byVal := adtUsesTypeVarByValue bundle adt idx
          let argPo := allowPo || !byVal
          let needArgPoTree := needSelfTrees && bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
          let rArg ← match resolvePoly? T bundle env₁ t argPo fuel' needArgPoTree true with
            | .ok r => pure r
            | .error err =>
              if err.startsWith "LayoutOracle missing entry" ||
                  err.startsWith "LayoutOracle entry for Adt " then
                if let some boxErr := boxErr₁? then
                  throw boxErr
              throw err
          rTys := rTys ++ [rArg]
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env₁ c fuel']
        let mut rTraits : List ResolvedTraitRef := []
        for tr in trArgs do
          rTraits := rTraits ++ [← resolveTraitRef? T bundle env₁ tr fuel']
        match adt.kind with
        | .Alias inner =>
          resolvePoly? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
            inner allowPo fuel' needSelfTrees needNicheTree
        | _ =>
          let mTys := rTys.map (·.ty)
          let mPts := rTys.map (·.pointee)
          let mPo := rTys.map (·.isPointeeOnly)
          let mNt := normNicheTrees (rTys.map (·.nicheTree))
          let mDa := normDynAssocs (rTys.map (·.dynAssocs))
          let mDaArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
          let mDaValKeys := rTys.map (·.dynAssocValKeys)
          let mNomKeys := rTys.map (·.nominalKey)
          let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
          match bundle.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
          | some entry =>
            if entry.pointeeOnly && !allowPo then
              throw s!"LayoutOracle entry for Adt {adt.name} (#{declId}) is pointee-only (cannot use by value)"
            match entry.pointeeInfo with
            | some pi =>
              let subEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
              let poTree : PointeeOnlyTree ←
                if !needSelfTrees then pure .plain
                else if entry.pointeeOnly then pure .pointeeOnly
                else if (bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                    (rTys.zipIdx).any (fun (r, idx) =>
                      adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) &&
                      (r.isPointeeOnly || r.poTree != .plain)) then
                  if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.kind == .Opaque then
                    match rTys.head? with
                    | some rIn => pure (PointeeOnlyTree.mkFields [rIn.poTree])
                    | none => pure .plain
                  else match adt.kind with
                  | .Struct fs | .Union fs =>
                    let mut fTrees : List PointeeOnlyTree := []
                    for f in fs do
                      let ft := match resolvePoly? T bundle subEnv f false fuel' true false with
                        | .ok rf => rf.poTree
                        | .error _ => .pointeeOnly
                      fTrees := fTrees ++ [ft]
                    pure (PointeeOnlyTree.mkFields fTrees)
                  | .Enum vs =>
                    let mut vTrees : List (Int × List PointeeOnlyTree) := []
                    for (_, disc, vfs) in vs do
                      let mut fTrees : List PointeeOnlyTree := []
                      for f in vfs do
                        let ft := match resolvePoly? T bundle subEnv f false fuel' true false with
                          | .ok rf => rf.poTree
                          | .error _ => .pointeeOnly
                        fTrees := fTrees ++ [ft]
                      vTrees := vTrees ++ [(disc, fTrees)]
                    pure (PointeeOnlyTree.mkVariants vTrees)
                  | _ => pure .plain
                else pure .plain
              let nicheTree : ReprCNicheTree := .none
              return { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly,
                       nicheTree, isCycleStub := entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub),
                       poTree, nominalKey := .adt declId (rTys.map (·.nominalKey)) mConsts,
                       rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?,
                       rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin? }
            | none =>
              throw s!"LayoutOracle missing pointee_info for Adt {adt.name} (#{declId})"
          | none =>
            if adt.unpinRule == .Unknown || adt.unsafeUnpinRule == .Unknown then
              throw s!"out-of-scope: complex-unpin-impl: Adt `{adt.name}` (#{declId}) has complex/region-constrained manual Unpin/UnsafeUnpin/Freeze impl"
            for tr in rTraits do
              if let .UnsupportedDynAssocBound tid := tr then
                throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
            let fieldIds : List PolyTyId := match adt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.foldl (fun acc (_, _, fs) => acc ++ fs) []
              | .Opaque | .Alias _ => []
            let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
            for fid in fieldIds do
              if let .error err := resolvePoly? T bundle fieldEnv fid false fuel' false false then
                if err.startsWith "out-of-scope: dyn-assoc-trait-bound:" ||
                    err.startsWith "out-of-scope: custom-box-allocator:" then
                  throw err
            if let some boxErr := boxErr₁? then
              throw boxErr
            throw s!"LayoutOracle missing entry for Adt {adt.name} (#{declId}) with {mTys.length} type args")
      (do
        let adt ← findAdt? bundle declId
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          let byVal := adtUsesTypeVarByValue bundle adt idx
          let argPo := allowPo || !byVal
          let needArgPoTree := needSelfTrees && bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
          let rArg ← match resolvePoly? T bundle env₂ t argPo fuel' needArgPoTree true with
            | .ok r => pure r
            | .error err =>
              if err.startsWith "LayoutOracle missing entry" ||
                  err.startsWith "LayoutOracle entry for Adt " then
                if let some boxErr := boxErr₂? then
                  throw boxErr
              throw err
          rTys := rTys ++ [rArg]
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env₂ c fuel']
        let mut rTraits : List ResolvedTraitRef := []
        for tr in trArgs do
          rTraits := rTraits ++ [← resolveTraitRef? T bundle env₂ tr fuel']
        match adt.kind with
        | .Alias inner =>
          resolvePoly? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
            inner allowPo fuel' needSelfTrees needNicheTree
        | _ =>
          let mTys := rTys.map (·.ty)
          let mPts := rTys.map (·.pointee)
          let mPo := rTys.map (·.isPointeeOnly)
          let mNt := normNicheTrees (rTys.map (·.nicheTree))
          let mDa := normDynAssocs (rTys.map (·.dynAssocs))
          let mDaArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
          let mDaValKeys := rTys.map (·.dynAssocValKeys)
          let mNomKeys := rTys.map (·.nominalKey)
          let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
          match bundle.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
          | some entry =>
            if entry.pointeeOnly && !allowPo then
              throw s!"LayoutOracle entry for Adt {adt.name} (#{declId}) is pointee-only (cannot use by value)"
            match entry.pointeeInfo with
            | some pi =>
              let subEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
              let poTree : PointeeOnlyTree ←
                if !needSelfTrees then pure .plain
                else if entry.pointeeOnly then pure .pointeeOnly
                else if (bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                    (rTys.zipIdx).any (fun (r, idx) =>
                      adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) &&
                      (r.isPointeeOnly || r.poTree != .plain)) then
                  if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.kind == .Opaque then
                    match rTys.head? with
                    | some rIn => pure (PointeeOnlyTree.mkFields [rIn.poTree])
                    | none => pure .plain
                  else match adt.kind with
                  | .Struct fs | .Union fs =>
                    let mut fTrees : List PointeeOnlyTree := []
                    for f in fs do
                      let ft := match resolvePoly? T bundle subEnv f false fuel' true false with
                        | .ok rf => rf.poTree
                        | .error _ => .pointeeOnly
                      fTrees := fTrees ++ [ft]
                    pure (PointeeOnlyTree.mkFields fTrees)
                  | .Enum vs =>
                    let mut vTrees : List (Int × List PointeeOnlyTree) := []
                    for (_, disc, vfs) in vs do
                      let mut fTrees : List PointeeOnlyTree := []
                      for f in vfs do
                        let ft := match resolvePoly? T bundle subEnv f false fuel' true false with
                          | .ok rf => rf.poTree
                          | .error _ => .pointeeOnly
                        fTrees := fTrees ++ [ft]
                      vTrees := vTrees ++ [(disc, fTrees)]
                    pure (PointeeOnlyTree.mkVariants vTrees)
                  | _ => pure .plain
                else pure .plain
              let nicheTree : ReprCNicheTree := .none
              return { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly,
                       nicheTree, isCycleStub := entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub),
                       poTree, nominalKey := .adt declId (rTys.map (·.nominalKey)) mConsts,
                       rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?,
                       rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin? }
            | none =>
              throw s!"LayoutOracle missing pointee_info for Adt {adt.name} (#{declId})"
          | none =>
            if adt.unpinRule == .Unknown || adt.unsafeUnpinRule == .Unknown then
              throw s!"out-of-scope: complex-unpin-impl: Adt `{adt.name}` (#{declId}) has complex/region-constrained manual Unpin/UnsafeUnpin/Freeze impl"
            for tr in rTraits do
              if let .UnsupportedDynAssocBound tid := tr then
                throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
            let fieldIds : List PolyTyId := match adt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.foldl (fun acc (_, _, fs) => acc ++ fs) []
              | .Opaque | .Alias _ => []
            let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
            for fid in fieldIds do
              if let .error err := resolvePoly? T bundle fieldEnv fid false fuel' false false then
                if err.startsWith "out-of-scope: dyn-assoc-trait-bound:" ||
                    err.startsWith "out-of-scope: custom-box-allocator:" then
                  throw err
            if let some boxErr := boxErr₂? then
              throw boxErr
            throw s!"LayoutOracle missing entry for Adt {adt.name} (#{declId}) with {mTys.length} type args") := by
  refine exceptRel_bind (exceptRel_refl_eq (findAdt? bundle declId)) ?_
  intro adt _ rfl
  refine exceptRel_bind (exceptRel_forIn_adt_tys ihP env₁ env₂ allowPo needSelfTrees henv tArgs.zipIdx [] [] trivial) ?_
  intro rTys₁ rTys₂ hrTys
  refine exceptRel_bind (exceptRel_forIn_append Eq cArgs
    (fun c => resolveConstInt? T bundle env₁ c fuel')
    (fun c => resolveConstInt? T bundle env₂ c fuel')
    (fun c _ => ihC env₁ env₂ c henv) [] [] trivial) ?_
  intro mConsts₁ mConsts₂ hmConsts
  have hmConstsEq := metaListRel_eq_eq hmConsts
  subst hmConstsEq
  refine exceptRel_bind (exceptRel_forIn_append_tr trArgs
    (fun tr => resolveTraitRef? T bundle env₁ tr fuel')
    (fun tr => resolveTraitRef? T bundle env₂ tr fuel')
    (fun tr _ => ihTr env₁ env₂ tr henv) [] [] trivial) ?_
  intro rTrs₁ rTrs₂ hrTrs
  cases adt.kind with
  | Alias inner =>
    exact ihP { tyArgs := rTys₁, constArgs := mConsts₁, traitArgs := rTrs₁ }
      { tyArgs := rTys₂, constArgs := mConsts₁, traitArgs := rTrs₂ }
      inner allowPo needSelfTrees needNicheTree ⟨hrTys, rfl, hrTrs, trivial⟩
  | _ =>
    dsimp only
    rw [oracle_lookup?_metaEq_congr bundle.oracle declId hrTys hrTrs]
    cases bundle.oracle.lookup? declId (rTys₂.map (·.ty)) mConsts₁ (rTys₂.map (·.pointee)) rTrs₂
        (rTys₂.map (·.isPointeeOnly)) (normNicheTrees (rTys₂.map (·.nicheTree)))
        (normDynAssocs (rTys₂.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys₂.map (·.dynAssocArgKeys)))
        (rTys₂.map (·.dynAssocValKeys)) (rTys₂.map (·.nominalKey))
        (normRawMarkers (rTys₂.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      dsimp only
      refine exceptRel_of_isError ?_ ?_ <;>
        (split
         · exact ⟨_, rfl⟩
         · refine except_isError_bind (fun _ => except_isError_bind (fun _ => ?_))
           split
           · exact ⟨_, rfl⟩
           · exact ⟨_, rfl⟩)
    | some entry =>
      dsimp only
      have hcycEq : rTys₁.any (·.isCycleStub) = rTys₂.any (·.isCycleStub) :=
        metaListRel_any_isCycleStub_eq rTys₁ rTys₂ hrTys
      cases hpoReq : (entry.pointeeOnly && !allowPo)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases entry.pointeeInfo with
        | none => exact exceptRel_refl_err _ _
        | some pi =>
          have hnomEq : NominalTyKey.adt declId (rTys₁.map (·.nominalKey)) mConsts₁ =
              NominalTyKey.adt declId (rTys₂.map (·.nominalKey)) mConsts₁ :=
            congrArg (fun ks => NominalTyKey.adt declId ks mConsts₁)
              (metaListRel_map_eq (fun _ _ h => h.2.2.2.2.2.2.2.2.1) hrTys)
          cases needSelfTrees <;> cases entry.pointeeOnly <;> dsimp only
          · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, hcycEq]
            exact ⟨rfl, rfl, rfl, rfl, rfl, DynAssocListRel.nil, rfl, rfl, hnomEq, rfl⟩
          · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, hcycEq]
            exact ⟨rfl, rfl, rfl, rfl, rfl, DynAssocListRel.nil, rfl, rfl, hnomEq, rfl⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              forIn_list_except_ok_yield, hcycEq]
            let ruOpt : Option (Bool × Bool) :=
              let u := (normRawMarker? pi.unpin entry.rawUnpin?).getD pi.unpin
              let uu := (normRawMarker? pi.unpin entry.rawUnsafeUnpin?).getD pi.unpin
              if u == pi.unpin && uu == pi.unpin then none else some (u, uu)
            let P : ResolvedTy → Prop := fun r =>
              r.ty = entry.monoTy ∧ r.pointee = pi ∧ r.isPointeeOnly = false ∧
              r.nicheTree = ReprCNicheTree.none ∧
              r.isCycleStub = (entry.isCycleStub || entry.isCycleScratch || rTys₂.any (·.isCycleStub)) ∧
              r.dynAssocs = [] ∧ r.dynAssocArgKeys = [] ∧ r.dynAssocValKeys = [] ∧
              r.nominalKey = NominalTyKey.adt declId (rTys₂.map (·.nominalKey)) mConsts₁ ∧
              r.rawMarkersOpt = ruOpt
            refine exceptRel_exists_ok_split P P (fun x₁ x₂ hx₁ hx₂ =>
              ⟨hx₁.1.trans hx₂.1.symm, hx₁.2.1.trans hx₂.2.1.symm, hx₁.2.2.1.trans hx₂.2.2.1.symm,
               hx₁.2.2.2.1.trans hx₂.2.2.2.1.symm, hx₁.2.2.2.2.1.trans hx₂.2.2.2.2.1.symm,
               by rw [hx₁.2.2.2.2.2.1, hx₂.2.2.2.2.2.1]; exact DynAssocListRel.nil,
               by rw [hx₁.2.2.2.2.2.2.1, hx₂.2.2.2.2.2.2.1],
               by rw [hx₁.2.2.2.2.2.2.2.1, hx₂.2.2.2.2.2.2.2.1],
               hx₁.2.2.2.2.2.2.2.2.1.trans hx₂.2.2.2.2.2.2.2.2.1.symm,
               hx₁.2.2.2.2.2.2.2.2.2.trans hx₂.2.2.2.2.2.2.2.2.2.symm⟩) ?_ ?_
            · split
              · split
                · cases rTys₁.head? <;> (dsimp only [bind, Except.bind]; refine ⟨_, rfl, ?_⟩; dsimp only [P]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnomEq, rfl⟩)
                · all_goals
                    try dsimp only [bind, Except.bind]
                    try rw [forIn_list_except_ok_yield]
                    try dsimp only [bind, Except.bind]
                    refine ⟨_, rfl, ?_⟩
                    dsimp only [P]
                    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnomEq, rfl⟩
              · dsimp only [bind, Except.bind]; refine ⟨_, rfl, ?_⟩; dsimp only [P]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnomEq, rfl⟩
            · split
              · split
                · cases rTys₂.head? <;> (dsimp only [bind, Except.bind]; refine ⟨_, rfl, ?_⟩; dsimp only [P]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                · all_goals
                    try dsimp only [bind, Except.bind]
                    try rw [forIn_list_except_ok_yield]
                    try dsimp only [bind, Except.bind]
                    refine ⟨_, rfl, ?_⟩
                    dsimp only [P]
                    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · dsimp only [bind, Except.bind]; refine ⟨_, rfl, ?_⟩; dsimp only [P]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hcycEq]
            exact ⟨rfl, rfl, rfl, rfl, rfl, DynAssocListRel.nil, rfl, rfl, hnomEq, rfl⟩
      · simp only [↓reduceIte]; exact exceptRel_refl_err _ _

private theorem exceptRel_box_precheck {α : Type} {R : α → α → Prop}
    {bundle : PolyBundle} {allocId : PolyTyId} {k₁ k₂ : Except String α}
    (hk : ExceptRel R k₁ k₂) :
    ExceptRel R
      (match getPolyTy? bundle allocId with
        | .ok (.Adt adtId tArgs cArgs _) =>
          match findAdt? bundle adtId with
          | .ok aAdt =>
            if !(aAdt.kind matches .Alias _) &&
                !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) then
              Except.bind (throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)" : Except String Unit) fun _ => k₁
            else k₁
          | _ => k₁
        | _ => k₁)
      (match getPolyTy? bundle allocId with
        | .ok (.Adt adtId tArgs cArgs _) =>
          match findAdt? bundle adtId with
          | .ok aAdt =>
            if !(aAdt.kind matches .Alias _) &&
                !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) then
              Except.bind (throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)" : Except String Unit) fun _ => k₂
            else k₂
          | _ => k₂
        | _ => k₂) := by
  cases getPolyTy? bundle allocId with
  | error _ => exact hk
  | ok p =>
    cases p with
    | Adt adtId tArgs cArgs _ =>
      dsimp only
      cases findAdt? bundle adtId with
      | error _ => exact hk
      | ok aAdt =>
        cases hk_eq : aAdt.kind with
        | Alias _ => simp only [hk_eq]; exact hk
        | _ =>
          cases hga : (aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) with
          | false =>
            simp only [hk_eq, hga, ↓reduceIte, Bool.not_false, Bool.and_self,
              throw, throwThe, MonadExceptOf.throw, Except.bind]
            exact exceptRel_refl_err _ _
          | true =>
            simp only [hk_eq, hga, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact hk
    | _ => exact hk

private theorem metaEq_poly_step {T : Type} [Target T] {bundle : PolyBundle}
    (hnoReprCEnum : bundle.hasReprCEnum = false)
    (hnoDynTrait : ∀ p ∈ bundle.polyTypes.toList, match p with | .DynTrait .. => False | _ => True)
    (hnomPure : PolyBundle.nomKeyPure bundle)
    {fuel' : Nat}
    (ihC : ∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel') (resolveConstInt? T bundle env₂ c fuel'))
    (ihM : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveMetaKind? T bundle env₁ id fuel') (resolveMetaKind? T bundle env₂ id fuel'))
    (ihTr : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel')
        (resolveTraitRef? T bundle env₂ id fuel'))
    (ihP : ∀ m, m ≤ fuel' → ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo m needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo m needSelfTrees needNicheTree))
    (ihNom : ∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ → PolyNomKeyPure bundle id →
      evalPolyNominalTyKey T bundle env₁ id fuel' = evalPolyNominalTyKey T bundle env₂ id fuel')
    (env₁ env₂ : MonoEnv) (id : PolyTyId) (allowPo needSelfTrees needNicheTree : Bool)
    (henv : MonoEnvMetaEq env₁ env₂) :
    ExceptRel ResolvedTyMetaEq
      (resolvePoly? T bundle env₁ id allowPo (fuel' + 1) needSelfTrees needNicheTree)
      (resolvePoly? T bundle env₂ id allowPo (fuel' + 1) needSelfTrees needNicheTree) := by
  have ihP' : ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel' needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel' needSelfTrees needNicheTree) :=
    ihP fuel' (Nat.le_refl _)
  unfold resolvePoly?
  dsimp only
  have hbind_ok : ∀ {α β : Type} (a : α) (f : α → Except String β),
      Except.bind (.ok a) f = f a := fun _ _ => rfl
  cases hg : getPolyTy? bundle id with
  | error e =>
    simp only [bind, Except.bind]
    exact exceptRel_refl_err _ e
  | ok pty =>
    have hp_mem := getPolyTy?_mem hg
    have hnotDynTrait := hnoDynTrait pty hp_mem
    dsimp only [bind]
    rw [hbind_ok, hbind_ok]
    cases pty with
    | Int _ | Bool | Char | RawByte | FnDef | FnPtr | Never | VTablePtr _ =>
      exact exceptRel_refl_resolvedTyMetaEq _
    | DynMetadata pointee =>
      have hpure : PolyNomKeyPure bundle pointee :=
        hnomPure.1 id (PolyTyDef.DynMetadata pointee) (getPolyTy?_getElem? hg)
      have hnom := ihNom env₁ env₂ pointee henv hpure
      refine exceptRel_bind (exceptRel_refl_eq _) (fun r₁ r₂ hr => ?_)
      subst hr
      refine ⟨rfl, rfl, rfl, rfl, ?_, dynAssocListRel_refl r₁.dynAssocs, rfl, rfl, ?_, rfl⟩
      · change (match bundle.polyTypes[pointee]? with
            | some (.TypeVar 0 vid) => (env₁.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
            | _ => false) =
          (match bundle.polyTypes[pointee]? with
            | some (.TypeVar 0 vid) => (env₂.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
            | _ => false)
        exact polyTypes_typeVar_isCycleStub_eq bundle henv pointee
      · exact congrArg NominalTyKey.dynMetadata hnom
    | Unsupported _ => exact exceptRel_refl_err _ _
    | Ref mutbl pointee =>
      refine exceptRel_bind (ihP' env₁ env₂ pointee true false false henv) ?_
      intro rPt₁ rPt₂ hrPt
      rw [hrPt.2.1, hrPt.2.2.2.2.1, hrPt.2.2.2.2.2.2.2.2.1]
      refine exceptRel_bind (exceptRel_refl_eq _) (fun r₁ r₂ hr => ?_)
      subst hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, dynAssocListRel_refl r₁.dynAssocs, rfl, rfl, rfl, rfl⟩
    | Box pointee alloc? =>
      cases alloc? with
      | none =>
        refine exceptRel_bind (ihP' env₁ env₂ pointee true false false henv) ?_
        intro rPt₁ rPt₂ hrPt
        rw [hrPt.2.1, hrPt.2.2.2.2.1, hrPt.2.2.2.2.2.2.2.2.1]
        refine exceptRel_bind (exceptRel_refl_eq _) (fun r₁ r₂ hr => ?_)
        subst hr
        exact ⟨rfl, rfl, rfl, rfl, rfl, dynAssocListRel_refl r₁.dynAssocs, rfl, rfl, rfl, rfl⟩
      | some allocId =>
        dsimp only
        refine exceptRel_box_precheck ?_
        have ha := ihP' env₁ env₂ allocId allowPo false false henv
        cases ha₁ : resolvePoly? T bundle env₁ allocId allowPo fuel' false false with
        | error e₁ =>
          cases ha₂ : resolvePoly? T bundle env₂ allocId allowPo fuel' false false with
          | ok _ => rw [ha₁, ha₂] at ha; cases ha
          | error e₂ =>
            dsimp only
            split <;> split <;> exact exceptRel_err _ _ _
        | ok r₁ =>
          cases ha₂ : resolvePoly? T bundle env₂ allocId allowPo fuel' false false with
          | error _ => rw [ha₁, ha₂] at ha; cases ha
          | ok r₂ =>
            rw [ha₁, ha₂] at ha
            dsimp only [pure, Except.pure, bind, Except.bind]
            rw [ha.2.2.2.2.1, ha.2.1, ha.2.2.2.2.2.2.2.2.1]
            cases r₂.nominalKey with
            | adt allocDeclId ts cs =>
              cases ts <;> cases cs <;> dsimp only
              · split
                · exact exceptRel_refl_err _ _
                · by_cases hcyc : (!r₂.isCycleStub) = true
                  · simp only [hcyc, ↓reduceIte]
                    by_cases hchk : (r₂.pointee.layout != .Sized Size.ZERO Align.ONE ||
                        !r₂.pointee.inhabited || !r₂.pointee.freeze || !r₂.pointee.unpin ||
                        r₂.pointee.unsafe_cells != .Sized []) = true
                    · simp only [hchk, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                      exact exceptRel_refl_err _ _
                    · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
                      refine exceptRel_bind (ihP' env₁ env₂ pointee true false false henv) ?_
                      intro rPt₁ rPt₂ hrPt
                      rw [hrPt.2.1, hrPt.2.2.2.2.1, hrPt.2.2.2.2.2.2.2.2.1]
                      refine exceptRel_bind (exceptRel_refl_eq _) (fun s₁ s₂ hs => ?_)
                      subst hs
                      exact ⟨rfl, rfl, rfl, rfl, rfl, dynAssocListRel_refl s₁.dynAssocs, rfl, rfl, rfl, rfl⟩
                  · simp only [hcyc, Bool.false_eq_true, ↓reduceIte]
                    refine exceptRel_bind (ihP' env₁ env₂ pointee true false false henv) ?_
                    intro rPt₁ rPt₂ hrPt
                    rw [hrPt.2.1, hrPt.2.2.2.2.1, hrPt.2.2.2.2.2.2.2.2.1]
                    refine exceptRel_bind (exceptRel_refl_eq _) (fun s₁ s₂ hs => ?_)
                    subst hs
                    exact ⟨rfl, rfl, rfl, rfl, rfl, dynAssocListRel_refl s₁.dynAssocs, rfl, rfl, rfl, rfl⟩
              all_goals
                simp only [Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                exact exceptRel_refl_err _ _
            | _ =>
              dsimp only
              simp only [Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
              exact exceptRel_refl_err _ _
    | RawPtr pointee =>
      refine exceptRel_bind (ihM env₁ env₂ pointee henv) ?_
      intro mk _ rfl
      refine exceptRel_bind (exceptRel_refl_eq _) (fun r₁ r₂ hr => ?_)
      subst hr
      refine ⟨rfl, rfl, rfl, rfl, ?_, dynAssocListRel_refl r₁.dynAssocs, rfl, rfl, rfl, rfl⟩
      change (match bundle.polyTypes[pointee]? with
          | some (.TypeVar 0 vid) => (env₁.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
          | _ => false) =
        (match bundle.polyTypes[pointee]? with
          | some (.TypeVar 0 vid) => (env₂.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
          | _ => false)
      exact polyTypes_typeVar_isCycleStub_eq bundle henv pointee
    | Array elem count =>
      dsimp only
      refine exceptRel_bind (ihC env₁ env₂ count henv) ?_
      intro mCount _ rfl
      split
      · exact exceptRel_refl_err _ _
      · refine exceptRel_bind (ihP' env₁ env₂ elem (allowPo || mCount == 0) needSelfTrees needNicheTree henv) ?_
        intro r₁ r₂ hr
        have hunp : r₁.pointee.unpin = r₂.pointee.unpin := congrArg PointeeInfo.unpin hr.2.1
        rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1]
        cases hlay : (Ty.Array r₂.ty mCount).layout? T with
        | none => exact exceptRel_refl_err _ _
        | some lay =>
          cases lay with
          | Sized arrSz arrAl =>
            dsimp only
            split
            · exact exceptRel_refl_err _ _
            · cases r₂.pointee.layout <;> dsimp only <;> try exact exceptRel_refl_err _ _
              cases r₂.pointee.unsafe_cells <;> dsimp only <;> try exact exceptRel_refl_err _ _
              refine ⟨rfl, rfl, rfl, rfl, rfl, DynAssocListRel.nil, rfl, rfl, rfl, ?_⟩
              simpa [ResolvedTy.rawMarkersOpt, ResolvedTy.isRawUnpin, ResolvedTy.isRawUnsafeUnpin, hunp]
                using hr.2.2.2.2.2.2.2.2.2
          | _ => exact exceptRel_refl_err _ _
    | Slice elem =>
      dsimp only
      refine exceptRel_bind (ihP' env₁ env₂ elem allowPo needSelfTrees false henv) ?_
      intro r₁ r₂ hr
      have hunp : r₁.pointee.unpin = r₂.pointee.unpin := congrArg PointeeInfo.unpin hr.2.1
      rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1]
      cases (Ty.Slice r₂.ty).layout? T with
      | none => exact exceptRel_refl_err _ _
      | some lay =>
        dsimp only
        cases r₂.pointee.unsafe_cells with
        | Sized ecells =>
          refine ⟨rfl, rfl, rfl, rfl, rfl, DynAssocListRel.nil, rfl, rfl, rfl, ?_⟩
          simpa [ResolvedTy.rawMarkersOpt, ResolvedTy.isRawUnpin, ResolvedTy.isRawUnsafeUnpin, hunp]
            using hr.2.2.2.2.2.2.2.2.2
        | _ => exact exceptRel_refl_err _ _
    | Adt declId tArgs cArgs trArgs =>
      dsimp only
      simp only [hnoReprCEnum, Bool.not_false, Bool.true_or, Bool.or_true, ↓reduceIte]
      exact metaEq_poly_adt_step _ _ ihC ihTr ihP' env₁ env₂ declId tArgs cArgs trArgs
        allowPo needSelfTrees needNicheTree henv
    | DynTrait _ _ _ _ _ => exact False.elim hnotDynTrait
    | PtrMetadata pointee =>
      have hpure : PolyNomKeyPure bundle pointee :=
        hnomPure.1 id (PolyTyDef.PtrMetadata pointee) (getPolyTy?_getElem? hg)
      have hnom := ihNom env₁ env₂ pointee henv hpure
      refine exceptRel_bind (ihM env₁ env₂ pointee henv) ?_
      intro mk _ rfl
      refine exceptRel_bind (exceptRel_refl_eq _) (fun r₁ r₂ hr => ?_)
      subst hr
      refine ⟨rfl, rfl, rfl, rfl, ?_, dynAssocListRel_refl r₁.dynAssocs, rfl, rfl, ?_, rfl⟩
      · change (match bundle.polyTypes[pointee]? with
            | some (.TypeVar 0 vid) => (env₁.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
            | _ => false) =
          (match bundle.polyTypes[pointee]? with
            | some (.TypeVar 0 vid) => (env₂.tyArgs[vid]?.map ResolvedTy.isCycleStub).getD false
            | _ => false)
        exact polyTypes_typeVar_isCycleStub_eq bundle henv pointee
      · rw [hnom]
    | Pattern base patOpt =>
      dsimp only
      refine exceptRel_bind (ihP' env₁ env₂ base allowPo needSelfTrees needNicheTree henv) ?_
      intro r₁ r₂ hr
      have hunp : r₁.pointee.unpin = r₂.pointee.unpin := congrArg PointeeInfo.unpin hr.2.1
      cases patOpt with
      | none =>
        exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, by rw [hr.2.2.2.2.2.2.2.2.1], hr.2.2.2.2.2.2.2.2.2⟩
      | some pat =>
        cases pat with
        | PatternedInt _ =>
          refine ⟨by rw [hr.1], by rw [hr.1, hr.2.1], hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
            hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, by rw [hr.2.2.2.2.2.2.2.2.1], ?_⟩
          simpa [ResolvedTy.rawMarkersOpt, ResolvedTy.isRawUnpin, ResolvedTy.isRawUnsafeUnpin, hunp]
            using hr.2.2.2.2.2.2.2.2.2
        | PatternedPtrNonNull =>
          have hp := hnomPure.1 id (PolyTyDef.Pattern base (some .PatternedPtrNonNull)) (getPolyTy?_getElem? hg)
          dsimp only at hp
          cases hbase : bundle.polyTypes[base]? with
          | none =>
            refine ⟨by rw [hr.1], by rw [hr.1, hr.2.1], hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
              hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, by rw [hr.2.2.2.2.2.2.2.2.1], ?_⟩
            simpa [ResolvedTy.rawMarkersOpt, ResolvedTy.isRawUnpin, ResolvedTy.isRawUnsafeUnpin, hunp]
              using hr.2.2.2.2.2.2.2.2.2
          | some bdef =>
            cases bdef with
            | RawPtr pt =>
              rw [hbase] at hp
              refine ⟨by rw [hr.1], by rw [hr.1, hr.2.1], hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
                hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
                congrArg NominalTyKey.nonNull (ihNom env₁ env₂ pt henv hp), ?_⟩
              simpa [ResolvedTy.rawMarkersOpt, ResolvedTy.isRawUnpin, ResolvedTy.isRawUnsafeUnpin, hunp]
                using hr.2.2.2.2.2.2.2.2.2
            | _ =>
              refine ⟨by rw [hr.1], by rw [hr.1, hr.2.1], hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
                hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, by rw [hr.2.2.2.2.2.2.2.2.1], ?_⟩
              simpa [ResolvedTy.rawMarkersOpt, ResolvedTy.isRawUnpin, ResolvedTy.isRawUnsafeUnpin, hunp]
                using hr.2.2.2.2.2.2.2.2.2
    | TypeVar depth vid =>
      dsimp only
      split
      · exact exceptRel_refl_err _ _
      · have hrel := metaListRel_getElem?_rel henv.1 vid
        cases h₁ : env₁.tyArgs[vid]? <;> cases h₂ : env₂.tyArgs[vid]? <;> rw [h₁, h₂] at hrel
        · exact exceptRel_refl_err _ _
        · cases hrel
        · cases hrel
        · dsimp only
          rw [hrel.2.2.1]
          split
          · exact exceptRel_refl_err _ _
          · simp only [pure, Except.pure, ExceptRel]
            exact ⟨hrel.1, hrel.2.1, rfl, by rw [hrel.2.2.2.1], hrel.2.2.2.2.1,
              hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.1,
              hrel.2.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.2⟩
    | TraitType trId assocId extraTys extraConsts extraTrs =>
      dsimp only
      refine exceptRel_bind (ihTr env₁ env₂ trId henv) ?_
      intro tr₁ tr₂ htr
      cases tr₁ <;> cases tr₂ <;> first | exact False.elim htr | dsimp only
      · obtain ⟨rfl, hts, rfl, htrs⟩ := htr
        refine exceptRel_bind (exceptRel_refl_eq (findTraitImpl? bundle _)) ?_
        intro timpl _ rfl
        cases timpl.types.find? (fun p => p.1 == assocId) with
        | none => exact exceptRel_refl_err _ _
        | some p =>
          dsimp only
          refine exceptRel_bind (exceptRel_forIn_append ResolvedTyMetaEq extraTys
            (fun t => resolvePoly? T bundle env₁ t true fuel')
            (fun t => resolvePoly? T bundle env₂ t true fuel')
            (fun t _ => ihP' env₁ env₂ t true true true henv) [] [] trivial) ?_
          intro rEx₁ rEx₂ hrEx
          refine exceptRel_bind (exceptRel_forIn_append Eq extraConsts
            (fun c => resolveConstInt? T bundle env₁ c fuel')
            (fun c => resolveConstInt? T bundle env₂ c fuel')
            (fun c _ => ihC env₁ env₂ c henv) [] [] trivial) ?_
          intro mEx₁ mEx₂ hmEx
          have hmExEq := metaListRel_eq_eq hmEx
          subst hmExEq
          refine exceptRel_bind (exceptRel_forIn_append_tr extraTrs
            (fun tr => resolveTraitRef? T bundle env₁ tr fuel')
            (fun tr => resolveTraitRef? T bundle env₂ tr fuel')
            (fun tr _ => ihTr env₁ env₂ tr henv) [] [] trivial) ?_
          intro rExTr₁ rExTr₂ hrExTr
          exact ihP' _ _ p.2 allowPo needSelfTrees needNicheTree
            ⟨metaListRel_append hts hrEx, rfl, resolvedTraitRefListNoDynMetaEq_append htrs hrExTr, trivial⟩
      · exact exceptRel_err _ _ _
      · exact exceptRel_err _ _ _
      · obtain rfl := htr; exact exceptRel_refl_err _ _
      · rename_i _tid₁ as₁ _cc₁ _tid₂ as₂ _cc₂
        obtain ⟨rfl, rfl, has⟩ := htr
        have hfind := builtin_assoc_find?_metaEq assocId has
        cases hf₁ : as₁.find? (fun p => p.1 == assocId) <;>
          cases hf₂ : as₂.find? (fun p => p.1 == assocId) <;> rw [hf₁, hf₂] at hfind
        · exact exceptRel_refl_err _ _
        · cases hfind
        · cases hfind
        · dsimp only
          rw [hfind.2.2.2.1]
          split
          · exact exceptRel_refl_err _ _
          · simp only [pure, Except.pure, ExceptRel]
            exact ⟨hfind.2.1, hfind.2.2.1, rfl, by rw [hfind.2.2.2.2.1],
              hfind.2.2.2.2.2.1, hfind.2.2.2.2.2.2.1, hfind.2.2.2.2.2.2.2.1,
              hfind.2.2.2.2.2.2.2.2.1, hfind.2.2.2.2.2.2.2.2.2.1, hfind.2.2.2.2.2.2.2.2.2.2⟩

private theorem metaEq_step_gen {T : Type} [Target T] {bundle : PolyBundle}
    (hnoDynRef : ∀ tr ∈ bundle.traitRefs.toList, match tr with | .Dyn .. => False | _ => True)
    (hnoReprCEnum : bundle.hasReprCEnum = false)
    (hnoDynTrait : ∀ p ∈ bundle.polyTypes.toList, match p with | .DynTrait .. => False | _ => True)
    (hnomPure : PolyBundle.nomKeyPure bundle)
    (bound : Nat) : ∀ fuel ≤ bound,
    (∀ env₁ env₂ c, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveConstInt? T bundle env₁ c fuel) (resolveConstInt? T bundle env₂ c fuel)) ∧
    (∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel Eq (resolveMetaKind? T bundle env₁ id fuel) (resolveMetaKind? T bundle env₂ id fuel)) ∧
    (∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTraitRefNoDynMetaEq (resolveTraitRef? T bundle env₁ id fuel)
        (resolveTraitRef? T bundle env₂ id fuel)) ∧
    (∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
      ExceptRel ResolvedTyMetaEq
        (resolvePoly? T bundle env₁ id allowPo fuel needSelfTrees needNicheTree)
        (resolvePoly? T bundle env₂ id allowPo fuel needSelfTrees needNicheTree)) ∧
    (∀ env₁ env₂ id, MonoEnvMetaEq env₁ env₂ → PolyNomKeyPure bundle id →
      evalPolyNominalTyKey T bundle env₁ id fuel = evalPolyNominalTyKey T bundle env₂ id fuel) := by
  induction bound with
  | zero =>
    intro fuel hle
    have h0 : fuel = 0 := Nat.le_zero.mp hle
    subst h0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _; exact exceptRel_refl_err _ _
    · intro _ _ _ _; exact exceptRel_refl_err _ _
    · intro _ _ _ _; exact exceptRel_refl_err _ _
    · intro _ _ _ _ _ _ _; exact exceptRel_refl_err _ _
    · intro _ _ _ _ _; rfl
  | succ bound' ih =>
    intro fuel hle
    cases fuel with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ _; exact exceptRel_refl_err _ _
      · intro _ _ _ _; exact exceptRel_refl_err _ _
      · intro _ _ _ _; exact exceptRel_refl_err _ _
      · intro _ _ _ _ _ _ _; exact exceptRel_refl_err _ _
      · intro _ _ _ _ _; rfl
    | succ fuel' =>
      have hle' : fuel' ≤ bound' := Nat.succ_le_succ_iff.mp hle
      obtain ⟨ihC, ihM, ihTr, _, ihNom⟩ := ih fuel' hle'
      have ihP_le : ∀ m ≤ fuel', ∀ env₁ env₂ id allowPo needSelfTrees needNicheTree, MonoEnvMetaEq env₁ env₂ →
          ExceptRel ResolvedTyMetaEq
            (resolvePoly? T bundle env₁ id allowPo m needSelfTrees needNicheTree)
            (resolvePoly? T bundle env₂ id allowPo m needSelfTrees needNicheTree) :=
        fun m hm => (ih m (Nat.le_trans hm hle')).2.2.2.1
      have ihP := ihP_le fuel' (Nat.le_refl _)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact metaEq_constInt_step ihC ihTr ihP
      · exact metaEq_metaKind_step ihC ihM ihTr ihP
      · exact metaEq_traitRef_step hnoDynRef hnomPure ihC ihM ihTr ihP ihNom
      · exact metaEq_poly_step hnoReprCEnum hnoDynTrait hnomPure ihC ihM ihTr ihP_le ihNom
      · exact metaEq_evalNom_step ihC ihM ihTr ihP ihNom

/-- Under no-`.Dyn`, no-`#[repr(C)]`-enum, no-`.DynTrait`, and pure-nominal-key bundle hypotheses,
    `resolvePoly?` produces equal `ty` and `pointee` across two `MonoEnv`s agreeing on
    `(ty, pointee, isPointeeOnly, nicheTree, isCycleStub, DynAssocListRel, normDynAssocArgKeys,
    normDynAssocValKeys, nominalKey, rawMarkersOpt)`, ignoring `poTree` and `dynAssocDestructs`. -/
theorem resolvePoly?_ty_pointee_eq_of_stripped_meta {T : Type} [Target T] {bundle : PolyBundle}
    (hnoDynRef : ∀ tr ∈ bundle.traitRefs.toList, match tr with | .Dyn .. => False | _ => True)
    (hnoReprCEnum : bundle.hasReprCEnum = false)
    (hnoDynTrait : ∀ p ∈ bundle.polyTypes.toList, match p with | .DynTrait .. => False | _ => True)
    (hnomPure : PolyBundle.nomKeyPure bundle)
    {env₁ env₂ : MonoEnv} (henv : MonoEnvMetaEq env₁ env₂)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {needSelfTrees needNicheTree : Bool}
    {r₁ r₂ : ResolvedTy}
    (h₁ : resolvePoly? T bundle env₁ id allowPo fuel needSelfTrees needNicheTree = .ok r₁)
    (h₂ : resolvePoly? T bundle env₂ id allowPo fuel needSelfTrees needNicheTree = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  have hrel := (metaEq_step_gen (T := T) hnoDynRef hnoReprCEnum hnoDynTrait hnomPure
    fuel fuel (Nat.le_refl _)).2.2.2.1 env₁ env₂ id allowPo needSelfTrees needNicheTree henv
  rw [h₁, h₂] at hrel
  exact ⟨hrel.1, hrel.2.1⟩

end MetaStripNoDyn

/-! ## Section 3: ADT Resolution & Oracle Entry Inversion Bridge -/

section AdtInversionBridge

private theorem dynAssocs_mkKey_all_isEmpty :
    ∀ (a b : List (List (Nat × Nat × List Nat × Option DynAssocVal))),
      a.all List.isEmpty = true →
      (mkDynAssocsKeyEntry a).matchesKey 0 [] [] [] [] [] [] b [] [] [] [] = true →
      b.all List.isEmpty = true
  | [], b, _, h => by rw [matchesKey_dynAssocs_nil_eq [] b rfl] at h; exact h
  | _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, ha, h => by
    rw [matchesKey_dynAssocs_step] at h
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at ha h ⊢
    have hx : x = [] := ha.1
    subst hx
    have hy : y = [] := by
      cases y with
      | nil => rfl
      | cons _ _ => simp [DynAssocVal.beqList] at h
    refine ⟨hy, ?_⟩
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at h
    | cons _ _ =>
      cases ys with
      | nil => rfl
      | cons _ _ => exact dynAssocs_mkKey_all_isEmpty _ _ ha.2 h.2

private theorem dynAssocArgKeys_mkKey_all_isNone :
    ∀ (a b : List (List (Option DynTraitArgKey))),
      a.all (fun ys => ys.all Option.isNone) = true →
      (mkDynAssocArgKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] b [] [] [] = true →
      b.all (fun ys => ys.all Option.isNone) = true
  | [], b, _, h => by rw [matchesKey_dynAssocArgKeys_nil_eq [] b rfl] at h; exact h
  | _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, ha, h => by
    rw [matchesKey_dynAssocArgKeys_step] at h
    simp only [List.all_cons, Bool.and_eq_true] at ha h ⊢
    have hnx : normDynAssocArgKeys x = [] := by simp [normDynAssocArgKeys, ha.1]
    have hny : normDynAssocArgKeys y = [] := by
      have hbeq : normDynAssocArgKeys x = normDynAssocArgKeys y := beq_iff_eq.mp h.1
      rw [← hbeq, hnx]
    have hy : y.all Option.isNone = true := by
      cases hb : y.all Option.isNone with
      | true => rfl
      | false =>
        unfold normDynAssocArgKeys at hny
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hny
        rw [hny] at hb
        simp at hb
    refine ⟨hy, ?_⟩
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at h
    | cons _ _ =>
      cases ys with
      | nil => rfl
      | cons _ _ => exact dynAssocArgKeys_mkKey_all_isNone _ _ ha.2 h.2

private theorem dynAssocValKeys_mkKey_eq :
    ∀ (a b : List (List NominalTyKey)),
      a.length = b.length →
      (mkDynAssocValKeysKeyEntry a).matchesKey 0 [] [] [] [] [] [] [] [] b [] [] = true →
      ∀ i (hi : i < b.length), normDynAssocValKeys (a.getD i []) = normDynAssocValKeys (b[i]'hi)
  | [], [], _, _, i, hi => by simp at hi
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | x :: xs, y :: ys, hlen, h, i, hi => by
    rw [matchesKey_dynAssocValKeys_step] at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem_cons_zero]
      exact beq_iff_eq.mp h.1
    | succ i' =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
      have hi' : i' < ys.length := Nat.lt_of_succ_lt_succ hi
      cases xs with
      | nil =>
        cases ys with
        | nil => simp at hi'
        | cons _ _ => cases hlen
      | cons _ _ =>
        cases ys with
        | nil => cases hlen
        | cons _ _ =>
          exact dynAssocValKeys_mkKey_eq _ _ (Nat.succ.inj hlen) h.2 i' hi'

private theorem rawMarkersOpt_with_rawMarkers {r r' : ResolvedTy} {m : Option (Bool × Bool)}
    (hpt : r'.pointee = r.pointee)
    (hru : r'.rawUnpin? = m.map Prod.fst)
    (hruu : r'.rawUnsafeUnpin? = m.map Prod.snd)
    (hm : m = r.rawMarkersOpt) :
    r'.rawMarkersOpt = r.rawMarkersOpt := by
  unfold ResolvedTy.rawMarkersOpt ResolvedTy.isRawUnpin ResolvedTy.isRawUnsafeUnpin at hm ⊢
  dsimp only at hm ⊢
  rw [hpt, hru, hruu, hm]
  cases h : (r.rawUnpin?.getD r.pointee.unpin == r.pointee.unpin &&
      r.rawUnsafeUnpin?.getD r.pointee.unpin == r.pointee.unpin) with
  | true => simp
  | false => simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]

private theorem normRawMarkers_match_getD_eq (rTys : List ResolvedTy)
    {rms : List (Option (Bool × Bool))}
    (hrm : (normRawMarkers rms == normRawMarkers (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt))) = true) :
    ∀ i (hi : i < rTys.length), rms.getD i none = (rTys[i]'hi).rawMarkersOpt := by
  have hall_none : ∀ (xs : List (Option (Bool × Bool))), xs.all Option.isNone = true →
      ∀ i, xs.getD i none = none := by
    intro xs h i
    simp only [List.all_eq_true] at h
    cases hx : xs[i]? with
    | none => simp [List.getD_eq_getElem?_getD, hx]
    | some v =>
      simp only [List.getD_eq_getElem?_getD, hx, Option.getD_some]
      exact Option.isNone_iff_eq_none.mp (h v (List.mem_of_getElem? hx))
  have hnorm_empty :
      (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)).isEmpty = true →
      (rTys.map ResolvedTy.rawMarkersOpt).all Option.isNone = true := by
    intro h
    unfold normRawMarkers at h
    split at h
    · assumption
    · cases hm : (rTys.map ResolvedTy.rawMarkersOpt) with
      | nil => simp
      | cons _ _ => rw [hm] at h; simp at h
  have hnorm_idem : normRawMarkers (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) =
      normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt) := by
    unfold normRawMarkers
    cases ha : (rTys.map ResolvedTy.rawMarkersOpt).all Option.isNone with
    | true => simp
    | false => simp only [ha, Bool.false_eq_true, ↓reduceIte]
  rw [beq_iff_eq, hnorm_idem] at hrm
  intro i hi
  cases ha : rms.all Option.isNone with
  | true =>
    have hna : normRawMarkers rms = [] := by simp [normRawMarkers, ha]
    rw [hna] at hrm
    have hb_empty : (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)).isEmpty = true := by
      rw [← hrm]; rfl
    have hall_r := hnorm_empty hb_empty
    have h1 := hall_none rms ha i
    have h2 := hall_none (rTys.map ResolvedTy.rawMarkersOpt) hall_r i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] at h2
    rw [h1, h2]
  | false =>
    have hna : normRawMarkers rms = rms := by simp [normRawMarkers, ha]
    rw [hna] at hrm
    cases hb : (rTys.map ResolvedTy.rawMarkersOpt).all Option.isNone with
    | true =>
      have hnb : normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt) = [] := by
        simp [normRawMarkers, hb]
      rw [hnb] at hrm
      rw [hrm] at ha; simp at ha
    | false =>
      have hnb : normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt) = rTys.map ResolvedTy.rawMarkersOpt := by
        simp [normRawMarkers, hb]
      rw [hnb] at hrm
      rw [hrm]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

private theorem metaListRel_zipIdx_map_entry_keys (rTys : List ResolvedTy)
    (das : List (List (Nat × Nat × List Nat × Option DynAssocVal)))
    (daArgKeys : List (List (Option DynTraitArgKey)))
    (daValKeys : List (List NominalTyKey))
    (nomKeys : List NominalTyKey)
    (rawMarkers : List (Option (Bool × Bool)))
    (hisCycle : ∀ r ∈ rTys, r.isCycleStub = false)
    (hda1 : ∀ i, das.getD i [] = [])
    (hda2 : ∀ r ∈ rTys, r.dynAssocs = [])
    (hdak1 : ∀ i, (daArgKeys.getD i []).all Option.isNone = true)
    (hdak2 : ∀ r ∈ rTys, r.dynAssocArgKeys.all Option.isNone = true)
    (hdav : ∀ i (hi : i < rTys.length),
      normDynAssocValKeys (daValKeys.getD i []) = normDynAssocValKeys (rTys[i]'hi).dynAssocValKeys)
    (hnom : ∀ i (hi : i < rTys.length),
      nomKeys.getD i .unknown = (rTys[i]'hi).nominalKey)
    (hraw : ∀ i (hi : i < rTys.length),
      rawMarkers.getD i none = (rTys[i]'hi).rawMarkersOpt) :
    MetaListRel ResolvedTyMetaEq
      ((rTys.zipIdx).map (fun (r, idx) =>
        { r with isCycleStub := false, poTree := .plain,
                 dynAssocs := das.getD idx [], dynAssocDestructs := [],
                 dynAssocArgKeys := daArgKeys.getD idx [],
                 dynAssocValKeys := daValKeys.getD idx [],
                 nominalKey := nomKeys.getD idx .unknown,
                 rawUnpin? := (rawMarkers.getD idx none).map Prod.fst,
                 rawUnsafeUnpin? := (rawMarkers.getD idx none).map Prod.snd }))
      rTys := by
  suffices h : ∀ (k : Nat) (xs : List ResolvedTy),
      (∀ r ∈ xs, r.isCycleStub = false) →
      (∀ r ∈ xs, r.dynAssocs = []) →
      (∀ r ∈ xs, r.dynAssocArgKeys.all Option.isNone = true) →
      (∀ i (hi : i < xs.length),
        normDynAssocValKeys (daValKeys.getD (k + i) []) = normDynAssocValKeys (xs[i]'hi).dynAssocValKeys) →
      (∀ i (hi : i < xs.length),
        nomKeys.getD (k + i) .unknown = (xs[i]'hi).nominalKey) →
      (∀ i (hi : i < xs.length),
        rawMarkers.getD (k + i) none = (xs[i]'hi).rawMarkersOpt) →
      MetaListRel ResolvedTyMetaEq
        ((xs.zipIdx k).map (fun (r, idx) =>
          { r with isCycleStub := false, poTree := .plain,
                   dynAssocs := das.getD idx [], dynAssocDestructs := [],
                   dynAssocArgKeys := daArgKeys.getD idx [],
                   dynAssocValKeys := daValKeys.getD idx [],
                   nominalKey := nomKeys.getD idx .unknown,
                   rawUnpin? := (rawMarkers.getD idx none).map Prod.fst,
                   rawUnsafeUnpin? := (rawMarkers.getD idx none).map Prod.snd }))
        xs from h 0 rTys hisCycle hda2 hdak2 (fun i hi => by simpa using hdav i hi)
          (fun i hi => by simpa using hnom i hi) (fun i hi => by simpa using hraw i hi)
  intro k xs hcyc hda' hdak' hdav' hnom' hraw'
  induction xs generalizing k with
  | nil => simp [MetaListRel]
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons]
    refine ⟨⟨rfl, rfl, rfl, rfl, (hcyc x (List.Mem.head _)).symm, ?_, ?_,
        hdav' 0 (Nat.zero_lt_succ _), hnom' 0 (Nat.zero_lt_succ _),
        rawMarkersOpt_with_rawMarkers rfl rfl rfl (hraw' 0 (Nat.zero_lt_succ _))⟩,
      ih (k + 1) (fun r hr => hcyc r (List.Mem.tail _ hr))
        (fun r hr => hda' r (List.Mem.tail _ hr))
        (fun r hr => hdak' r (List.Mem.tail _ hr))
        (fun i hi => by
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hdav' (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnom' (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hraw' (i + 1) (Nat.succ_lt_succ hi))⟩
    · rw [hda1 k, hda' x (List.Mem.head _)]; exact DynAssocListRel.nil
    · simp only [normDynAssocArgKeys, hdak1 k, ↓reduceIte, hdak' x (List.Mem.head _)]

/-- Declaration-level non-legacy & destruct-compat-coherent oracle condition for `declId`:
    1. Every `.Adt declId tArgs cArgs trArgs` in `bundle.polyTypes` supplies
       `trArgs.length = adt.numTraitClauses`.
    2. Every `entry ∈ bundle.oracle.entries` for `declId` populates `typeArgPointees`
       and `typeArgPointeeOnly` (matching `typeArgs.length`), populates `resolvedTraitArgs`
       (matching `adt.numTraitClauses`, with `traitRefs = []` when `adt.numTraitClauses = 0`),
       has well-formed `resolvedTraitArgs` (`ResolvedTraitRefWf T prog`), has well-formed core
       types in every `entry.typeArgDynAssocs` entry (`DynAssocListAll (ResolvedTyCoreWf T prog)`),
       and satisfies field-resolution coherence under `matchesKeyDestructCompat` (whenever
       `rTraits.length = adt.numTraitClauses` and `∀ r ∈ rTys, r.isCycleStub = false`, any field
       of `adt` resolving to `r₁` under `entryEnv` and `r₂` under `adtEnv` satisfies
       `r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee`). -/
def OracleDeclExactNonLegacy (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (declId : Nat) : Prop :=
  ∀ adt, findAdt? bundle declId = .ok adt →
    (∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ bundle.polyTypes.toList →
      trArgs.length = adt.numTraitClauses) ∧
    (∀ entry ∈ bundle.oracle.entries, entry.declId = declId →
      entry.typeArgPointees.length = entry.typeArgs.length ∧
      entry.typeArgPointeeOnly.length = entry.typeArgs.length ∧
      entry.resolvedTraitArgs.length = adt.numTraitClauses ∧
      (!entry.resolvedTraitArgs.isEmpty ∨ entry.traitRefs = []) ∧
      (∀ tr ∈ entry.resolvedTraitArgs, ResolvedTraitRefWf T prog tr) ∧
      (∀ da ∈ entry.typeArgDynAssocs, DynAssocListAll (ResolvedTyCoreWf T prog) da) ∧
      (∀ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef),
        rTraits.length = adt.numTraitClauses →
        (∀ r ∈ rTys, r.isCycleStub = false) →
        entry.matchesKeyDestructCompat declId (rTys.map (·.ty)) mConsts
          (rTys.map (·.pointee)) rTraits (rTys.map (·.isPointeeOnly))
          (normNicheTrees (rTys.map (·.nicheTree)))
          (normDynAssocs (rTys.map (·.dynAssocs)))
          (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
          (rTys.map (·.dynAssocValKeys))
          (rTys.map (·.nominalKey))
          (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = true →
        let rTys' := (rTys.zipIdx).map (fun (r, idx) =>
          { r with isCycleStub := false, poTree := .plain,
                   dynAssocs := entry.typeArgDynAssocs.getD idx [],
                   dynAssocDestructs := [],
                   dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
                   dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
                   nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
                   rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
                   rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd })
        let entryEnv : MonoEnv := { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }
        let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
        ∀ fid r₁ r₂,
          (match adt.kind with
           | .Struct fs | .Union fs => fid ∈ fs
           | .Enum vs => ∃ vn vd fs, (vn, vd, fs) ∈ vs ∧ fid ∈ fs
           | .Opaque | .Alias _ => False) →
          resolvePoly? T bundle entryEnv fid false 64 = .ok r₁ →
          resolvePoly? T bundle adtEnv fid false 64 = .ok r₂ →
          r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee))

theorem OracleDeclExactNonLegacy.of_no_adt {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {declId : Nat}
    (h : ∀ adt, findAdt? bundle declId ≠ .ok adt) :
    OracleDeclExactNonLegacy T prog bundle declId :=
  fun adt hadt => absurd hadt (h adt)

/-- Convenience constructor for `OracleDeclExactNonLegacy` when `declId` resolves to an `.Opaque`
    or `.Alias` ADT, discharging the field-resolution coherence conjunct vacuously. -/
theorem OracleDeclExactNonLegacy.of_opaque_or_alias {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {declId : Nat}
    (hkind : ∀ adt, findAdt? bundle declId = .ok adt →
      adt.kind = .Opaque ∨ ∃ inner, adt.kind = .Alias inner)
    (htr : ∀ adt, findAdt? bundle declId = .ok adt → ∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ bundle.polyTypes.toList →
      trArgs.length = adt.numTraitClauses)
    (hentries : ∀ adt, findAdt? bundle declId = .ok adt →
      ∀ entry ∈ bundle.oracle.entries, entry.declId = declId →
        entry.typeArgPointees.length = entry.typeArgs.length ∧
        entry.typeArgPointeeOnly.length = entry.typeArgs.length ∧
        entry.resolvedTraitArgs.length = adt.numTraitClauses ∧
        (!entry.resolvedTraitArgs.isEmpty ∨ entry.traitRefs = []) ∧
        (∀ tr ∈ entry.resolvedTraitArgs, ResolvedTraitRefWf T prog tr) ∧
        (∀ da ∈ entry.typeArgDynAssocs, DynAssocListAll (ResolvedTyCoreWf T prog) da)) :
    OracleDeclExactNonLegacy T prog bundle declId := by
  intro adt hadt
  refine ⟨htr adt hadt, fun entry hmem hdecl => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hentries adt hadt entry hmem hdecl
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ hfid
  rcases hkind adt hadt with hk | ⟨inner, hk⟩ <;> rw [hk] at hfid <;> exact False.elim hfid

/-- Constructor for `OracleDeclExactNonLegacy` in the trait-clause-free, `dyn`-free,
    non-`repr(C)`-enum regime with `PolyBundle.nomKeyPure bundle`, proving field-resolution
    coherence via metadata stripping (`resolvePoly?_ty_pointee_eq_of_stripped_meta`). -/
theorem OracleDeclExactNonLegacy.of_zero_traitClauses {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {declId : Nat}
    (hzero : ∀ adt, findAdt? bundle declId = .ok adt → adt.numTraitClauses = 0)
    (htr : ∀ adt, findAdt? bundle declId = .ok adt → ∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ bundle.polyTypes.toList → trArgs = [])
    (hentries : ∀ entry ∈ bundle.oracle.entries, entry.declId = declId →
      entry.typeArgPointees.length = entry.typeArgs.length ∧
      entry.typeArgPointeeOnly.length = entry.typeArgs.length ∧
      entry.typeArgDynAssocValKeys.length = entry.typeArgs.length ∧
      entry.resolvedTraitArgs = [] ∧
      entry.traitRefs = [] ∧
      entry.typeArgDynAssocs.all List.isEmpty = true ∧
      entry.typeArgDynAssocArgKeys.all (fun ys => ys.all Option.isNone) = true)
    (hnoDynRef : ∀ tr ∈ bundle.traitRefs.toList, match tr with | .Dyn .. => False | _ => True)
    (hnoReprCEnum : bundle.hasReprCEnum = false)
    (hnoDynTrait : ∀ p ∈ bundle.polyTypes.toList, match p with | .DynTrait .. => False | _ => True)
    (hnomPure : PolyBundle.nomKeyPure bundle) :
    OracleDeclExactNonLegacy T prog bundle declId := by
  intro adt hadt
  have hz := hzero adt hadt
  refine ⟨?_, ?_⟩
  · intro tArgs cArgs trArgs hmem
    rw [htr adt hadt tArgs cArgs trArgs hmem, hz]
    rfl
  · intro entry hmem hdecl
    obtain ⟨h1, h2, hdavLen, h3, h4, hdaAllEmpty, hdakAllNone⟩ := hentries entry hmem hdecl
    refine ⟨h1, h2, ?_, Or.inr h4, ?_, ?_, ?_⟩
    · rw [h3, hz]; rfl
    · intro tr htrMem
      rw [h3] at htrMem
      cases htrMem
    · intro da hdaMem
      simp only [List.all_eq_true, List.isEmpty_iff] at hdaAllEmpty
      rw [hdaAllEmpty da hdaMem]
      trivial
    · intro rTys mConsts rTraits hlen hisCycle hcompat rTys' entryEnv adtEnv fid r₁ r₂ _ hr₁ hr₂
      rw [hz] at hlen
      have hrNil : rTraits = [] := List.length_eq_zero_iff.mp hlen
      unfold OracleEntry.matchesKeyDestructCompat at hcompat
      simp only [Bool.and_eq_true] at hcompat
      rcases hcompat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htys⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hda⟩, hdak⟩, hdav⟩, hnom⟩, hraw⟩
      have hrLen : rTys.length = entry.typeArgs.length := by
        have hteq : entry.typeArgs = rTys.map (·.ty) := beq_iff_eq.mp htys
        simp [hteq]
      have hdaMk : (mkDynAssocsKeyEntry entry.typeArgDynAssocs).matchesKey
          0 [] [] [] [] [] [] (normDynAssocs (rTys.map (·.dynAssocs))) [] [] [] [] = true := by
        unfold OracleEntry.matchesKey
        change (true && true && true && true && true && true && true && _ && true && true && true && true) = true
        simp only [Bool.true_and, Bool.and_true]
        exact hda
      have hdaKey := dynAssocs_mkKey_all_isEmpty entry.typeArgDynAssocs
        (normDynAssocs (rTys.map (·.dynAssocs))) hdaAllEmpty hdaMk
      rw [dynAssocs_all_isEmpty_norm] at hdaKey
      have hda1 : ∀ i, entry.typeArgDynAssocs.getD i [] = [] := by
        intro i
        cases hx : entry.typeArgDynAssocs[i]? with
        | none => simp [List.getD_eq_getElem?_getD, hx]
        | some da =>
          simp only [List.getD_eq_getElem?_getD, hx, Option.getD_some]
          simp only [List.all_eq_true, List.isEmpty_iff] at hdaAllEmpty
          exact hdaAllEmpty da (List.mem_of_getElem? hx)
      have hda2 : ∀ r ∈ rTys, r.dynAssocs = [] := by
        intro r hr
        simp only [List.all_eq_true, List.mem_map] at hdaKey
        exact List.isEmpty_iff.mp (hdaKey r.dynAssocs ⟨r, hr, rfl⟩)
      have hdakMk : (mkDynAssocArgKeysKeyEntry entry.typeArgDynAssocArgKeys).matchesKey
          0 [] [] [] [] [] [] [] (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))) [] [] [] = true := by
        unfold OracleEntry.matchesKey
        change (true && true && true && true && true && true && true && true && _ && true && true && true) = true
        simp only [Bool.true_and, Bool.and_true]
        exact hdak
      have hdakKey := dynAssocArgKeys_mkKey_all_isNone entry.typeArgDynAssocArgKeys
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))) hdakAllNone hdakMk
      rw [dynAssocArgKeys_all_isNone_norm] at hdakKey
      have hdak1 : ∀ i, (entry.typeArgDynAssocArgKeys.getD i []).all Option.isNone = true := by
        intro i
        cases hx : entry.typeArgDynAssocArgKeys[i]? with
        | none => simp [List.getD_eq_getElem?_getD, hx]
        | some dak =>
          simp only [List.getD_eq_getElem?_getD, hx, Option.getD_some]
          simp only [List.all_eq_true] at hdakAllNone
          exact List.all_eq_true.mpr (hdakAllNone dak (List.mem_of_getElem? hx))
      have hdak2 : ∀ r ∈ rTys, r.dynAssocArgKeys.all Option.isNone = true := by
        intro r hr
        simp only [List.all_eq_true, List.mem_map] at hdakKey
        exact List.all_eq_true.mpr (hdakKey r.dynAssocArgKeys ⟨r, hr, rfl⟩)
      have hdavMk : (mkDynAssocValKeysKeyEntry entry.typeArgDynAssocValKeys).matchesKey
          0 [] [] [] [] [] [] [] [] (rTys.map (·.dynAssocValKeys)) [] [] = true := by
        unfold OracleEntry.matchesKey
        change (true && true && true && true && true && true && true && true && true && _ && true && true) = true
        simp only [Bool.true_and, Bool.and_true]
        exact hdav
      have hdavEq := dynAssocValKeys_mkKey_eq entry.typeArgDynAssocValKeys
        (rTys.map (·.dynAssocValKeys)) (by simpa [hrLen] using hdavLen) hdavMk
      have hdavRel : ∀ i (hi : i < rTys.length),
          normDynAssocValKeys (entry.typeArgDynAssocValKeys.getD i []) =
            normDynAssocValKeys (rTys[i]'hi).dynAssocValKeys := by
        intro i hi
        have hi' : i < (rTys.map (·.dynAssocValKeys)).length := by simpa using hi
        simpa using hdavEq i hi'
      have hnomRel : ∀ i (hi : i < rTys.length),
          entry.typeArgNominalKeys.getD i .unknown = (rTys[i]'hi).nominalKey := by
        intro i hi
        simp only [beq_iff_eq] at hnom
        simp [List.getD_eq_getElem?_getD, hnom, hi]
      have hrawRel : ∀ i (hi : i < rTys.length),
          entry.typeArgRawMarkers.getD i none = (rTys[i]'hi).rawMarkersOpt :=
        normRawMarkers_match_getD_eq rTys hraw
      have henvMeta : MonoEnvMetaEq entryEnv adtEnv := by
        refine ⟨?_, rfl, ?_, trivial⟩
        · dsimp only [entryEnv, adtEnv, rTys']
          exact metaListRel_zipIdx_map_entry_keys rTys entry.typeArgDynAssocs
            entry.typeArgDynAssocArgKeys entry.typeArgDynAssocValKeys entry.typeArgNominalKeys
            entry.typeArgRawMarkers hisCycle hda1 hda2 hdak1 hdak2 hdavRel hnomRel hrawRel
        · dsimp only [entryEnv, adtEnv]
          rw [h3, hrNil]
          trivial
      exact resolvePoly?_ty_pointee_eq_of_stripped_meta hnoDynRef hnoReprCEnum hnoDynTrait hnomPure
        henvMeta hr₁ hr₂

/-- Non-vacuity smoke test verifying `OracleDeclExactNonLegacy.of_zero_traitClauses` fires on a
    Charon-shaped generic ADT oracle entry (with populated `typeArgNominalKeys`,
    `typeArgDynAssocValKeys := [[]]`, `typeArgDynAssocArgKeys := [[]]`, `typeArgDynAssocs := [[]]`). -/
theorem oracleDeclExactNonLegacy_charonGenericAdt_smoke {T : Type} [Target T] {prog : Program} :
    let u64Ty : IntType := { signed := .Unsigned, size := Size.fromBytesConst 8 }
    let bundle : PolyBundle := {
      crateName := "charon_generic_adt_smoke"
      targetTriple := "x86_64-unknown-linux-gnu"
      targetPtrBytes := 8
      polyTypes := #[
        PolyTyDef.TypeVar 0 0,
        PolyTyDef.Int u64Ty,
        PolyTyDef.Adt 0 [1] [] []
      ]
      monoTypes := #[]
      traitRefs := #[]
      oracle := {
        entries := [{
          declId := 0
          name := "Wrap<u64>"
          typeArgs := [Ty.Int u64Ty]
          typeArgPointees := [{
            layout := .Sized (Size.fromBytesConst 8) Align.ONE
            inhabited := true
            unsafe_cells := .Sized []
            freeze := true
            unpin := true
          }]
          typeArgPointeeOnly := [false]
          typeArgDynAssocs := [[]]
          typeArgDynAssocArgKeys := [[]]
          typeArgDynAssocValKeys := [[]]
          typeArgNominalKeys := [.int u64Ty]
          constArgs := []
          traitRefs := []
          resolvedTraitArgs := []
          monoTy := Ty.Tuple [(Size.ZERO, Ty.Int u64Ty)]
            ⟨Size.fromBytesConst 8, Align.ONE, none⟩ none
          pointeeInfo := some {
            layout := .Sized (Size.fromBytesConst 8) Align.ONE
            inhabited := true
            unsafe_cells := .Sized []
            freeze := true
            unpin := true
          }
          markerTraitsExact := true
        }]
      }
      adts := #[{
        id := 0
        name := "Wrap"
        numTypeVars := 1
        numConstVars := 0
        numTraitClauses := 0
        isUnsafeCell := false
        isBox := false
        kind := .Struct [0]
      }]
      traits := #[]
      traitImpls := #[]
      globals := #[]
      functions := #[]
      startFn := none
      hasReprCEnum := false
    }
    OracleDeclExactNonLegacy T prog bundle 0 := by
  intro u64Ty bundle
  refine OracleDeclExactNonLegacy.of_zero_traitClauses ?_ ?_ ?_ ?_ rfl ?_ ?_
  · intro adt hadt
    have hfind : findAdt? bundle 0 =
        .ok {
          id := 0, name := "Wrap", numTypeVars := 1, numConstVars := 0,
          numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [0] } := rfl
    rw [hfind] at hadt
    cases hadt
    rfl
  · intro _ _ tArgs cArgs trArgs hmem
    change PolyTyDef.Adt 0 tArgs cArgs trArgs ∈
        [PolyTyDef.TypeVar 0 0, PolyTyDef.Int u64Ty, PolyTyDef.Adt 0 [1] [] []] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
    rfl
  · intro entry hmem _
    cases hmem with
    | head => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | tail _ hnil => cases hnil
  · intro tr hmem
    cases hmem
  · intro p hmem
    change p ∈ [PolyTyDef.TypeVar 0 0, PolyTyDef.Int u64Ty, PolyTyDef.Adt 0 [1] [] []] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> trivial
  · refine ⟨?_, ?_⟩
    · intro id pty hsome
      rcases id with _ | _ | _ | k <;> simp [bundle] at hsome
      · subst hsome; trivial
      · subst hsome; trivial
      · subst hsome; trivial
    · intro tr hmem
      cases hmem

theorem getPolyTy?_mem_polyTypes {bundle : PolyBundle} {id : PolyTyId} {defn : PolyTyDef}
    (h : getPolyTy? bundle id = .ok defn) : defn ∈ bundle.polyTypes.toList :=
  getPolyTy?_mem h

private theorem list_map_zip_zipIdx_eq (rTys : List ResolvedTy)
    {tys : List Ty} {pts : List PointeeInfo} {pos : List Bool}
    {nts : List ReprCNicheTree}
    (das : List (List (Nat × Nat × List Nat × Option DynAssocVal)))
    (daArgKeys : List (List (Option DynTraitArgKey)))
    (daValKeys : List (List NominalTyKey))
    (nomKeys : List NominalTyKey)
    (rawMarkers : List (Option (Bool × Bool)))
    (htys : tys = rTys.map (·.ty))
    (hpts : pts = rTys.map (·.pointee))
    (hpos : pos = rTys.map (·.isPointeeOnly))
    (hnts : ∀ i (hi : i < rTys.length), nts.getD i .none = (rTys[i]'hi).nicheTree) :
    ((tys.zip pts).zipIdx.map fun ((t, p), idx) =>
      let (ru?, ruu?) := match rawMarkers.getD idx none with
        | some (u, uu) => (some u, some uu)
        | none => (none, none)
      ({ ty := t, pointee := p, isPointeeOnly := pos.getD idx false,
         nicheTree := nts.getD idx .none, dynAssocs := das.getD idx [],
         dynAssocArgKeys := daArgKeys.getD idx [],
         dynAssocValKeys := daValKeys.getD idx [],
         nominalKey := nomKeys.getD idx .unknown,
         rawUnpin? := ru?, rawUnsafeUnpin? := ruu? } : ResolvedTy)) =
      (rTys.zipIdx).map (fun (r, idx) =>
        { r with isCycleStub := false, poTree := .plain, dynAssocs := das.getD idx [],
                 dynAssocDestructs := [],
                 dynAssocArgKeys := daArgKeys.getD idx [],
                 dynAssocValKeys := daValKeys.getD idx [],
                 nominalKey := nomKeys.getD idx .unknown,
                 rawUnpin? := (rawMarkers.getD idx none).map Prod.fst,
                 rawUnsafeUnpin? := (rawMarkers.getD idx none).map Prod.snd }) := by
  subst htys hpts hpos
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < rTys.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    have hni := hnts i hi
    simp only [List.getD_eq_getElem?_getD] at hni
    simp only [Option.getD_some, hni, List.getElem_map]
    cases rawMarkers[i]?.getD none <;> rfl

private theorem nicheTreesMatch_getD_eq (rTys : List ResolvedTy) {nts : List ReprCNicheTree}
    (hntKey : (if nts.isEmpty then (normNicheTrees (rTys.map (·.nicheTree))).all (· == .none)
      else if (normNicheTrees (rTys.map (·.nicheTree))).isEmpty then nts.all (· == .none)
      else nts == normNicheTrees (rTys.map (·.nicheTree))) = true) :
    ∀ i (hi : i < rTys.length), nts.getD i .none = (rTys[i]'hi).nicheTree := by
  have hall_none : ∀ (xs : List ReprCNicheTree), xs.all (· == .none) = true →
      ∀ i, xs.getD i .none = .none := by
    intro xs h i
    simp only [List.all_eq_true, beq_iff_eq] at h
    cases hx : xs[i]? with
    | none => simp [List.getD_eq_getElem?_getD, hx]
    | some v =>
      simp only [List.getD_eq_getElem?_getD, hx, Option.getD_some]
      exact h v (List.mem_of_getElem? hx)
  have hnorm_all_none :
      (normNicheTrees (rTys.map (·.nicheTree))).all (· == .none) = true →
      (rTys.map (·.nicheTree)).all (· == .none) = true := by
    intro h
    unfold normNicheTrees at h
    split at h
    · assumption
    · exact h
  have hnorm_empty :
      (normNicheTrees (rTys.map (·.nicheTree))).isEmpty = true →
      (rTys.map (·.nicheTree)).all (· == .none) = true := by
    intro h
    unfold normNicheTrees at h
    split at h
    · assumption
    · rename_i hnot
      cases hm : (rTys.map (·.nicheTree)) with
      | nil => simp
      | cons _ _ => rw [hm] at h; simp at h
  intro i hi
  cases hne1 : nts.isEmpty with
  | true =>
    simp only [hne1, ↓reduceIte] at hntKey
    have hnts_nil : nts = [] := List.isEmpty_iff.mp hne1
    have hall := hnorm_all_none hntKey
    have hr := hall_none (rTys.map (·.nicheTree)) hall i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] at hr
    simp [hnts_nil, hr]
  | false =>
    simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hntKey
    cases hne2 : (normNicheTrees (rTys.map (·.nicheTree))).isEmpty with
    | true =>
      simp only [hne2, ↓reduceIte] at hntKey
      have hall_r := hnorm_empty hne2
      have h1 := hall_none nts hntKey i
      have h2 := hall_none (rTys.map (·.nicheTree)) hall_r i
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some] at h2
      rw [h1, h2]
    | false =>
      simp only [hne2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hntKey
      have hnot_all : ¬ (rTys.map (·.nicheTree)).all (· == .none) = true := by
        intro ha
        have he : (normNicheTrees (rTys.map (·.nicheTree))).isEmpty = true := by
          simp [normNicheTrees, ha]
        rw [he] at hne2; cases hne2
      have hnorm_eq : normNicheTrees (rTys.map (·.nicheTree)) = rTys.map (·.nicheTree) := by
        simp [normNicheTrees, hnot_all]
      rw [hnorm_eq] at hntKey
      rw [hntKey]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

private theorem except_ite_throw_else_pure_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : ((if c = true then (throw msg : Except String Unit) else pure ()) >>= fun _ => k) = .ok x) :
    k = .ok x := by
  cases c <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind] at h
  exact h

private theorem list_mapM_except_eq_map {α β : Type} (f : α → Except String β) (g : α → β)
    (hf : ∀ x y, f x = .ok y → y = g x) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → ys = xs.map g
  | [], ys, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    obtain ⟨y, hy, hrest⟩ := except_bind_ok h
    obtain ⟨zs, hzs, heq⟩ := except_bind_ok hrest
    simp only [pure, Except.pure, Except.ok.injEq] at heq
    subst heq
    rw [hf x y hy, list_mapM_except_eq_map f g hf xs zs hzs, List.map_cons]

private theorem buildEntryEnv?_eq_of_key_parts {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {rTys : List ResolvedTy} {mConsts : List Int} {entryEnv : MonoEnv}
    (htyEq : entry.typeArgs = rTys.map (·.ty))
    (hcEq : entry.constArgs = mConsts)
    (hptKey : (entry.typeArgPointees == rTys.map (·.pointee)) = true)
    (hpoKey : (if entry.typeArgPointeeOnly.isEmpty then (rTys.map (·.isPointeeOnly)).all (!·)
      else if (rTys.map (·.isPointeeOnly)).isEmpty then entry.typeArgPointeeOnly.all (!·)
      else entry.typeArgPointeeOnly == rTys.map (·.isPointeeOnly)) = true)
    (hntKey : (if entry.typeArgNicheTrees.isEmpty then (normNicheTrees (rTys.map (·.nicheTree))).all (· == .none)
      else if (normNicheTrees (rTys.map (·.nicheTree))).isEmpty then entry.typeArgNicheTrees.all (· == .none)
      else entry.typeArgNicheTrees == normNicheTrees (rTys.map (·.nicheTree))) = true)
    (hptsLen : entry.typeArgPointees.length = entry.typeArgs.length)
    (hpoLen : entry.typeArgPointeeOnly.length = entry.typeArgs.length)
    (htrNonLegacy : !entry.resolvedTraitArgs.isEmpty ∨ entry.traitRefs = [])
    (hbuild : buildEntryEnv? T bundle entry = .ok entryEnv) :
    entryEnv = { tyArgs := (rTys.zipIdx).map (fun (r, idx) =>
                   { r with isCycleStub := false, poTree := .plain,
                            dynAssocs := entry.typeArgDynAssocs.getD idx [],
                            dynAssocDestructs := [],
                            dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
                            dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
                            nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
                            rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
                            rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd }),
                 constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } := by
  have hptsEq : entry.typeArgPointees = rTys.map (·.pointee) := beq_iff_eq.mp hptKey
  have hposEq : entry.typeArgPointeeOnly = rTys.map (·.isPointeeOnly) := by
    cases hr : rTys with
    | nil =>
      rw [hr] at htyEq
      simp only [List.map_nil] at htyEq
      rw [htyEq, List.length_nil] at hpoLen
      exact List.length_eq_zero_iff.mp hpoLen
    | cons r0 rs =>
      cases hne1 : entry.typeArgPointeeOnly with
      | nil =>
        have hlen : entry.typeArgPointeeOnly.length = (r0 :: rs).length := by
          rw [hpoLen, htyEq, hr, List.length_map]
        rw [hne1] at hlen; simp at hlen
      | cons b0 bs =>
        have hpo' : ((b0 :: bs) == (r0.isPointeeOnly :: rs.map (·.isPointeeOnly))) = true := by
          have hpoKey' := hpoKey
          rw [hne1, hr, List.map_cons] at hpoKey'
          exact hpoKey'
        have hbeq := beq_iff_eq.mp hpo'
        rw [List.map_cons]
        exact hbeq
  have hntsEq : ∀ i (hi : i < rTys.length),
      entry.typeArgNicheTrees.getD i .none = (rTys[i]'hi).nicheTree :=
    nicheTreesMatch_getD_eq rTys hntKey
  have hrTysEq : ((entry.typeArgs.zip entry.typeArgPointees).zipIdx.map fun ((t, p), idx) =>
      let (ru?, ruu?) := match entry.typeArgRawMarkers.getD idx none with
        | some (u, uu) => (some u, some uu)
        | none => (none, none)
      ({ ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false,
         nicheTree := entry.typeArgNicheTrees.getD idx .none,
         dynAssocs := entry.typeArgDynAssocs.getD idx [],
         dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
         dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
         nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
         rawUnpin? := ru?, rawUnsafeUnpin? := ruu? } : ResolvedTy)) =
      (rTys.zipIdx).map (fun (r, idx) =>
        { r with isCycleStub := false, poTree := .plain, dynAssocs := entry.typeArgDynAssocs.getD idx [],
                 dynAssocDestructs := [],
                 dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
                 dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
                 nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
                 rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
                 rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd }) :=
    list_map_zip_zipIdx_eq rTys entry.typeArgDynAssocs entry.typeArgDynAssocArgKeys
      entry.typeArgDynAssocValKeys entry.typeArgNominalKeys entry.typeArgRawMarkers
      htyEq hptsEq hposEq hntsEq
  dsimp only at hrTysEq
  unfold buildEntryEnv? at hbuild
  cases hadt : bundle.adts.find? (·.id == entry.declId) with
  | none => simp [hadt, throw, throwThe, MonadExceptOf.throw] at hbuild
  | some adt =>
    rw [hadt] at hbuild; dsimp only [bind, Except.bind] at hbuild
    replace hbuild := except_ite_throw_ok hbuild
    replace hbuild := except_ite_throw_ok hbuild
    replace hbuild := except_ite_throw_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    replace hbuild := except_ite_throw_else_pure_ok hbuild
    have hlenEq : (entry.typeArgPointees.length == entry.typeArgs.length) = true := beq_iff_eq.mpr hptsLen
    simp only [hlenEq, ↓reduceIte] at hbuild
    obtain ⟨rTypeArgs, hmkMap, hbuild⟩ := except_bind_ok hbuild
    have hrTypeArgs : rTypeArgs = (rTys.zipIdx).map (fun (r, idx) =>
        { r with isCycleStub := false, poTree := .plain,
                 dynAssocs := entry.typeArgDynAssocs.getD idx [],
                 dynAssocDestructs := [],
                 dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
                 dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
                 nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
                 rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
                 rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd }) := by
      have hmk := list_mapM_except_eq_map
        (fun ((t, p), idx) => do
          let (ru?, ruu?) ← match entry.typeArgRawMarkers.getD idx none with
            | some (u, uu) =>
              if p.unpin != (u && uu) then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} PointeeInfo.unpin={p.unpin} disagrees with typeArgRawMarkers=({u}, {uu})"
              pure (some u, some uu)
            | none => pure (none, none)
          pure { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false,
                 nicheTree := entry.typeArgNicheTrees.getD idx .none,
                 dynAssocs := entry.typeArgDynAssocs.getD idx [],
                 dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
                 dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
                 nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
                 rawUnpin? := ru?, rawUnsafeUnpin? := ruu? })
        (fun ((t, p), idx) =>
          let (ru?, ruu?) := match entry.typeArgRawMarkers.getD idx none with
            | some (u, uu) => (some u, some uu)
            | none => (none, none)
          { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false,
            nicheTree := entry.typeArgNicheTrees.getD idx .none,
            dynAssocs := entry.typeArgDynAssocs.getD idx [],
            dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
            dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
            nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
            rawUnpin? := ru?, rawUnsafeUnpin? := ruu? })
        (fun ((t, p), idx) y hy => by
          dsimp only at hy
          cases hm : entry.typeArgRawMarkers.getD idx none with
          | none =>
            rw [hm] at hy
            simp only [pure, Except.pure, Except.ok.injEq, bind, Except.bind] at hy
            dsimp only; rw [hm]; exact hy.symm
          | some uv =>
            rw [hm] at hy
            dsimp only at hy
            replace hy := except_ite_throw_ok hy
            simp only [pure, Except.pure, Except.ok.injEq, bind, Except.bind] at hy
            dsimp only; rw [hm]; exact hy.symm)
        _ rTypeArgs hmkMap
      exact hmk.trans hrTysEq
    have hret : ({ tyArgs := rTypeArgs, constArgs := entry.constArgs, traitArgs := entry.resolvedTraitArgs } : MonoEnv) = entryEnv := by
      cases htrEmpty : entry.resolvedTraitArgs.isEmpty with
      | false =>
        simp only [htrEmpty, Bool.not_false, ↓reduceIte] at hbuild
        cases htrRefs : entry.traitRefs.isEmpty with
        | true =>
          simp only [htrRefs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hbuild
          split at hbuild
          · simp [throw, throwThe, MonadExceptOf.throw] at hbuild
          · split at hbuild
            · cases hbuild
            · exact Except.ok.inj hbuild
        | false =>
          simp only [htrRefs, Bool.not_false, ↓reduceIte] at hbuild
          split at hbuild
          · simp [throw, throwThe, MonadExceptOf.throw] at hbuild
          · split at hbuild
            · cases hbuild
            · dsimp only [pure, Except.pure] at hbuild
              split at hbuild
              · simp [throw, throwThe, MonadExceptOf.throw] at hbuild
              · split at hbuild
                · cases hbuild
                · exact Except.ok.inj hbuild
      | true =>
        have htrNil : entry.resolvedTraitArgs = [] := by
          cases hrt : entry.resolvedTraitArgs with
          | nil => rfl
          | cons _ _ => rw [hrt] at htrEmpty; simp at htrEmpty
        have hrefsNil : entry.traitRefs = [] := by
          rcases htrNonLegacy with hne | hnil
          · simp [htrEmpty] at hne
          · exact hnil
        simp only [htrEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrefsNil, List.mapM_nil,
          pure, Except.pure] at hbuild
        rw [htrNil]
        split at hbuild
        · simp [throw, throwThe, MonadExceptOf.throw] at hbuild
        · split at hbuild
          · cases hbuild
          · exact Except.ok.inj hbuild
    rw [← hret, hrTypeArgs, hcEq]

/-- Reconstruct `entryEnv` (modulo `isCycleStub := false, poTree := .plain` and oracle-arg keys on `rTys`)
    when `entry.matchesKeyDestructCompat` succeeds on a non-legacy oracle entry. -/
theorem buildEntryEnv?_of_matchesKeyDestructCompat {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {declId : Nat}
    {rTys : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDaArgKeys : List (List (Option DynTraitArgKey))}
    {mDaValKeys : List (List NominalTyKey)}
    {mNomKeys : List NominalTyKey}
    {mRawMarkers : List (Option (Bool × Bool))}
    {entryEnv : MonoEnv}
    (hcompat : entry.matchesKeyDestructCompat declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee))
      rTraits (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
      mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true)
    (hptsLen : entry.typeArgPointees.length = entry.typeArgs.length)
    (hpoLen : entry.typeArgPointeeOnly.length = entry.typeArgs.length)
    (htrNonLegacy : !entry.resolvedTraitArgs.isEmpty ∨ entry.traitRefs = [])
    (hbuild : buildEntryEnv? T bundle entry = .ok entryEnv) :
    entryEnv = { tyArgs := (rTys.zipIdx).map (fun (r, idx) =>
                   { r with isCycleStub := false, poTree := .plain,
                            dynAssocs := entry.typeArgDynAssocs.getD idx [],
                            dynAssocDestructs := [],
                            dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
                            dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
                            nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
                            rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
                            rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd }),
                 constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } := by
  unfold OracleEntry.matchesKeyDestructCompat at hcompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
  rcases hcompat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htyEq⟩, hcEq⟩, hptEq⟩, _⟩, hpoKey⟩, hntKey⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact buildEntryEnv?_eq_of_key_parts htyEq hcEq (beq_iff_eq.mpr hptEq) hpoKey hntKey hptsLen hpoLen htrNonLegacy hbuild

/-- Reconstruct `entryEnv` when `entry.matchesKey` succeeds on a non-legacy oracle entry. -/
theorem buildEntryEnv?_eq_of_matchesKey {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {declId : Nat}
    {rTys : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDaArgKeys : List (List (Option DynTraitArgKey))}
    {mDaValKeys : List (List NominalTyKey)}
    {mNomKeys : List NominalTyKey}
    {mRawMarkers : List (Option (Bool × Bool))}
    {entryEnv : MonoEnv}
    (hkey : entry.matchesKey declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
      (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
      mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true)
    (hptsLen : entry.typeArgPointees.length = entry.typeArgs.length)
    (hpoLen : entry.typeArgPointeeOnly.length = entry.typeArgs.length)
    (htrNonLegacy : !entry.resolvedTraitArgs.isEmpty ∨ entry.traitRefs = [])
    (hbuild : buildEntryEnv? T bundle entry = .ok entryEnv) :
    entryEnv.tyArgs = (rTys.zipIdx).map (fun (r, idx) =>
      { r with isCycleStub := false, poTree := .plain,
               dynAssocs := entry.typeArgDynAssocs.getD idx [],
               dynAssocDestructs := [],
               dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
               dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
               nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
               rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
               rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd }) ∧
    entryEnv.constArgs = mConsts ∧
    (entryEnv.traitArgs == rTraits) = true := by
  unfold OracleEntry.matchesKey at hkey
  simp only [Bool.and_eq_true, beq_iff_eq] at hkey
  rcases hkey with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htyEq⟩, hcEq⟩, hptEq⟩, htrEq⟩, hpoKey⟩, hntKey⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hbase := buildEntryEnv?_eq_of_key_parts htyEq hcEq (beq_iff_eq.mpr hptEq) hpoKey hntKey hptsLen hpoLen htrNonLegacy hbuild
  have htrBeq : (entry.resolvedTraitArgs == rTraits) = true := htrEq
  subst hbase
  exact ⟨rfl, rfl, htrBeq⟩

private theorem resolvePoly?_adt_oracle_repr_gen {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fuel : Nat} {needSelfTrees : Bool} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hres : resolvePoly? T bundle env id false (fuel + 1) needSelfTrees = .ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (entry : OracleEntry) (spec : AdtReprSpec),
      MonoEnvWf T prog { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } ∧
      bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = some entry ∧
      entry ∈ bundle.oracle.entries ∧
      entry.matchesKeyDestructCompat declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = true ∧
      entry.pointeeOnly = false ∧
      entry.monoTy = r.ty ∧
      entry.pointeeInfo = some r.pointee ∧
      r.isPointeeOnly = false ∧
      buildEntrySpec? T bundle entry = .ok (spec,
        { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) ∧
      AdtHasRepr T prog spec
        { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
        bundle.cEnumMinBytes ∧
      tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
        resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
          (needSelfTrees && bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rTys ∧
      cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts ∧
      trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rTraits := by
  have hr_po := resolvePoly?_not_pointeeOnly (fuel + 1) env id r hres
  obtain ⟨rTys, mConsts, rTraits, entry, pi, po, nt, hforT, hforC, hforTr, hlook, hpiEq0, hpo_f, hr_eq⟩ :=
    resolvePoly?_adt_entry_some_ok hget hadt hnotAlias hres
  have hrTys_wf : ∀ x ∈ rTys, ResolvedTyWf T prog x := by
    refine forIn_list_except_all tArgs.zipIdx (ResolvedTyWf T prog) _ ?_ ?_ [] (fun _ h0 => by cases h0) rTys hforT
    · intro p _ acc hacc acc' hs x hx
      obtain ⟨r1, hr1, hret⟩ := except_bind_ok hs
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hret
      subst hret
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc x hx
      · exact resolvePoly?_wf hOracle hBundle henv hr1
    · intro p _ acc _ acc' hs
      obtain ⟨_, _, hret⟩ := except_bind_ok hs
      simp [pure, Except.pure] at hret
  have hrTraits_wf : ∀ tr ∈ rTraits, ResolvedTraitRefWf T prog tr := by
    refine forIn_list_append_all trArgs _ (ResolvedTraitRefWf T prog) ?_ [] (fun _ h0 => by cases h0) rTraits hforTr
    intro tr0 _ b hb
    exact resolveTraitRef?_wf hOracle hBundle henv hb
  have hadtEnv_wf : MonoEnvWf T prog { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } :=
    ⟨hrTys_wf, hrTraits_wf, fun _ h0 => by cases h0⟩
  have hpo := hpo_f rfl
  have htyEq : entry.monoTy = r.ty := by rw [hr_eq]
  have hpiEq : entry.pointeeInfo = some r.pointee := by rw [hr_eq, hpiEq0]
  obtain ⟨hmem, hcompat⟩ := oracle_lookup?_mem hlook
  obtain ⟨spec, r0, hspec, hrepr⟩ := hOracle.2 entry hmem
  have hr0 := buildEntrySpec?_r_eq hspec hpiEq
  subst hr0
  rw [htyEq] at hspec hrepr
  exact ⟨rTys, mConsts, rTraits, entry, spec, hadtEnv_wf, hlook, hmem, hcompat,
    hpo, htyEq, hpiEq, hr_po, hspec, hrepr,
    forIn_nil_append_eq_mapM (by simpa using hforT),
    forIn_nil_append_eq_mapM hforC,
    forIn_nil_append_eq_mapM hforTr⟩

/-- Extraction bridge for resolving an `.Adt` type with `allowPointeeOnly = false`:
    extracts the resolved generic arguments `(rTys, mConsts, rTraits)` with `MonoEnvWf`,
    the matching `OracleEntry` and `AdtReprSpec`, the `AdtHasRepr` witness, and the caller
    `mapM` resolutions under `env`. -/
theorem resolvePoly?_adt_oracle_repr {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hres : resolvePoly? T bundle env id false (fuel + 1) = .ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (entry : OracleEntry) (spec : AdtReprSpec),
      MonoEnvWf T prog { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } ∧
      bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = some entry ∧
      entry ∈ bundle.oracle.entries ∧
      entry.matchesKeyDestructCompat declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = true ∧
      entry.pointeeOnly = false ∧
      entry.monoTy = r.ty ∧
      entry.pointeeInfo = some r.pointee ∧
      r.isPointeeOnly = false ∧
      buildEntrySpec? T bundle entry = .ok (spec,
        { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) ∧
      AdtHasRepr T prog spec
        { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
        bundle.cEnumMinBytes ∧
      tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
        resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
          (bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rTys ∧
      cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts ∧
      trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rTraits :=
  resolvePoly?_adt_oracle_repr_gen hOracle hBundle henv hget hadt hnotAlias hres

private theorem enum_forIn_eq_mapM {T : Type} [Target T] {α : Type}
    (bundle : PolyBundle) (env : MonoEnv)
    (exFn : (String × Int × List PolyTyId) → List ResolvedTy → List α)
    (variants : List (String × Int × List PolyTyId))
    (accVars : List (Int × List ResolvedTy)) (accEx : List α)
    (resVars : List (Int × List ResolvedTy)) (resEx : List α)
    (h : forIn (m := Except String) variants (accVars, accEx)
      (fun (x : String × Int × List PolyTyId)
           (__s : List (Int × List ResolvedTy) × List α) => do
        let rFs ← x.2.snd.mapM (resolvePoly? T bundle env)
        pure (ForInStep.yield (__s.fst ++ [(x.2.fst, rFs)], __s.snd ++ exFn x rFs)))
      = (.ok (resVars, resEx) : Except String _)) :
    ∃ vs, variants.mapM (m := Except String)
      (fun ((_, disc, fs) : String × Int × List PolyTyId) => do
        let rFs ← fs.mapM (resolvePoly? T bundle env)
        pure (disc, rFs)) = .ok vs ∧ resVars = accVars ++ vs := by
  induction variants generalizing accVars accEx with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], rfl, by simpa using h.1.symm⟩
  | cons hd tl ih =>
    rcases hd with ⟨vn, disc, fs⟩
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hmap : fs.mapM (resolvePoly? T bundle env) with
    | error e => simp [hmap] at h
    | ok rFs =>
      simp only [hmap, pure, Except.pure] at h
      obtain ⟨vs, hvs, hres⟩ := ih _ _ h
      refine ⟨(disc, rFs) :: vs, ?_, by simpa [List.append_assoc] using hres⟩
      simp only [List.mapM_cons, bind, Except.bind, hmap, pure, Except.pure] at hvs ⊢
      rw [hvs]

private theorem buildEntrySpec?_struct_eq {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {spec : AdtReprSpec} {r0 : ResolvedTy}
    (hadt : findAdt? bundle entry.declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hpo : entry.pointeeOnly = false)
    (hkind : adt.kind = .Struct fields)
    (hpi : entry.pointeeInfo = some r0.pointee)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r0)) :
    ∃ entryEnv rFields,
      buildEntryEnv? T bundle.withFreshClosures entry = .ok entryEnv ∧
      fields.mapM (resolvePoly? T bundle.withFreshClosures entryEnv) = .ok rFields ∧
      spec = .struct rFields adt.repr (adt.isUnsafeCell || adt.isUnsafePinned)
        adt.isPhantomPinned
        (adt.name == "Tuple0" || adt.name == "()") := by
  have hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) = some adt := by
    unfold findAdt? at hadt
    cases hf : bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt
    | some a => simp only [hf, pure, Except.pure, Except.ok.injEq] at hadt; subst hadt; exact hf
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_ite_throw_ok hspec
  rw [hfind] at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  rw [hpi] at hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_ite_false_ok hnotBox hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_ite_false_ok hpo hspec
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok hspec
  rw [hkind] at hrest
  dsimp only at hrest
  obtain ⟨rFields, hmap, hret⟩ := except_bind_ok hrest
  obtain ⟨w, hw, hret2⟩ := except_bind_ok hret
  replace hw := except_letFun_ok hw
  simp only [pure, Except.pure, Except.ok.injEq] at hw
  obtain ⟨_, _, hret3⟩ := except_bind_ok hret2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret3
  refine ⟨entryEnv, rFields, hbuild, hmap, ?_⟩
  rw [← hw] at hret3
  exact hret3.1.symm

private theorem buildEntrySpec?_union_eq {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {spec : AdtReprSpec} {r0 : ResolvedTy}
    (hadt : findAdt? bundle entry.declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hpo : entry.pointeeOnly = false)
    (hkind : adt.kind = .Union fields)
    (hpi : entry.pointeeInfo = some r0.pointee)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r0)) :
    ∃ entryEnv rFields,
      buildEntryEnv? T bundle.withFreshClosures entry = .ok entryEnv ∧
      fields.mapM (resolvePoly? T bundle.withFreshClosures entryEnv) = .ok rFields ∧
      spec = .union rFields adt.repr adt.isPhantomPinned := by
  have hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) = some adt := by
    unfold findAdt? at hadt
    cases hf : bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt
    | some a => simp only [hf, pure, Except.pure, Except.ok.injEq] at hadt; subst hadt; exact hf
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_ite_throw_ok hspec
  rw [hfind] at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  rw [hpi] at hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_ite_false_ok hnotBox hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_ite_false_ok hpo hspec
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok hspec
  rw [hkind] at hrest
  dsimp only at hrest
  obtain ⟨rFields, hmap, hret⟩ := except_bind_ok hrest
  obtain ⟨w, hw, hret2⟩ := except_bind_ok hret
  replace hw := except_letFun_ok hw
  simp only [pure, Except.pure, Except.ok.injEq] at hw
  obtain ⟨_, _, hret3⟩ := except_bind_ok hret2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret3
  refine ⟨entryEnv, rFields, hbuild, hmap, ?_⟩
  rw [← hw] at hret3
  exact hret3.1.symm

private theorem buildEntrySpec?_enum_eq {T : Type} [Target T] {bundle : PolyBundle}
    {entry : OracleEntry} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)}
    {spec : AdtReprSpec} {r0 : ResolvedTy}
    (hadt : findAdt? bundle entry.declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hpo : entry.pointeeOnly = false)
    (hkind : adt.kind = .Enum variants)
    (hpi : entry.pointeeInfo = some r0.pointee)
    (hspec : buildEntrySpec? T bundle entry = .ok (spec, r0)) :
    ∃ entryEnv rVars,
      buildEntryEnv? T bundle.withFreshClosures entry = .ok entryEnv ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (resolvePoly? T bundle.withFreshClosures entryEnv)
        pure (disc, rFs)) = .ok rVars ∧
      spec = .enum rVars adt.repr adt.isPhantomPinned adt.enumDiscrTy := by
  have hfind : (bundle.withFreshClosures).adts.find? (·.id == entry.declId) = some adt := by
    unfold findAdt? at hadt
    cases hf : bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt
    | some a => simp only [hf, pure, Except.pure, Except.ok.injEq] at hadt; subst hadt; exact hf
  unfold buildEntrySpec? buildEntrySpecFresh? at hspec
  replace hspec := except_ite_throw_ok hspec
  rw [hfind] at hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  rw [hpi] at hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_ite_false_ok hnotBox hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_letFun_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_have_jp_ite_throw_ok hspec
  replace hspec := except_app_unit_ite_false_ok hpo hspec
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok hspec
  rw [hkind] at hrest
  dsimp only at hrest
  obtain ⟨⟨rVars, _⟩, hfor, hret⟩ := except_bind_ok hrest
  obtain ⟨rVars', hmap, rfl⟩ :=
    enum_forIn_eq_mapM (T := T) bundle.withFreshClosures entryEnv _ variants [] [] rVars _ hfor
  obtain ⟨w, hw, hret2⟩ := except_bind_ok hret
  simp only [pure, Except.pure, Except.ok.injEq] at hw
  obtain ⟨_, _, hret3⟩ := except_bind_ok hret2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret3
  refine ⟨entryEnv, rVars, hbuild, hmap, ?_⟩
  rw [← hw] at hret3
  exact hret3.1.symm

private theorem mem_of_mem_zipIdx {α : Type} {xs : List α} {x : α} {idx : Nat}
    (h : (x, idx) ∈ xs.zipIdx) : x ∈ xs := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  exact List.mem_of_getElem? h

private theorem entry_declId_of_matchesKeyDestructCompat
    {entry : OracleEntry} {declId : Nat} {mTys : List Ty} {mConsts : List Int}
    {mPts : List PointeeInfo} {rTraits : List ResolvedTraitRef} {mPo : List Bool}
    {mNt : List ReprCNicheTree} {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDaArgKeys : List (List (Option DynTraitArgKey))}
    {mDaValKeys : List (List NominalTyKey)}
    {mNomKeys : List NominalTyKey}
    {mRawMarkers : List (Option (Bool × Bool))}
    (h : entry.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa
      mDaArgKeys mDaValKeys mNomKeys mRawMarkers = true) :
    entry.declId = declId := by
  unfold OracleEntry.matchesKeyDestructCompat at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1

private theorem adt_inv_caller_conn {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    {env : MonoEnv} {id declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fuel : Nat}
    {rCallerTys : List ResolvedTy} {mConsts : List Int} {rCallerTraits : List ResolvedTraitRef}
    {entry : OracleEntry}
    (hNonLegacy : OracleDeclExactNonLegacy T prog bundle declId)
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hmem : entry ∈ bundle.oracle.entries)
    (hdeclId : entry.declId = declId)
    (hcompat : entry.matchesKeyDestructCompat declId (rCallerTys.map (·.ty)) mConsts
      (rCallerTys.map (·.pointee)) rCallerTraits (rCallerTys.map (·.isPointeeOnly))
      (normNicheTrees (rCallerTys.map (·.nicheTree)))
      (normDynAssocs (rCallerTys.map (·.dynAssocs)))
      (normDynAssocArgKeysList (rCallerTys.map (·.dynAssocArgKeys)))
      (rCallerTys.map (·.dynAssocValKeys)) (rCallerTys.map (·.nominalKey))
      (normRawMarkers (rCallerTys.map ResolvedTy.rawMarkersOpt)) = true)
    (htMap : tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
      resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
        (bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys)
    (hcMap : cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts)
    (htrMap : trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits) :
    let rTys' := (rCallerTys.zipIdx).map (fun (r, idx) =>
      { r with isCycleStub := false, poTree := .plain, dynAssocs := entry.typeArgDynAssocs.getD idx [],
               dynAssocDestructs := [],
               dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
               dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
               nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
               rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
               rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd })
    let adtEnv : MonoEnv := { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }
    cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts ∧
    (∀ x ∈ rTys', x.isCycleStub = false) ∧
    ∃ (rCT : List ResolvedTy) (rCTr : List ResolvedTraitRef),
      tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
        resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
          (bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rCT ∧
      rTys'.length = rCT.length ∧
      rTys'.map (·.ty) = rCT.map (·.ty) ∧
      rTys'.map (·.pointee) = rCT.map (·.pointee) ∧
      rTys'.map (·.isPointeeOnly) = rCT.map (·.isPointeeOnly) ∧
      rTys'.map (·.nicheTree) = rCT.map (·.nicheTree) ∧
      trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCTr ∧
      entry.resolvedTraitArgs.length = rCTr.length ∧
      ResolvedTraitRef.destructCompatList entry.resolvedTraitArgs rCTr = true ∧
      ((∀ rc ∈ rCT, rc.isCycleStub = false) →
        ∀ fid r₁ r₂,
          (match adt.kind with
           | .Struct fs | .Union fs => fid ∈ fs
           | .Enum vs => ∃ vn vd fs, (vn, vd, fs) ∈ vs ∧ fid ∈ fs
           | .Opaque | .Alias _ => False) →
          resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
          resolvePoly? T bundle { tyArgs := rCT, constArgs := mConsts, traitArgs := rCTr } fid false 64 = .ok r₂ →
          r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  intro rTys' adtEnv
  obtain ⟨hAdtTr, hEntries⟩ := hNonLegacy adt hadt
  have htrArgsLen : trArgs.length = adt.numTraitClauses :=
    hAdtTr tArgs cArgs trArgs (getPolyTy?_mem hget)
  obtain ⟨_, _, htrLen, _, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have hrCTrClauseLen : rCallerTraits.length = adt.numTraitClauses := by
    rw [← htrArgsLen]
    exact list_mapM_except_length htrMap
  have hrCTrLen : entry.resolvedTraitArgs.length = rCallerTraits.length :=
    htrLen.trans hrCTrClauseLen.symm
  refine ⟨hcMap, ?_, rCallerTys, rCallerTraits, htMap, ?_, ?_, ?_, ?_, ?_, htrMap, hrCTrLen, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hx
    rfl
  · simp [rTys']
  · apply List.ext_getElem <;> simp [rTys']
  · apply List.ext_getElem <;> simp [rTys']
  · apply List.ext_getElem <;> simp [rTys']
  · apply List.ext_getElem <;> simp [rTys']
  · unfold OracleEntry.matchesKeyDestructCompat at hcompat
    simp only [Bool.and_eq_true] at hcompat
    have htrCompat := hcompat.1.1.1.1.1.1.1.2
    rw [← list_zip_all_destructCompat_eq_destructCompatList _ _ hrCTrLen]
    exact htrCompat.2
  · intro hrc
    exact hcongr rCallerTys mConsts rCallerTraits hrCTrClauseLen hrc hcompat

/-- Struct resolution & representation inversion bridge (for non-`Box`, non-legacy oracle entries).
    Combines `resolvePoly?_adt_oracle_repr`, `buildEntryEnv?_of_matchesKeyDestructCompat`, and
    `AdtHasRepr.inv_struct` under `adtEnv := { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }`,
    and ties `adtEnv` back to the caller's resolved `(tArgs, cArgs, trArgs)` under `env`. -/
theorem resolvePoly?_struct_inv {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Struct fields)
    (hNonLegacy : OracleDeclExactNonLegacy T prog bundle declId)
    (hres : resolvePoly? T bundle env id false (fuel + 1) = .ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (sizedFields : List (Offset × Ty))
      (head : TupleHeadLayout) (unsizedField : Option Ty),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      MonoEnvWf T prog adtEnv ∧
      fields.mapM (resolvePoly? T bundle.withFreshClosures adtEnv) = .ok rFields ∧
      r.ty = .Tuple sizedFields head unsizedField ∧
      r.ty.Wf T prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.checkWf T prog = .ok () ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) ∧
      (∀ uf, unsizedField = some uf →
        ∃ hlt : sizedFields.length < rFields.length,
          sizedFields.length + 1 = rFields.length ∧
          (∀ i (hi : i < sizedFields.length),
            sizedFields[i].2 = (rFields[i]'(by omega)).ty) ∧
          uf = (rFields[sizedFields.length]'hlt).ty) ∧
      ((∀ p, adt.repr.alignModif ≠ some (.Pack p)) →
        ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
          fty.layout? T = some (.Sized fsz fal) →
          fal ≤ head.align ∧ fal.bytes ∣ off.bytes) ∧
      r.pointee.inhabited = rFields.all (·.pointee.inhabited) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = true → r.pointee.freeze = false ∧
        normalizeUnsafeCells r.pointee.unsafe_cells = allNormCellsForLayout r.pointee.layout) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → r.pointee.freeze = rFields.all (·.pointee.freeze)) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → unsizedField = none →
        ∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
          normalizeCells cells = normalizeCells (expectedTupleHeadCells sizedFields rFields)) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → ∀ uf, unsizedField = some uf →
        ∃ (hlt : sizedFields.length < rFields.length), ∃ headCells tailCells,
          r.pointee.unsafe_cells = .Tuple headCells tailCells ∧
          normalizeCells headCells = normalizeCells (expectedTupleHeadCells sizedFields (rFields.take sizedFields.length)) ∧
          normalizeUnsafeCells tailCells = normalizeUnsafeCells (rFields[sizedFields.length]'hlt).pointee.unsafe_cells) ∧
      (adt.isPhantomPinned = true → r.pointee.unpin = false) ∧
      cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts ∧
      (∀ x ∈ rTys, x.isCycleStub = false) ∧
      ∃ (rCallerTys : List ResolvedTy) (rCallerTraits : List ResolvedTraitRef),
        tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
          resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
            (bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        rTys.map (·.nicheTree) = rCallerTys.map (·.nicheTree) ∧
        trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        ((∀ rc ∈ rCallerTys, rc.isCycleStub = false) →
          ∀ fid r₁ r₂, fid ∈ fields →
            resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
            resolvePoly? T bundle { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
            r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := by
    intro inner h; rw [hkind] at h; cases h
  obtain ⟨rTys, mConsts, rTraits, entry, spec, hadtEnv_wf, _, hmem, hcompat,
    hpo, _, hpiEq, _, hspec, hrepr, htMap, hcMap, htrMap⟩ :=
    resolvePoly?_adt_oracle_repr hOracle hBundle henv hget hadt hnotAlias hres
  have hdeclId : entry.declId = declId := entry_declId_of_matchesKeyDestructCompat hcompat
  have hadtEntry : findAdt? bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rFields, hbuild, hmap, hspec_eq⟩ :=
    buildEntrySpec?_struct_eq hadtEntry hnotBox hpo hkind hpiEq
      (r0 := { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) hspec
  obtain ⟨_, hEntries⟩ := hNonLegacy adt hadt
  obtain ⟨hptsLen, hpoLen, _, htrNL, htrWf, hdaWf, _⟩ := hEntries entry hmem hdeclId
  have henvEq := buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv
  let rTys' := (rTys.zipIdx).map (fun (r, idx) =>
    { r with isCycleStub := false, poTree := .plain, dynAssocs := entry.typeArgDynAssocs.getD idx [],
             dynAssocDestructs := [],
             dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
             dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
             nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
             rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
             rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd })
  have hrTys'_wf : ∀ x ∈ rTys', ResolvedTyWf T prog x := by
    intro x hx
    obtain ⟨⟨r0, idx⟩, hmem_zip, rfl⟩ := List.mem_map.mp hx
    have hr0_wf := hadtEnv_wf.1 r0 (mem_of_mem_zipIdx hmem_zip)
    refine resolvedTyWf_with_meta hr0_wf rfl rfl ?_
    cases hda_get : entry.typeArgDynAssocs[idx]? with
    | none => simp [List.getD_eq_getElem?_getD, hda_get]; trivial
    | some da =>
      simp only [List.getD_eq_getElem?_getD, hda_get, Option.getD_some]
      exact hdaWf da (List.mem_of_getElem? hda_get)
  have entryEnv_wf : MonoEnvWf T prog
      { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } :=
    ⟨hrTys'_wf, htrWf, fun _ h0 => by cases h0⟩
  subst hspec_eq
  obtain ⟨sizedFields, head, unsizedField, hinv⟩ := AdtHasRepr.inv_struct hrepr
  dsimp only at hinv
  obtain ⟨hc, hns, rCT, rCTr, h1, h2, h3, h4, h5, h6, h7, h8, h9, hcongr⟩ :=
    adt_inv_caller_conn hNonLegacy hget hadt hmem hdeclId hcompat htMap hcMap htrMap
  exact ⟨rTys', mConsts, entry.resolvedTraitArgs, rFields, sizedFields, head, unsizedField,
    entryEnv_wf, hmap, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2,
    hc, hns, rCT, rCTr, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun hrc fid r₁ r₂ hfid => hcongr hrc fid r₁ r₂ (by rw [hkind]; exact hfid)⟩

/-- Union resolution & representation inversion bridge (for non-`Box`, non-legacy oracle entries).
    Combines `resolvePoly?_adt_oracle_repr`, `buildEntryEnv?_of_matchesKeyDestructCompat`, and
    `AdtHasRepr.inv_union` under `adtEnv := { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }`,
    and ties `adtEnv` back to the caller's resolved `(tArgs, cArgs, trArgs)` under `env`. -/
theorem resolvePoly?_union_inv {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Union fields)
    (hNonLegacy : OracleDeclExactNonLegacy T prog bundle declId)
    (hres : resolvePoly? T bundle env id false (fuel + 1) = .ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (uFields : List (Size × Ty))
      (chunks : List (Offset × Size)) (size : Size) (align : Align),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      MonoEnvWf T prog adtEnv ∧
      fields.mapM (resolvePoly? T bundle.withFreshClosures adtEnv) = .ok rFields ∧
      r.ty = .Union uFields chunks size align ∧
      r.ty.Wf T prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.layout = .Sized size align ∧
      r.pointee.checkWf T prog = .ok () ∧
      uFields.length = rFields.length ∧
      (∀ i (hi : i < rFields.length) (hu : i < uFields.length),
        (uFields[i]'hu).1 = Size.ZERO ∧ (uFields[i]'hu).2 = (rFields[i]'hi).ty) ∧
      r.pointee.inhabited = true ∧
      r.pointee.freeze = rFields.all (·.pointee.freeze) ∧
      (∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
        normalizeCells cells = normalizeCells (expectedUnionCells rFields size)) ∧
      (adt.isPhantomPinned = true → r.pointee.unpin = false) ∧
      cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts ∧
      (∀ x ∈ rTys, x.isCycleStub = false) ∧
      ∃ (rCallerTys : List ResolvedTy) (rCallerTraits : List ResolvedTraitRef),
        tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
          resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
            (bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        rTys.map (·.nicheTree) = rCallerTys.map (·.nicheTree) ∧
        trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        ((∀ rc ∈ rCallerTys, rc.isCycleStub = false) →
          ∀ fid r₁ r₂, fid ∈ fields →
            resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
            resolvePoly? T bundle { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
            r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := by
    intro inner h; rw [hkind] at h; cases h
  obtain ⟨rTys, mConsts, rTraits, entry, spec, hadtEnv_wf, _, hmem, hcompat,
    hpo, _, hpiEq, _, hspec, hrepr, htMap, hcMap, htrMap⟩ :=
    resolvePoly?_adt_oracle_repr hOracle hBundle henv hget hadt hnotAlias hres
  have hdeclId : entry.declId = declId := entry_declId_of_matchesKeyDestructCompat hcompat
  have hadtEntry : findAdt? bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rFields, hbuild, hmap, hspec_eq⟩ :=
    buildEntrySpec?_union_eq hadtEntry hnotBox hpo hkind hpiEq
      (r0 := { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) hspec
  obtain ⟨_, hEntries⟩ := hNonLegacy adt hadt
  obtain ⟨hptsLen, hpoLen, _, htrNL, htrWf, hdaWf, _⟩ := hEntries entry hmem hdeclId
  have henvEq := buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv
  let rTys' := (rTys.zipIdx).map (fun (r, idx) =>
    { r with isCycleStub := false, poTree := .plain, dynAssocs := entry.typeArgDynAssocs.getD idx [],
             dynAssocDestructs := [],
             dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
             dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
             nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
             rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
             rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd })
  have hrTys'_wf : ∀ x ∈ rTys', ResolvedTyWf T prog x := by
    intro x hx
    obtain ⟨⟨r0, idx⟩, hmem_zip, rfl⟩ := List.mem_map.mp hx
    have hr0_wf := hadtEnv_wf.1 r0 (mem_of_mem_zipIdx hmem_zip)
    refine resolvedTyWf_with_meta hr0_wf rfl rfl ?_
    cases hda_get : entry.typeArgDynAssocs[idx]? with
    | none => simp [List.getD_eq_getElem?_getD, hda_get]; trivial
    | some da =>
      simp only [List.getD_eq_getElem?_getD, hda_get, Option.getD_some]
      exact hdaWf da (List.mem_of_getElem? hda_get)
  have entryEnv_wf : MonoEnvWf T prog
      { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } :=
    ⟨hrTys'_wf, htrWf, fun _ h0 => by cases h0⟩
  subst hspec_eq
  obtain ⟨uFields, chunks, size, align, hinv⟩ := AdtHasRepr.inv_union hrepr
  dsimp only at hinv
  obtain ⟨hc, hns, rCT, rCTr, h1, h2, h3, h4, h5, h6, h7, h8, h9, hcongr⟩ :=
    adt_inv_caller_conn hNonLegacy hget hadt hmem hdeclId hcompat htMap hcMap htrMap
  exact ⟨rTys', mConsts, entry.resolvedTraitArgs, rFields, uFields, chunks, size, align,
    entryEnv_wf, hmap, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2, hc, hns, rCT, rCTr, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun hrc fid r₁ r₂ hfid => hcongr hrc fid r₁ r₂ (by rw [hkind]; exact hfid)⟩

/-- Enum resolution & representation inversion bridge (for non-`Box`, non-legacy oracle entries).
    Combines `resolvePoly?_adt_oracle_repr`, `buildEntryEnv?_of_matchesKeyDestructCompat`, and
    `AdtHasRepr.inv_enum` under `adtEnv := { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }`,
    and ties `adtEnv` back to the caller's resolved `(tArgs, cArgs, trArgs)` under `env`. -/
theorem resolvePoly?_enum_inv {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hNonLegacy : OracleDeclExactNonLegacy T prog bundle declId)
    (hres : resolvePoly? T bundle env id false (fuel + 1) = .ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (rVariants : List (Int × List ResolvedTy))
      (vmap : SpecMap Int Variant) (discTy : IntType) (disc : Discriminator)
      (size : Size) (align : Align),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      MonoEnvWf T prog adtEnv ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (resolvePoly? T bundle.withFreshClosures adtEnv)
        pure (disc, rFs)) = .ok rVariants ∧
      r.ty = .Enum vmap discTy disc size align ∧
      r.ty.Wf T prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.layout = .Sized size align ∧
      r.pointee.checkWf T prog = .ok () ∧
      vmap.entries.length = rVariants.length ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          vHead.«end» = size ∧ vHead.align = align ∧
          vSized.length = rFs.length ∧
          (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
          (∀ off fty fsz fal, (off, fty) ∈ vSized →
            fty.layout? T = some (.Sized fsz fal) →
            fal ≤ align ∧ fal.bytes ∣ off.bytes)) ∧
      r.pointee.inhabited = rVariants.any (fun (_, fs) => fs.all (·.pointee.inhabited)) ∧
      r.pointee.freeze = rVariants.all (fun (_, fs) => fs.all (·.pointee.freeze)) ∧
      (∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
        normalizeCells cells = normalizeCells (expectedEnumCells vmap disc rVariants size)) ∧
      (adt.isPhantomPinned = true → r.pointee.unpin = false) ∧
      cArgs.mapM (fun c => resolveConstInt? T bundle env c fuel) = .ok mConsts ∧
      (∀ x ∈ rTys, x.isCycleStub = false) ∧
      ∃ (rCallerTys : List ResolvedTy) (rCallerTraits : List ResolvedTraitRef),
        tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
          resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel
            (bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        rTys.map (·.nicheTree) = rCallerTys.map (·.nicheTree) ∧
        trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        ((∀ rc ∈ rCallerTys, rc.isCycleStub = false) →
          ∀ vn vd fs fid r₁ r₂, (vn, vd, fs) ∈ variants → fid ∈ fs →
            resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
            resolvePoly? T bundle { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
            r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := by
    intro inner h; rw [hkind] at h; cases h
  obtain ⟨rTys, mConsts, rTraits, entry, spec, hadtEnv_wf, _, hmem, hcompat,
    hpo, _, hpiEq, _, hspec, hrepr, htMap, hcMap, htrMap⟩ :=
    resolvePoly?_adt_oracle_repr hOracle hBundle henv hget hadt hnotAlias hres
  have hdeclId : entry.declId = declId := entry_declId_of_matchesKeyDestructCompat hcompat
  have hadtEntry : findAdt? bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rVars, hbuild, hmap, hspec_eq⟩ :=
    buildEntrySpec?_enum_eq hadtEntry hnotBox hpo hkind hpiEq
      (r0 := { ty := r.ty, pointee := r.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) hspec
  obtain ⟨_, hEntries⟩ := hNonLegacy adt hadt
  obtain ⟨hptsLen, hpoLen, _, htrNL, htrWf, hdaWf, _⟩ := hEntries entry hmem hdeclId
  have henvEq := buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv
  let rTys' := (rTys.zipIdx).map (fun (r, idx) =>
    { r with isCycleStub := false, poTree := .plain, dynAssocs := entry.typeArgDynAssocs.getD idx [],
             dynAssocDestructs := [],
             dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
             dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
             nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
             rawUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.fst,
             rawUnsafeUnpin? := (entry.typeArgRawMarkers.getD idx none).map Prod.snd })
  have hrTys'_wf : ∀ x ∈ rTys', ResolvedTyWf T prog x := by
    intro x hx
    obtain ⟨⟨r0, idx⟩, hmem_zip, rfl⟩ := List.mem_map.mp hx
    have hr0_wf := hadtEnv_wf.1 r0 (mem_of_mem_zipIdx hmem_zip)
    refine resolvedTyWf_with_meta hr0_wf rfl rfl ?_
    cases hda_get : entry.typeArgDynAssocs[idx]? with
    | none => simp [List.getD_eq_getElem?_getD, hda_get]; trivial
    | some da =>
      simp only [List.getD_eq_getElem?_getD, hda_get, Option.getD_some]
      exact hdaWf da (List.mem_of_getElem? hda_get)
  have entryEnv_wf : MonoEnvWf T prog
      { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } :=
    ⟨hrTys'_wf, htrWf, fun _ h0 => by cases h0⟩
  subst hspec_eq
  obtain ⟨vmap, discTy, disc, size, align, hinv⟩ := AdtHasRepr.inv_enum hrepr
  dsimp only at hinv
  obtain ⟨hc, hns, rCT, rCTr, h1, h2, h3, h4, h5, h6, h7, h8, h9, hcongr⟩ :=
    adt_inv_caller_conn hNonLegacy hget hadt hmem hdeclId hcompat htMap hcMap htrMap
  exact ⟨rTys', mConsts, entry.resolvedTraitArgs, rVars, vmap, discTy, disc, size, align,
    entryEnv_wf, hmap, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2, hc, hns, rCT, rCTr, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun hrc vn vd fs fid r₁ r₂ hv hfid => hcongr hrc fid r₁ r₂ (by rw [hkind]; exact ⟨vn, vd, fs, hv, hfid⟩)⟩

end AdtInversionBridge

section ArrayNonVacuityTest

private def testArrayBundle : PolyBundle := {
  crateName := "test_array_non_vacuity"
  targetTriple := "x86_64-unknown-linux-gnu"
  targetPtrBytes := 8
  polyTypes := #[
    .Int { signed := .Unsigned, size := Size.fromBytesConst 1 },
    .TypeVar 0 0,
    .Array 0 (.Var 0 0),
    .Array 1 (.Int 2 (IntType.usizeTy X86_64))
  ]
  monoTypes := #[]
  traitRefs := #[]
  oracle := { entries := [] }
  adts := #[]
  traits := #[]
  traitImpls := #[]
  globals := #[]
  functions := #[]
  startFn := none
}

/-- Non-vacuity witness for review P1 #1: a bundle containing polymorphic `[u8; N]` and `[T; 2]`
    satisfies `BundlePolyTysWf` without any unguarded array-size axiom. -/
private theorem testArrayBundle_wf (prog : Program) :
    BundlePolyTysWf X86_64 prog testArrayBundle where
  target_wf := rfl
  int_wf := by
    intro it hmem
    simp [testArrayBundle] at hmem
    subst hmem
    rfl
  dyn_trait_wf := by
    intro tid assocs isFreeze isUnpin _ hmem
    simp [testArrayBundle] at hmem
  vtable_ptr_wf := by
    intro tid hmem
    simp [testArrayBundle] at hmem
  adt_vtable_wf := by
    intro adt tid hmem
    simp [testArrayBundle] at hmem
  pattern_wf := by
    intro base pat hmem
    simp [testArrayBundle] at hmem

private theorem testArrayBundle_oracleValid (prog : Program) :
    OracleValid X86_64 prog testArrayBundle :=
  ⟨List.Pairwise.nil, fun _ h => by cases h⟩

private def arrTestU8Ty : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }

private def arrTestU8Resolved : ResolvedTy :=
  { ty := .Int arrTestU8Ty,
    pointee := { layout := .Sized (Size.fromBytesConst 1) Align.ONE,
                 inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true },
    nominalKey := .int arrTestU8Ty }

private theorem testArrayBundle_resolve_u8_wf (prog : Program) :
    resolvePoly? X86_64 testArrayBundle { tyArgs := [], constArgs := [], traitArgs := [] } 0 false 4 =
      .ok arrTestU8Resolved ∧
    ResolvedTyWf X86_64 prog arrTestU8Resolved := by
  have hres :
      resolvePoly? X86_64 testArrayBundle { tyArgs := [], constArgs := [], traitArgs := [] } 0 false 4 =
        .ok arrTestU8Resolved := rfl
  have henv : MonoEnvWf X86_64 prog { tyArgs := [], constArgs := [], traitArgs := [] } :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  exact ⟨hres, resolvePoly?_wf (testArrayBundle_oracleValid prog) (testArrayBundle_wf prog) henv hres⟩

/-- End-to-end `resolvePoly?_wf` instantiation witness for `[u8; 4]` (poly type id `2` with
    `constArgs := [4]`), exercising dynamic `Target.validSize` + `arrayUnsafeCells_checkCells`. -/
private theorem testArrayBundle_resolve_u8_array4_wf (prog : Program) :
    ∃ r : ResolvedTy,
      resolvePoly? X86_64 testArrayBundle { tyArgs := [], constArgs := [4], traitArgs := [] } 2 false 4 = .ok r ∧
      r.ty = .Array (.Int arrTestU8Ty) 4 ∧
      ResolvedTyWf X86_64 prog r := by
  have hres :
      resolvePoly? X86_64 testArrayBundle { tyArgs := [], constArgs := [4], traitArgs := [] } 2 false 4 =
        .ok { ty := .Array (.Int arrTestU8Ty) 4,
              pointee := { layout := .Sized (Size.fromBytesConst 4) Align.ONE,
                           inhabited := true,
                           unsafe_cells := .Sized (arrayUnsafeCells (Size.fromBytesConst 1) (Int.toNat 4) []),
                           freeze := true, unpin := true },
              nicheTree := ReprCNicheTree.mkArray .none,
              poTree := PointeeOnlyTree.mkArray .plain,
              nominalKey := .array (.int arrTestU8Ty) 4 } := by
    unfold resolvePoly?
    dsimp only
    rw [show getPolyTy? testArrayBundle 2 = .ok (.Array 0 (.Var 0 0)) from rfl]
    dsimp only [bind, Except.bind]
    rw [show resolveConstInt? X86_64 testArrayBundle { tyArgs := [], constArgs := [4], traitArgs := [] } (.Var 0 0) 3 = .ok 4 from rfl]
    dsimp only
    simp only [show ¬((4 : Int) < 0) from by decide,
      show ((4 : Int) == 0) = false from by decide,
      show ((4 : Int) != 0) = true from by decide, Bool.or_false]
    rw [show resolvePoly? X86_64 testArrayBundle { tyArgs := [], constArgs := [4], traitArgs := [] } 0 false 3 = .ok arrTestU8Resolved from rfl]
    dsimp only [arrTestU8Resolved, arrTestU8Ty]
    have hlay : Ty.layout? X86_64 ((Ty.Int { signed := .Unsigned, size := Size.fromBytesConst 1 }).Array 4) =
        some (.Sized (Size.fromBytesConst 4) Align.ONE) := rfl
    rw [hlay]
    dsimp only
    have hvs : Target.validSize X86_64 (Size.fromBytesConst 4) = true := by decide
    simp only [hvs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have henv : MonoEnvWf X86_64 prog { tyArgs := [], constArgs := [4], traitArgs := [] } :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  exact ⟨_, hres, rfl, resolvePoly?_wf (testArrayBundle_oracleValid prog) (testArrayBundle_wf prog) henv hres⟩

/-- End-to-end `resolvePoly?_wf` instantiation witness for `[T; 2]` (poly type id `3` with
    `tyArgs := [arrTestU8Resolved]`). -/
private theorem testArrayBundle_resolve_t_array2_wf (prog : Program) :
    ∃ r : ResolvedTy,
      resolvePoly? X86_64 testArrayBundle { tyArgs := [arrTestU8Resolved], constArgs := [], traitArgs := [] } 3 false 4 = .ok r ∧
      r.ty = .Array (.Int arrTestU8Ty) 2 ∧
      ResolvedTyWf X86_64 prog r := by
  have hu8 := (testArrayBundle_resolve_u8_wf prog).2
  have henv : MonoEnvWf X86_64 prog { tyArgs := [arrTestU8Resolved], constArgs := [], traitArgs := [] } :=
    ⟨(fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hu8),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hres :
      resolvePoly? X86_64 testArrayBundle { tyArgs := [arrTestU8Resolved], constArgs := [], traitArgs := [] } 3 false 4 =
        .ok { ty := .Array (.Int arrTestU8Ty) 2,
              pointee := { layout := .Sized (Size.fromBytesConst 2) Align.ONE,
                           inhabited := true,
                           unsafe_cells := .Sized (arrayUnsafeCells (Size.fromBytesConst 1) (Int.toNat 2) []),
                           freeze := true, unpin := true },
              nicheTree := ReprCNicheTree.mkArray .none,
              poTree := PointeeOnlyTree.mkArray .plain,
              nominalKey := .array (.int arrTestU8Ty) 2 } := by
    unfold resolvePoly?
    dsimp only
    rw [show getPolyTy? testArrayBundle 3 = .ok (.Array 1 (.Int 2 (IntType.usizeTy X86_64))) from rfl]
    dsimp only [bind, Except.bind]
    rw [show resolveConstInt? X86_64 testArrayBundle { tyArgs := [arrTestU8Resolved], constArgs := [], traitArgs := [] } (.Int 2 (IntType.usizeTy X86_64)) 3 = .ok 2 from rfl]
    dsimp only
    simp only [show ¬((2 : Int) < 0) from by decide,
      show ((2 : Int) == 0) = false from by decide,
      show ((2 : Int) != 0) = true from by decide, Bool.or_false]
    rw [show resolvePoly? X86_64 testArrayBundle { tyArgs := [arrTestU8Resolved], constArgs := [], traitArgs := [] } 1 false 3 = .ok arrTestU8Resolved from rfl]
    dsimp only [arrTestU8Resolved, arrTestU8Ty]
    have hlay : Ty.layout? X86_64 ((Ty.Int { signed := .Unsigned, size := Size.fromBytesConst 1 }).Array 2) =
        some (.Sized (Size.fromBytesConst 2) Align.ONE) := rfl
    rw [hlay]
    dsimp only
    have hvs : Target.validSize X86_64 (Size.fromBytesConst 2) = true := by decide
    simp only [hvs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  exact ⟨_, hres, rfl, resolvePoly?_wf (testArrayBundle_oracleValid prog) (testArrayBundle_wf prog) henv hres⟩

end ArrayNonVacuityTest

end LLBC.Poly
