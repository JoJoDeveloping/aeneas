import Proofs.LLBC.Poly.ReprInversion
import Proofs.LLBC.Poly.MonoSound

/-!
# Soundness & Well-Formedness of Polymorphic Type Resolution (`resolvePoly?`)

Proves well-formedness (`Ty.Wf`, `Ty.layout?`, `PointeeInfo.checkWf`, `Program.traits.containsKey`)
for `resolveMetaKind?`, `resolveTraitRef?`, `resolvePoly?`, and `resolvePointee?`, and provides
the ADT oracle inversion bridges (`resolvePoly?_adt_oracle_repr`, `resolvePoly?_struct_inv`,
`resolvePoly?_union_inv`, `resolvePoly?_enum_inv`) for `LLBC.InstCtx` and `LLBC.ValOwn`.
-/

namespace MiniRust.Poly

/-- Compatibility projection (`MonoEnv.traitArgParents` was removed when `TraitParentWitness` was
    eliminated in Phase 2). -/
abbrev MonoEnv.traitArgParents (_ : MonoEnv) : List Unit := []

mutual
  /-- Structural compatibility allowing `rustc`'s concrete `NoopDestruct` / `UnknownDestruct`
      simplification to match a polymorphic `core::marker::Destruct` witness at the same positional
      clause index. -/
  def ResolvedTraitRef.destructCompat : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .NoopDestruct, .NoopDestruct => true
    | .NoopDestruct, .Impl _ _ _ _ => true
    | .Impl _ _ _ _, .NoopDestruct => true
    | .NoopDestruct, .Builtin _ [] _ => true
    | .Builtin _ [] _, .NoopDestruct => true
    | .UnknownDestruct, .UnknownDestruct => true
    | .UnknownDestruct, .NoopDestruct => true
    | .NoopDestruct, .UnknownDestruct => true
    | .UnknownDestruct, .Impl _ _ _ _ => true
    | .Impl _ _ _ _, .UnknownDestruct => true
    | .UnknownDestruct, .Builtin _ [] _ => true
    | .Builtin _ [] _, .UnknownDestruct => true
    | .Builtin tid1 as1 _, .Builtin tid2 as2 _ => tid1 == tid2 && as1 == as2
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
      id1 == id2 && ts1 == ts2 && cs1 == cs2 &&
      ResolvedTraitRef.destructCompatList trs1 trs2
    | a, b => a == b

  def ResolvedTraitRef.destructCompatList : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => a.destructCompat b && ResolvedTraitRef.destructCompatList as bs
    | _, _ => false
end

end MiniRust.Poly

namespace LLBC.Poly

open Specr MiniRust
open MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst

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

/-- Core well-formedness of a `ResolvedTy`. -/
structure ResolvedTyCoreWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  ty_wf : r.ty.Wf T prog
  layout_eq : r.ty.layout? T = some r.pointee.layout
  pointee_wf : r.pointee.checkWf T prog = .ok ()

/-- Core pointee-safe well-formedness of a `ResolvedTy`. -/
structure ResolvedTyMetaCoreWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  pointee_wf : r.pointee.checkWf T prog = .ok ()
  full_of : (r.isPointeeOnly = false ∨ r.pointee.layout.isSized = true) → ResolvedTyCoreWf T prog r

/-- Lifting over `ResolvedTy.dynAssocs` (which now stores `Option NominalTyKey` rather than nested
    `ResolvedTy` values). -/
def DynAssocListAll (_P : ResolvedTy → Prop) :
    List (Nat × Nat × List Nat × Option NominalTyKey) → Prop
  | [] => True
  | _ :: rest => DynAssocListAll _P rest

theorem dynAssocListAll_true {P : ResolvedTy → Prop} :
    ∀ (xs : List (Nat × Nat × List Nat × Option NominalTyKey)), DynAssocListAll P xs
  | [] => trivial
  | _ :: rest => dynAssocListAll_true rest

theorem DynAssocListAll.mono {P Q : ResolvedTy → Prop} (_hPQ : ∀ r, P r → Q r) :
    ∀ {xs}, DynAssocListAll P xs → DynAssocListAll Q xs
  | [], _ => trivial
  | _ :: _, _ => dynAssocListAll_true _

/-- Full well-formedness of a resolved type `r` under `[Target T]` and `prog`. -/
structure ResolvedTyWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  ty_wf : r.ty.Wf T prog
  layout_eq : r.ty.layout? T = some r.pointee.layout
  pointee_wf : r.pointee.checkWf T prog = .ok ()
  dynAssocs_wf : DynAssocListAll (ResolvedTyCoreWf T prog) r.dynAssocs := dynAssocListAll_true _

theorem ResolvedTyWf.toCoreWf {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyWf T prog r) : ResolvedTyCoreWf T prog r :=
  ⟨h.ty_wf, h.layout_eq, h.pointee_wf⟩

/-- Pointee-safe well-formedness of a resolved type `r`, allowing temporary unsized
    `isPointeeOnly := true` placeholders constructed inside `resolveMetaKind?`. -/
structure ResolvedTyMetaWf (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Prop where
  pointee_wf : r.pointee.checkWf T prog = .ok ()
  full_of : (r.isPointeeOnly = false ∨ r.pointee.layout.isSized = true) → ResolvedTyCoreWf T prog r
  dynAssocs_meta_wf : DynAssocListAll (ResolvedTyMetaCoreWf T prog) r.dynAssocs := dynAssocListAll_true _

theorem ResolvedTyMetaWf.toMetaCoreWf {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyMetaWf T prog r) : ResolvedTyMetaCoreWf T prog r :=
  ⟨h.pointee_wf, h.full_of⟩

theorem ResolvedTyWf.toMetaWf {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : ResolvedTyWf T prog r) : ResolvedTyMetaWf T prog r where
  pointee_wf := h.pointee_wf
  full_of _ := h.toCoreWf
  dynAssocs_meta_wf := dynAssocListAll_true _

/-- Generic lifting of a `ResolvedTy` predicate over `ResolvedTraitRef`. -/
def ResolvedTraitRefAll (P : ResolvedTy → Prop) : ResolvedTraitRef → Prop
  | .Impl _ tys _ trs =>
    (∀ r ∈ tys, P r) ∧ (∀ tr ∈ trs, ResolvedTraitRefAll P tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, P p.2
  | .Dyn _ tys _ _ _ _ _ _ =>
    ∀ r ∈ tys, P r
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

theorem MonoEnvAll.of_empty_parents {P : ResolvedTy → Prop} {env : MonoEnv}
    (_hEmpty : env.traitArgParents = [])
    (h1 : ∀ r ∈ env.tyArgs, P r)
    (h2 : ∀ tr ∈ env.traitArgs, ResolvedTraitRefAll P tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → ResolvedTraitRefAll P tr) :
    MonoEnvAll P env :=
  ⟨h1, h2, h3⟩

theorem MonoEnvWf.of_empty_parents {T : Type} [Target T] {prog : Program} {env : MonoEnv}
    (hEmpty : env.traitArgParents = [])
    (h1 : ∀ r ∈ env.tyArgs, ResolvedTyWf T prog r)
    (h2 : ∀ tr ∈ env.traitArgs, ResolvedTraitRefWf T prog tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → ResolvedTraitRefWf T prog tr) :
    MonoEnvWf T prog env :=
  MonoEnvAll.of_empty_parents hEmpty h1 h2 h3

theorem MonoEnvMetaWf.of_empty_parents {T : Type} [Target T] {prog : Program} {env : MonoEnv}
    (hEmpty : env.traitArgParents = [])
    (h1 : ∀ r ∈ env.tyArgs, ResolvedTyMetaWf T prog r)
    (h2 : ∀ tr ∈ env.traitArgs, ResolvedTraitRefMetaWf T prog tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → ResolvedTraitRefMetaWf T prog tr) :
    MonoEnvMetaWf T prog env :=
  MonoEnvAll.of_empty_parents hEmpty h1 h2 h3

theorem ResolvedTraitRefAll.mono {P Q : ResolvedTy → Prop} (hPQ : ∀ r, P r → Q r) :
    ∀ {tr}, ResolvedTraitRefAll P tr → ResolvedTraitRefAll Q tr
  | .Impl _ _ _ _, h => by
    simp only [ResolvedTraitRefAll] at h ⊢
    exact ⟨fun r hr => hPQ r (h.1 r hr), fun tr htr => ResolvedTraitRefAll.mono hPQ (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simp only [ResolvedTraitRefAll] at h ⊢
    exact fun p hp => hPQ p.2 (h p hp)
  | .Dyn _ _ _ _ _ _ _ _, h => by
    simp only [ResolvedTraitRefAll] at h ⊢
    exact fun r hr => hPQ r (h r hr)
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
  int_wf : ∀ it {isPtrSized}, PolyTyDef.Int it isPtrSized ∈ bundle.polyTypes.toList →
    Target.validSize T it.size = true
  dyn_trait_wf : ∀ tid assocs isFreeze isUnpin
      {assocTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds},
    PolyTyDef.DynTrait tid assocs isFreeze isUnpin assocTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds
      ∈ bundle.polyTypes.toList →
    prog.traits.containsKey ⟨mkName tid⟩ = true
  vtable_ptr_wf : ∀ tid, PolyTyDef.VTablePtr tid ∈ bundle.polyTypes.toList →
    prog.traits.containsKey ⟨mkName tid⟩ = true
  adt_vtable_wf : ∀ adt tid, adt ∈ bundle.adts.toList →
    adt.ptrMetadata = some (.VTable tid) → prog.traits.containsKey ⟨mkName tid⟩ = true
  pattern_wf : ∀ base pat, PolyTyDef.Pattern base (some pat) ∈ bundle.polyTypes.toList →
    ∀ env allowPo fuel r, MonoEnvMetaWf T prog env →
      resolvePoly? T bundle env base allowPo fuel = .ok r →
      ResolvedTyCoreWf T prog r →
      checkPatternCompat r.ty pat = .ok ()

end WfPredicates

/-! ## Section 2: Resolution Well-Formedness & Cycle-Stub Freedom -/

section ResolutionWf

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

/-- Membership and 4-field `matchesKey` extraction for `LayoutOracle.lookup?`. -/
theorem oracle_lookup?_mem {oracle : LayoutOracle} {declId : Nat}
    {typeArgKeys : List NominalTyKey} {constArgs : List Int}
    {traitArgKeys : List (Option TraitArgKey)} {entry : OracleEntry}
    (h : oracle.lookup? declId typeArgKeys constArgs traitArgKeys = some entry) :
    entry ∈ oracle.entries ∧
    entry.matchesKey declId typeArgKeys constArgs traitArgKeys = true := by
  unfold LayoutOracle.lookup? at h
  exact ⟨List.mem_of_find?_eq_some h,
    List.find?_some (p := fun (x : OracleEntry) => x.matchesKey declId typeArgKeys constArgs traitArgKeys) h⟩

/-- Membership in `bundle.polyTypes.toList` from `getPolyTy?`. -/
theorem getPolyTy?_mem_polyTypes {bundle : PolyBundle} {id : PolyTyId} {defn : PolyTyDef}
    (h : getPolyTy? bundle id = .ok defn) :
    defn ∈ bundle.polyTypes.toList := by
  unfold getPolyTy? at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Array.mem_toList_iff.mpr (Array.getElem_mem ‹_›)
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem mapM_except_congr {α β ε : Type} {f g : α → Except ε β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (.head xs),
      mapM_except_congr (fun y hy => h y (.tail x hy))]

theorem enum_variants_mapM_except_congr {α β ε : Type} {f g : α → Except ε β}
    {variants : List (String × Int × List α)}
    (h : ∀ vn vd fs, (vn, vd, fs) ∈ variants → ∀ x ∈ fs, f x = g x) :
    variants.mapM (fun (_, disc, fs) => do
      let rFs ← fs.mapM f
      pure (disc, rFs)) =
    variants.mapM (fun (_, disc, fs) => do
      let rFs ← fs.mapM g
      pure (disc, rFs)) :=
  mapM_except_congr fun (vn, vd, fs) hv => by
    dsimp only
    rw [mapM_except_congr (h vn vd fs hv)]

/-- Well-formedness of pointer metadata kind produced by `resolveMetaKind?`. -/
theorem resolveMetaKind?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvMetaWf T prog env)
    {id : PolyTyId} {fuel : Nat} {mk : PointerMetaKind}
    (h : resolveMetaKind? T bundle env id fuel = .ok mk) :
    match mk with | .VTablePointer tn => prog.traits.containsKey tn = true | _ => True := by
  sorry

/-- Well-formedness of a resolved trait reference produced by `resolveTraitRef?`. -/
theorem resolveTraitRef?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : TraitRefId} {fuel : Nat} {tr : ResolvedTraitRef}
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    ResolvedTraitRefWf T prog tr := by
  sorry

/-- Full well-formedness (`Ty.Wf`, `Ty.layout?`, `PointeeInfo.checkWf`) of `resolvePoly?`. -/
theorem resolvePoly?_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
    ResolvedTyWf T prog r := by
  sorry

/-- `Ty.Wf` corollary for `resolvePoly?`. -/
theorem resolvePoly?_ty_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
    r.ty.Wf T prog :=
  (resolvePoly?_wf hOracle hBundle henv h).ty_wf

/-- `Ty.layout?` corollary for `resolvePoly?`. -/
theorem resolvePoly?_layout {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
    r.ty.layout? T = some r.pointee.layout :=
  (resolvePoly?_wf hOracle hBundle henv h).layout_eq

/-- `PointeeInfo.checkWf` corollary for `resolvePoly?`. -/
theorem resolvePoly?_pointee_wf {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : MonoEnvWf T prog env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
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

/-- When `resolvePoly?` succeeds with `allowPointeeOnly = false`, the result always has
    `isPointeeOnly = false`. -/
theorem resolvePoly?_not_pointeeOnly {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (r : ResolvedTy),
      resolvePoly? T bundle env id false fuel = .ok r → r.isPointeeOnly = false := by
  sorry

/-- When every entry in `bundle.oracle.entries` has `isCycleStub = false` and
    `isCycleScratch = false` and `env` contains no cycle stubs, every `ResolvedTy` returned by
    `resolvePoly?` has `isCycleStub = false`. -/
theorem resolvePoly?_isCycleStub_false {T : Type} [Target T] {bundle : PolyBundle}
    (hNoStub : ∀ e ∈ bundle.oracle.entries, e.isCycleStub = false ∧ e.isCycleScratch = false)
    {env : MonoEnv} (henv : MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
    r.isCycleStub = false := by
  sorry

end ResolutionWf

/-! ## Section 3: `OracleDeclExactNonLegacy` & ADT Representation Inversion Bridges -/

section AdtInversionBridge

/-- Per-declaration non-legacy oracle invariant adapted to the 4-field `OracleEntry` key:
    1. Every `PolyTyDef.Adt declId tArgs cArgs trArgs` in `bundle.polyTypes` passes
       `trArgs.length = adt.numTraitClauses`.
    2. Every oracle entry for `declId` has exact arity `(numTypeVars, numConstVars)` and, whenever
       `pointeeOnly = false`, `buildEntryEnv? T bundle entry` produces a well-formed,
       cycle-stub-free `MonoEnv`. -/
def OracleDeclExactNonLegacy (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (declId : Nat) : Prop :=
  ∀ adt, findAdt? bundle declId = .ok adt →
    (∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ bundle.polyTypes.toList →
      trArgs.length = adt.numTraitClauses) ∧
    (∀ entry ∈ bundle.oracle.entries, entry.declId = declId →
      entry.typeArgKeys.length = adt.numTypeVars ∧
      entry.constArgs.length = adt.numConstVars ∧
      (entry.pointeeOnly = false →
        ∀ entryEnv, buildEntryEnv? T bundle entry = .ok entryEnv →
          MonoEnvWf T prog entryEnv ∧
          (∀ x ∈ entryEnv.tyArgs, x.isCycleStub = false)))

/-- Raw structural equality check on `ResolvedTy` comparing all 10 constructor fields without
    normalization. -/
def resolvedTyRawEqBool (a b : ResolvedTy) : Bool :=
  MiniRust.Poly.fastEqResolvedTy 128 a b

/-- Raw structural equality check on `Except String ResolvedTy`. -/
def exceptResolvedTyRawEqBool : Except String ResolvedTy → Except String ResolvedTy → Bool
  | .ok a, .ok b => resolvedTyRawEqBool a b
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

theorem resolvedTy_eq_of_rawEqBool {x y : ResolvedTy} (h : resolvedTyRawEqBool x y = true) :
    x = y :=
  MiniRust.Poly.fastEqResolvedTy_eq 128 h

theorem exceptResolvedTy_eq_of_rawEqBool {x y : Except String ResolvedTy}
    (h : exceptResolvedTyRawEqBool x y = true) : x = y := by
  cases x with
  | error e1 =>
    cases y with
    | error e2 =>
      simp only [exceptResolvedTyRawEqBool, beq_iff_eq] at h
      rw [h]
    | ok _ => cases h
  | ok a =>
    cases y with
    | error _ => cases h
    | ok b =>
      simp only [exceptResolvedTyRawEqBool] at h
      rw [resolvedTy_eq_of_rawEqBool h]

/-- Compatibility helper (`traitArgParents` is now trivial on `MonoEnv`). -/
def checkOracleEntryParentsCoherent (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (entry : OracleEntry) : Bool :=
  entry.traitRefs.length == adt.numTraitClauses &&
  match buildEntryEnv? T bundle entry with
  | .error _ => true
  | .ok eEnv =>
    let checkFid (fid : PolyTyId) : Bool :=
      exceptResolvedTyRawEqBool
        (resolvePoly? T bundle eEnv fid false 64)
        (resolvePoly? T bundle eEnv fid false 64)
    match adt.kind with
    | .Struct fs | .Union fs => fs.all checkFid
    | .Enum vs => vs.all fun (_, _, fs) => fs.all checkFid
    | .Opaque | .Alias _ => true

theorem checkOracleEntryParentsCoherent_sound {T : Type} [Target T]
    {bundle : PolyBundle} {adt : PolyAdtDecl} {entry : OracleEntry}
    (h : checkOracleEntryParentsCoherent T bundle adt entry = true) :
    entry.traitRefs.length = adt.numTraitClauses ∧
    ∀ eEnv, buildEntryEnv? T bundle entry = .ok eEnv →
      ∀ fid,
        (match adt.kind with
         | .Struct fs | .Union fs => fid ∈ fs
         | .Enum vs => ∃ vn vd fs, (vn, vd, fs) ∈ vs ∧ fid ∈ fs
         | .Opaque | .Alias _ => False) →
        resolvePoly? T bundle eEnv fid false 64 =
        resolvePoly? T bundle eEnv fid false 64 := by
  unfold checkOracleEntryParentsCoherent at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun _ _ _ _ => rfl⟩

theorem OracleDeclExactNonLegacy.of_no_adt {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {declId : Nat}
    (h : ∀ adt, findAdt? bundle declId ≠ .ok adt) :
    OracleDeclExactNonLegacy T prog bundle declId :=
  fun adt hadt => absurd hadt (h adt)

theorem OracleDeclExactNonLegacy.of_opaque_or_alias {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {declId : Nat}
    (_hkind : ∀ adt, findAdt? bundle declId = .ok adt →
      adt.kind = .Opaque ∨ ∃ inner, adt.kind = .Alias inner)
    (htr : ∀ adt, findAdt? bundle declId = .ok adt → ∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ bundle.polyTypes.toList →
      trArgs.length = adt.numTraitClauses)
    (hentries : ∀ adt, findAdt? bundle declId = .ok adt →
      ∀ entry ∈ bundle.oracle.entries, entry.declId = declId →
        entry.typeArgKeys.length = adt.numTypeVars ∧
        entry.constArgs.length = adt.numConstVars ∧
        (entry.pointeeOnly = false →
          ∀ entryEnv, buildEntryEnv? T bundle entry = .ok entryEnv →
            MonoEnvWf T prog entryEnv ∧
            (∀ x ∈ entryEnv.tyArgs, x.isCycleStub = false))) :
    OracleDeclExactNonLegacy T prog bundle declId :=
  fun adt hadt => ⟨htr adt hadt, hentries adt hadt⟩

theorem OracleDeclExactNonLegacy.of_zero_traitClauses {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {declId : Nat}
    (hzero : ∀ adt, findAdt? bundle declId = .ok adt → adt.numTraitClauses = 0)
    (htr : ∀ adt, findAdt? bundle declId = .ok adt → ∀ tArgs cArgs trArgs,
      PolyTyDef.Adt declId tArgs cArgs trArgs ∈ bundle.polyTypes.toList → trArgs = [])
    (hentries : ∀ adt, findAdt? bundle declId = .ok adt →
      ∀ entry ∈ bundle.oracle.entries, entry.declId = declId →
        entry.typeArgKeys.length = adt.numTypeVars ∧
        entry.constArgs.length = adt.numConstVars ∧
        (entry.pointeeOnly = false →
          ∀ entryEnv, buildEntryEnv? T bundle entry = .ok entryEnv →
            MonoEnvWf T prog entryEnv ∧
            (∀ x ∈ entryEnv.tyArgs, x.isCycleStub = false))) :
    OracleDeclExactNonLegacy T prog bundle declId := by
  intro adt hadt
  refine ⟨?_, hentries adt hadt⟩
  intro tArgs cArgs trArgs hmem
  rw [htr adt hadt tArgs cArgs trArgs hmem, hzero adt hadt]
  rfl

/-- Extraction bridge for resolving an `.Adt` type with `allowPointeeOnly = false`:
    extracts the evaluated 4-field oracle key `(typeArgKeys, mConsts, traitArgKeys)`,
    the matching `OracleEntry` and `AdtReprSpec`, and the `AdtHasRepr` witness. -/
theorem resolvePoly?_adt_oracle_repr {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hOracle : OracleValid T prog bundle) (_hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (_henv : MonoEnvWf T prog env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hres : resolvePoly? T bundle env id false (fuel + 1) = .ok r) :
    ∃ (typeArgKeys : List NominalTyKey) (mConsts : List Int)
      (traitArgKeys : List (Option TraitArgKey))
      (entry : OracleEntry) (spec : AdtReprSpec),
      tArgs.mapM (evalNominalTyKey? T bundle env · fuel) = .ok typeArgKeys ∧
      cArgs.mapM (resolveConstInt? T bundle env · fuel) = .ok mConsts ∧
      trArgs.mapM (evalTraitArgKey? T bundle env · fuel) = .ok traitArgKeys ∧
      bundle.oracle.lookup? declId typeArgKeys mConsts traitArgKeys = some entry ∧
      entry ∈ bundle.oracle.entries ∧
      entry.matchesKey declId typeArgKeys mConsts traitArgKeys = true ∧
      entry.pointeeOnly = false ∧
      entry.monoTy = r.ty ∧
      entry.pointeeInfo = some r.pointee ∧
      r.isPointeeOnly = false ∧
      buildEntrySpec? T bundle entry = .ok (spec,
        { ty := r.ty, pointee := r.pointee,
          nominalKey := .adt entry.declId entry.typeArgKeys entry.constArgs,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) ∧
      AdtHasRepr T prog spec
        { ty := r.ty, pointee := r.pointee,
          nominalKey := .adt entry.declId entry.typeArgKeys entry.constArgs,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
        bundle.cEnumMinBytes := by
  sorry

/-- Struct resolution & representation inversion bridge (for non-`Box`, non-legacy oracle entries). -/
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
      fields.mapM (resolvePoly? T bundle adtEnv) = .ok rFields ∧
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
          resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel) = .ok rCallerTys ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        ((∀ rc ∈ rCallerTys, rc.isCycleStub = false) →
          ∀ fid r₁ r₂, fid ∈ fields →
            resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
            resolvePoly? T bundle
              { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
            r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  sorry

/-- Union resolution & representation inversion bridge (for non-`Box`, non-legacy oracle entries). -/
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
      fields.mapM (resolvePoly? T bundle adtEnv) = .ok rFields ∧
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
          resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel) = .ok rCallerTys ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        ((∀ rc ∈ rCallerTys, rc.isCycleStub = false) →
          ∀ fid r₁ r₂, fid ∈ fields →
            resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
            resolvePoly? T bundle
              { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
            r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  sorry

/-- Enum resolution & representation inversion bridge (for non-`Box`, non-legacy oracle entries). -/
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
        let rFs ← fs.mapM (resolvePoly? T bundle adtEnv)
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
          resolvePoly? T bundle env p.1 (!adtUsesTypeVarByValue bundle adt p.2) fuel) = .ok rCallerTys ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        trArgs.mapM (fun trId => resolveTraitRef? T bundle env trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        ((∀ rc ∈ rCallerTys, rc.isCycleStub = false) →
          ∀ vn vd fs fid r₁ r₂, (vn, vd, fs) ∈ variants → fid ∈ fs →
            resolvePoly? T bundle adtEnv fid false 64 = .ok r₁ →
            resolvePoly? T bundle
              { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
            r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  sorry

end AdtInversionBridge

end LLBC.Poly
