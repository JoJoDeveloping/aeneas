import Proofs.LLBC.Poly.MonoSound

/-!
# Relational Body & Wrapper Specs for Promoted and Constant-Initialized Functions (`LLBC.Poly.MonoPromotedSound`)

Provides relational body and wrapper specifications for `FunInst.promoted` in `LLBC.Poly.MonoSound`:

- `PromPolyLocalsWf`, `PromPolyLocalTreesWf`, `PromCacheKeysCoh`, `PromRawEmbedded`,
  `PromotedSubsWf`, `PromStmtListRel`, `PromBlockInst`, `PromBlocksWf`.
- `constOuterHeaderBlks`, `constInnerExtraBlks`, `StaticInitEntryWf`.
- `PromotedFunInst` (`regularPromoted`, `staticInit`, `constOrPromotedOuter`,
  `constOrPromotedInner`), `instantiatePolyFunction?_promoted_sound`, and `FunInst.asPromoted`.
-/

namespace LLBC.Poly

open MiniRust.Poly
open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Helpers -/

section SpecialHelpers

private theorem except_bind_ok {α β : Type} {e : Except String α}
    {f : α → Except String β} {b : β}
    (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_pure_ok_eq {α : Type} {a b : α}
    (h : (pure a : Except String α) = .ok b) : a = b := by
  cases h; rfl

private theorem ite_error_bind_elim {α : Type} {c1 c2 : Prop}
    {hd1 : Decidable c1} {hd2 : Decidable c2}
    {msg : String} {k : Unit → Except String α} {x : α}
    (h : @ite (Except String α) c1 hd1
      (@ite (Except String α) c2 hd2 (Except.bind (Except.error msg) k) (k ()))
      (k ()) = .ok x) :
    k () = .ok x := by
  by_cases h1 : c1
  · rw [ite_eq_left h1] at h
    by_cases h2 : c2
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h; exact h
  · rw [ite_eq_right h1] at h; exact h

private theorem specMap_get_insert_elim {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k k' : K} {v v' : V} (h : (m.insert k v).2.get k' = some v') :
    (k' = k ∧ v' = v) ∨ (k' ≠ k ∧ m.get k' = some v') := by
  by_cases hk : k' = k
  · subst hk
    rw [specMap_get_insert_self] at h
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  · rw [specMap_get_insert_ne _ (Ne.symm hk)] at h
    exact Or.inr ⟨hk, h⟩

private theorem specMap_insertOnly_nil' {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insert k v).2.entries = [(k, v)] := rfl

private theorem specMap_insertOnly_cons' {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insert k v).2.entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insert k v).2.entries := by
  unfold SpecMap.insert; dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_insert_lt_pairwise {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (htrans : ∀ a b c : K, compare a b = .lt → compare b c = .lt → compare a c = .lt)
    (m : SpecMap K V) (k : K) (v : V)
    (hsort : (m.entries.map Prod.fst).Pairwise (fun a b => compare a b = .lt)) :
    ((m.insert k v).2.entries.map Prod.fst).Pairwise (fun a b => compare a b = .lt) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    rw [specMap_insertOnly_nil']
    exact List.pairwise_singleton _ _
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [List.map_cons, List.pairwise_cons] at hsort
    rcases hsort with ⟨hek, htl⟩
    rw [specMap_insertOnly_cons']
    cases hcmp : compare k ek with
    | lt =>
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hek, htl⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcmp
      · exact htrans k ek x hcmp (hek x hx')
    | eq =>
      have heq : k = ek := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      simp only [List.map_cons, List.pairwise_cons]
      exact ⟨hek, htl⟩
    | gt =>
      have hgt : compare ek k = .lt := by
        have hsw := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at hsw
        cases h : compare ek k <;> simp_all
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih htl⟩
      rcases List.mem_map.mp hx with ⟨⟨xa, xb⟩, hmem, rfl⟩
      rcases specMap_mem_insert_entries (SpecMap.mk tl) k v xa xb hmem with ⟨rfl, _⟩ | htlMem
      · exact hgt
      · exact hek xa (List.mem_map_of_mem (f := Prod.fst) htlMem)

private theorem specMap_sorted_nodup {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V)
    (hsort : (m.entries.map Prod.fst).Pairwise (fun a b => compare a b = .lt)) :
    (m.entries.map Prod.fst).Nodup :=
  hsort.imp (fun {a _} hlt heq => by
    subst heq
    rw [Std.ReflCmp.compare_self (cmp := compare)] at hlt
    cases hlt)

private theorem bbName_compare_lt_trans (a b c : BbName)
    (hab : compare a b = .lt) (hbc : compare b c = .lt) : compare a c = .lt := by
  cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
  cases ar with | mk au => cases br with | mk bu => cases cr with | mk cu =>
  change ((compare au bu).then .eq).then .eq = .lt at hab
  change ((compare bu cu).then .eq).then .eq = .lt at hbc
  change ((compare au cu).then .eq).then .eq = .lt
  have hord : ∀ o : Ordering, o.then .eq = o := fun o => by cases o <;> rfl
  rw [hord, hord] at hab hbc
  rw [hord, hord]
  simp only [compare, compareOfLessAndEq] at hab hbc ⊢
  split at hab <;> try cases hab
  · split at hbc <;> try cases hbc
    · have hlt : au < cu := UInt32.lt_trans ‹_› ‹_›; simp [hlt]
    · split at hbc <;> cases hbc
  · split at hab <;> cases hab

private theorem specMap_get_insert_isSome_bool {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k k' : K) (v : V) (h : (m.get k').isSome = true) :
    ((m.insert k v).2.get k').isSome = true := by
  by_cases hkk' : k' = k
  · subst hkk'
    rw [specMap_get_insert_self]
    rfl
  · rw [specMap_get_insert_ne m (Ne.symm hkk') v]
    exact h

/-- Local map soundness for `pf.locals` resolved under `env`. -/
structure PromPolyLocalsWf (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (pf : PolyFunction) (lmap : SpecMap LocalName Ty) : Prop where
  dom_ok : ∀ lid pty, (lid, pty) ∈ pf.locals → ∃ ty, lmap.get ⟨mkName lid⟩ = some ty
  entry_ok : ∀ ln ty, lmap.get ln = some ty →
    ∃ lid pty rty, (lid, pty) ∈ pf.locals ∧ ln = ⟨mkName lid⟩ ∧
      resolvePoly? T bundle env pty = .ok rty ∧ rty.ty = ty

/-- `PointeeOnlyTree` metadata map soundness for `pf.locals` resolved under `env`. -/
structure PromPolyLocalTreesWf (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (pf : PolyFunction) (localTrees : List (Nat × PointeeOnlyTree)) : Prop where
  trees_complete : ∀ lid pty rty, (lid, pty) ∈ pf.locals →
    resolvePoly? T bundle env pty = .ok rty →
    rty.poTree ≠ .plain → (lid, rty.poTree) ∈ localTrees
  trees_sound : ∀ lid tree, (lid, tree) ∈ localTrees →
    ∃ pty rty, (lid, pty) ∈ pf.locals ∧ resolvePoly? T bundle env pty = .ok rty ∧
      rty.poTree = tree ∧ tree ≠ .plain

/-- Cache-key uniqueness and `assignedByFun` coherence fields of `MonoState.CachesCoherent`,
    preserved unconditionally across statement and terminator lowering. -/
structure PromCacheKeysCoh (st : MonoState) : Prop where
  assignedByFun_sub        : ∀ fid p, p ∈ st.assignedByFun.getD fid [] → p ∈ st.assigned ∧ p.1.funId = fid
  assignedByFun_compl      : ∀ p ∈ st.assigned, p ∈ st.assignedByFun.getD p.1.funId []
  assigned_beq_pw          : st.assigned.Pairwise (fun a b => (a.1 == b.1) = false)
  vtAssigned_beq_pw        : st.vtableAssigned.Pairwise (fun a b => (a.1 == b.1) = false)
  synthVt_beq_pw           : st.synthVTables.Pairwise (fun a b => (a.1 == b.1) = false)
  builtinVt_beq_pw         : st.builtinSizedVTables.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.1 == b.1.2.1 && optTrBeqExact a.1.2.2 b.1.2.2) = false)
  dropShims_beq_pw         : st.dropShims.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.1 == b.1.2.1 && a.1.2.2.beqExact b.1.2.2) = false)
  vtableMethodShims_nodup  : (st.vtableMethodShims.map Prod.fst).Nodup
  superGetters_nodup       : (st.superGetters.map Prod.fst).Nodup
  dynTramp_nodup           : (st.dynTrampolines.map Prod.fst).Nodup
  builtinCopyClones_beq_pw : st.builtinCopyClones.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.beqExact b.1.2) = false)
  staticGetters_nodup      : (st.staticGlobalGetters.map Prod.fst).Nodup
  staticInitAddrs_nodup    : (st.staticInitAddrs.map Prod.fst).Nodup
  constInitCaches_beq_pw   : st.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false)
  staticInitData_nodup     : (st.staticInitData.map Prod.fst).Nodup

private theorem PromCacheKeysCoh.of_cachesCoherent {T : Type} [Target T] {bundle : PolyBundle}
    {st : MonoState} (hc : MonoState.CachesCoherent T bundle st) : PromCacheKeysCoh st where
  assignedByFun_sub        := hc.assignedByFun_sub
  assignedByFun_compl      := hc.assignedByFun_compl
  assigned_beq_pw          := hc.assigned_beq_pw
  vtAssigned_beq_pw        := hc.vtAssigned_beq_pw
  synthVt_beq_pw           := hc.synthVt_beq_pw
  builtinVt_beq_pw         := hc.builtinVt_beq_pw
  dropShims_beq_pw         := hc.dropShims_beq_pw
  vtableMethodShims_nodup  := hc.vtableMethodShims_nodup
  superGetters_nodup       := hc.superGetters_nodup
  dynTramp_nodup           := hc.dynTramp_nodup
  builtinCopyClones_beq_pw := hc.builtinCopyClones_beq_pw
  staticGetters_nodup      := hc.staticGetters_nodup
  staticInitAddrs_nodup    := hc.staticInitAddrs_nodup
  constInitCaches_beq_pw   := hc.constInitCaches_beq_pw
  staticInitData_nodup     := hc.staticInitData_nodup

/-- List/global-level embedding of an intermediate `MonoState` into `(prog, tbl)` —
    all 16 fields of `MonoTables.Embedded` that follow unconditionally from `MonoState.RawSub`. -/
structure PromRawEmbedded (st : MonoState) (prog : Program) (tbl : MonoTables) : Prop where
  fn_sub : ∀ k nm, (st.assigned.reverse.find? (fun p => p.1 == k)).map Prod.snd = some nm →
    tbl.fnOfKey k = some nm
  vt_sub : ∀ k nm, (st.vtableAssigned.reverse.find? (fun p => p.1 == k)).map Prod.snd = some nm →
    tbl.vtOfKey k = some nm
  synth_sub : ∀ implId env nm,
    (st.synthVTables.reverse.find? (fun p => p.1 == (implId, env))).map Prod.snd = some nm →
    tbl.synthVtOf implId env = some nm
  builtin_sub : ∀ tid pi dRef? nm,
    (st.builtinSizedVTables.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == pi && optTrBeqExact p.1.2.2 dRef?)).map Prod.snd = some nm →
    tbl.builtinVtOf tid pi dRef? = some nm
  dropShim_sub : ∀ tid selfTy dRef nm,
    (st.dropShims.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == selfTy && p.1.2.2.beqExact dRef)).map Prod.snd = some nm →
    tbl.dropShim tid selfTy dRef = some nm
  vtableMethodShim_sub : ∀ tid concreteFn dynRecvTy shimAbi isByValueSelf nm,
    (st.vtableMethodShims.reverse.find?
      (fun p => p.1 == (tid, concreteFn, dynRecvTy, shimAbi, isByValueSelf))).map Prod.snd = some nm →
    tbl.vtableMethodShim tid concreteFn dynRecvTy shimAbi isByValueSelf = some nm
  dyn_sub : ∀ vtTid tid slotIdx superSlotPath argTys retTy nm,
    (st.dynTrampolines.reverse.find? (fun p => p.1 == (vtTid, tid, slotIdx, superSlotPath, argTys, retTy))).map Prod.snd = some nm →
    tbl.dynTrampoline vtTid tid slotIdx superSlotPath argTys retTy = some nm
  super_sub : ∀ vtName superTid nm,
    (st.superGetters.reverse.find? (fun p => p.1 == (vtName, superTid))).map Prod.snd = some nm →
    tbl.superGetter vtName superTid = some nm
  static_sub : ∀ gid ty nm,
    (st.staticGlobalGetters.reverse.find? (fun p => p.1 == (gid, ty))).map Prod.snd = some nm →
    tbl.staticGetter gid ty = some nm
  builtinCopyClone_sub : ∀ isCloneFrom rSelf nm,
    (st.builtinCopyClones.reverse.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf)).map Prod.snd = some nm →
    tbl.builtinCopyClone isCloneFrom rSelf = some nm
  staticInitAddr_sub : ∀ gid inStaticInit nm,
    (st.staticInitAddrs.reverse.find? (fun p => p.1 == (gid, inStaticInit))).map Prod.snd = some nm →
    tbl.staticInitAddr gid inStaticInit = some nm
  staticInitLock_sub : ∀ lockName,
    st.staticInitLockGlobal? = some lockName →
    tbl.staticInitLock = some lockName
  constInitCaches_sub : ∀ funId env pair,
    (st.constInitCaches.reverse.find? (fun p => p.1 == (funId, env))).map Prod.snd = some pair →
    tbl.constInitCache funId env = some pair
  staticInitData_sub : ∀ gid pair,
    (st.staticInitData.reverse.find? (fun p => p.1 == gid)).map Prod.snd = some pair →
    tbl.staticInitData gid = some pair
  used_globals_sub : ∀ gid, gid ∈ st.usedGlobals →
    ∃ gName, tbl.globalOfId gid = some gName ∧ gName = ⟨mkName gid⟩
  promoted_sub : ∀ gName g, (gName, g) ∈ st.promotedGlobals → prog.globals.get gName = some g

private theorem PromRawEmbedded.of_embedded {st1 st2 : MonoState} {prog : Program} {tbl : MonoTables}
    (hraw : MonoState.RawSub st1 st2) (hemb : MonoTables.Embedded st2 prog tbl) :
    PromRawEmbedded st1 prog tbl where
  fn_sub k nm h := by
    rcases hraw.assigned_ext with ⟨pref, hp⟩
    exact hemb.fn_sub k nm (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  vt_sub k nm h := by
    rcases hraw.vt_ext with ⟨pref, hp⟩
    exact hemb.vt_sub k nm (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  synth_sub implId env nm h := by
    rcases hraw.synth_ext with ⟨pref, hp⟩
    exact hemb.synth_sub implId env nm (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  builtin_sub tid pi dRef? nm h := by
    rcases hraw.builtin_ext with ⟨pref, hp⟩
    exact hemb.builtin_sub tid pi dRef? nm (by rw [hp]; exact list_find?_reverse_append_left_pred pref _ _ _ h)
  dropShim_sub tid selfTy dRef nm h := by
    rcases hraw.dropShims_ext with ⟨pref, hp⟩
    exact hemb.dropShim_sub tid selfTy dRef nm (by rw [hp]; exact list_find?_reverse_append_left_pred pref _ _ _ h)
  vtableMethodShim_sub tid concreteFn dynRecvTy shimAbi isByValueSelf nm h := by
    rcases hraw.vtableMethodShims_ext with ⟨pref, hp⟩
    exact hemb.vtableMethodShim_sub tid concreteFn dynRecvTy shimAbi isByValueSelf nm
      (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  dyn_sub vtTid tid slotIdx superSlotPath argTys retTy nm h := by
    rcases hraw.dyn_ext with ⟨pref, hp⟩
    exact hemb.dyn_sub vtTid tid slotIdx superSlotPath argTys retTy nm
      (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  super_sub vtName superTid nm h := by
    rcases hraw.super_ext with ⟨pref, hp⟩
    exact hemb.super_sub vtName superTid nm (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  static_sub gid ty nm h := by
    rcases hraw.static_ext with ⟨pref, hp⟩
    exact hemb.static_sub gid ty nm (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  builtinCopyClone_sub isCloneFrom rSelf nm h := by
    rcases hraw.builtinCopyClones_ext with ⟨pref, hp⟩
    exact hemb.builtinCopyClone_sub isCloneFrom rSelf nm
      (by rw [hp]; exact list_find?_reverse_append_left_pred pref _ _ _ h)
  staticInitAddr_sub gid inStaticInit nm h := by
    rcases hraw.staticInitAddrs_ext with ⟨pref, hp⟩
    exact hemb.staticInitAddr_sub gid inStaticInit nm
      (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  staticInitLock_sub lockName h :=
    hemb.staticInitLock_sub lockName (hraw.staticInitLock_ext lockName h)
  constInitCaches_sub funId env pair h := by
    rcases hraw.constInitCaches_ext with ⟨pref, hp⟩
    exact hemb.constInitCaches_sub funId env pair
      (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  staticInitData_sub gid pair h := by
    rcases hraw.staticInitData_ext with ⟨pref, hp⟩
    exact hemb.staticInitData_sub gid pair
      (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)
  used_globals_sub gid h := by
    rcases hraw.globals_ext with ⟨pref, hp⟩
    exact hemb.used_globals_sub gid (by rw [hp]; exact List.mem_append.mpr (Or.inr h))
  promoted_sub gName g h := by
    rcases hraw.promoted_ext with ⟨pref, hp⟩
    exact hemb.promoted_sub gName g (by rw [hp]; exact List.mem_append.mpr (Or.inr h))

private def SameNonWarn (s0 s1 : MonoState) : Prop :=
  ∃ w, s1 = { s0 with warnings := w }

private theorem SameNonWarn.refl (s : MonoState) : SameNonWarn s s := ⟨s.warnings, by cases s; rfl⟩

private theorem SameNonWarn.trans {s0 s1 s2 : MonoState}
    (h12 : SameNonWarn s0 s1) (h23 : SameNonWarn s1 s2) : SameNonWarn s0 s2 := by
  rcases h12 with ⟨w1, rfl⟩
  rcases h23 with ⟨w2, rfl⟩
  exact ⟨w2, rfl⟩

private theorem SameNonWarn.to_rawSub {s0 s1 : MonoState} (h : SameNonWarn s0 s1) :
    MonoState.RawSub s0 s1 := by
  rcases h with ⟨w, rfl⟩
  exact { MonoState.RawSub.refl s0 with }

private theorem addWarning_sameNonWarn (s : MonoState) (w : String) :
    SameNonWarn s (addWarning s w) := by
  unfold addWarning
  split
  · exact SameNonWarn.refl s
  · exact ⟨w :: s.warnings, rfl⟩

private theorem list_foldl_sameNonWarn {α : Type} (xs : List α) (f : MonoState → α → MonoState)
    (hf : ∀ s a, SameNonWarn s (f s a)) (init : MonoState) :
    SameNonWarn init (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact SameNonWarn.refl init
  | cons x xs ih => exact SameNonWarn.trans (hf init x) (ih (f init x))

private theorem instantiatePolyLocals?_step_wf
    {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv} {pf : PolyFunction} {st0 : MonoState}
    (step : Nat × PolyTyId →
      SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState →
      Except String (ForInStep (SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState)))
    (hstep : ∀ x a b, step x a = .ok b →
      ∃ r st', resolvePoly? T bundle env x.2 = .ok r ∧ SameNonWarn a.2.2 st' ∧
        b = .yield ((a.1.insert ⟨mkName x.1⟩ r.ty).2,
          (if r.poTree != PointeeOnlyTree.plain then (x.1, r.poTree) :: a.2.1 else a.2.1), st'))
    {resLocals : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState}
    (hfor : forIn pf.locals (SpecMap.empty, [], st0) step = .ok resLocals) :
    PromPolyLocalsWf T bundle env pf resLocals.1 ∧
    PromPolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
    SameNonWarn st0 resLocals.2.2 := by
  have hpres_loc : ∀ (xs : List (Nat × PolyTyId)) (a0 aF : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState)
      (ln : LocalName), (a0.1.get ln).isSome = true → forIn xs a0 step = .ok aF → (aF.1.get ln).isSome = true := by
    intro xs
    induction xs with
    | nil =>
      intro a0 aF ln h0 hy
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hy
      subst hy; exact h0
    | cons x xs ih =>
      intro a0 aF ln h0 hy
      rw [List.forIn_cons] at hy
      simp only [bind, Except.bind, pure, Except.pure] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨r, st', _, _, rfl⟩ := hstep x a0 st hst
      exact ih _ aF ln (specMap_get_insert_isSome_bool a0.1 ⟨mkName x.1⟩ ln r.ty h0) hy
  have hpres_tree : ∀ (xs : List (Nat × PolyTyId)) (a0 aF : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState)
      (e : Nat × PointeeOnlyTree), e ∈ a0.2.1 → forIn xs a0 step = .ok aF → e ∈ aF.2.1 := by
    intro xs
    induction xs with
    | nil =>
      intro a0 aF e h0 hy
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hy
      subst hy; exact h0
    | cons x xs ih =>
      intro a0 aF e h0 hy
      rw [List.forIn_cons] at hy
      simp only [bind, Except.bind, pure, Except.pure] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨r, st', _, _, rfl⟩ := hstep x a0 st hst
      apply ih _ aF e _ hy
      split
      · exact List.mem_cons_of_mem _ h0
      · exact h0
  have hdom_and_trees : ∀ (xs : List (Nat × PolyTyId))
      (a0 aF : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState),
      forIn xs a0 step = .ok aF →
      (∀ lid pty, (lid, pty) ∈ xs → ∃ ty, aF.1.get ⟨mkName lid⟩ = some ty) ∧
      (∀ lid pty rty, (lid, pty) ∈ xs → resolvePoly? T bundle env pty = .ok rty →
        rty.poTree ≠ PointeeOnlyTree.plain → (lid, rty.poTree) ∈ aF.2.1) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _
      constructor
      · intro _ _ hm; cases hm
      · intro _ _ _ hm _ _; cases hm
    | cons x xs ih =>
      intro a0 aF hy
      rw [List.forIn_cons] at hy
      simp only [bind, Except.bind, pure, Except.pure] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨r, st', hr, _, rfl⟩ := hstep x a0 st hst
      rcases ih _ aF hy with ⟨ihDom, ihTree⟩
      constructor
      · intro lid pty hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · have h0 : (((a0.1.insert ⟨mkName lid⟩ r.ty).2).get ⟨mkName lid⟩).isSome = true := by
            rw [specMap_get_insert_self]; rfl
          exact Option.isSome_iff_exists.mp (hpres_loc xs _ aF ⟨mkName lid⟩ h0 hy)
        · exact ihDom lid pty hrest
      · intro lid pty rty hm hres hne
        rcases List.mem_cons.mp hm with rfl | hrest
        · rw [hr] at hres; cases hres
          have hne' : (r.poTree != PointeeOnlyTree.plain) = true := bne_iff_ne.mpr hne
          apply hpres_tree xs _ aF (lid, r.poTree) _ hy
          rw [ite_eq_left_of_eq_true _ _ (eq_true hne')]
          exact List.mem_cons_self ..
        · exact ihTree lid pty rty hrest hres hne
  let Inv : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState → Prop := fun p =>
    (∀ ln ty, p.1.get ln = some ty →
      ∃ lid pty rty, (lid, pty) ∈ pf.locals ∧ ln = ⟨mkName lid⟩ ∧
        resolvePoly? T bundle env pty = .ok rty ∧ rty.ty = ty) ∧
    (∀ lid tree, (lid, tree) ∈ p.2.1 →
      ∃ pty rty, (lid, pty) ∈ pf.locals ∧ resolvePoly? T bundle env pty = .ok rty ∧
        rty.poTree = tree ∧ tree ≠ PointeeOnlyTree.plain) ∧
    SameNonWarn st0 p.2.2
  have hinit : Inv (SpecMap.empty, [], st0) := by
    refine ⟨?_, ?_, SameNonWarn.refl st0⟩
    · intro _ _ h; rw [specMap_get_empty] at h; cases h
    · intro _ _ h; cases h
  have hinv : Inv resLocals := by
    refine list_forIn_except_inv pf.locals _ resLocals _ Inv hinit (fun x hx p hp step' hst => ?_) hfor
    obtain ⟨r, st', hres, hsnw, rfl⟩ := hstep x p step' hst
    refine ⟨fun ln ty hget => ?_, fun lid tree hmem => ?_, SameNonWarn.trans hp.2.2 hsnw⟩
    · rcases specMap_get_insert_elim hget with ⟨hln, hty⟩ | ⟨_, hprev⟩
      · exact ⟨x.1, x.2, r, hx, hln, hres, hty.symm⟩
      · exact hp.1 ln ty hprev
    · by_cases hne : (r.poTree != PointeeOnlyTree.plain) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead
          simp only [bne_iff_ne, ne_eq] at hne
          exact ⟨x.2, r, hx, hres, rfl, hne⟩
        · exact hp.2.1 lid tree htail
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hmem
        exact hp.2.1 lid tree hmem
  rcases hdom_and_trees pf.locals (SpecMap.empty, [], st0) resLocals hfor with ⟨hdom, htrees⟩
  exact ⟨⟨hdom, hinv.1⟩, ⟨htrees, hinv.2.1⟩, hinv.2.2⟩

private theorem instantiatePolyLocals?_get_reverse_find?
    {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv} {st0 : MonoState}
    (step : Nat × PolyTyId →
      SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState →
      Except String (ForInStep (SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState)))
    (hstep : ∀ x a b, step x a = .ok b →
      ∃ r st', resolvePoly? T bundle env x.2 = .ok r ∧ SameNonWarn a.2.2 st' ∧
        b = .yield ((a.1.insert ⟨mkName x.1⟩ r.ty).2,
          (if r.poTree != PointeeOnlyTree.plain then (x.1, r.poTree) :: a.2.1 else a.2.1), st'))
    {xs : List (Nat × PolyTyId)}
    {resLocals : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState}
    (hfor : forIn xs (SpecMap.empty, [], st0) step = .ok resLocals)
    (target : Nat) (retTy : Ty)
    (hget : resLocals.1.get ⟨mkName target⟩ = some retTy) :
    ∃ id' retPoly,
      xs.reverse.find? (fun p => mkName p.1 == mkName target) = some (id', retPoly) ∧
      resolvePolyTy? T bundle env retPoly = .ok retTy := by
  have haux : ∀ (ys : List (Nat × PolyTyId))
      (a0 aF : SpecMap LocalName Ty × List (Nat × PointeeOnlyTree) × MonoState),
      forIn ys a0 step = .ok aF →
      aF.1.get ⟨mkName target⟩ = some retTy →
      (∃ id' retPoly,
        ys.reverse.find? (fun p => mkName p.1 == mkName target) = some (id', retPoly) ∧
        resolvePolyTy? T bundle env retPoly = .ok retTy) ∨
      (ys.reverse.find? (fun p => mkName p.1 == mkName target) = none ∧
        a0.1.get ⟨mkName target⟩ = some retTy) := by
    intro ys
    induction ys with
    | nil =>
      intro a0 aF hy hg
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hy
      subst hy; exact Or.inr ⟨rfl, hg⟩
    | cons x rest ih =>
      intro a0 aF hy hg
      rw [List.forIn_cons] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨r, st', hr, _, rfl⟩ := hstep x a0 st hst
      simp only [List.reverse_cons, List.find?_append]
      rcases ih _ aF hy hg with ⟨id', retPoly, hf, hres⟩ | ⟨hnone, hg1⟩
      · rw [hf]; exact Or.inl ⟨id', retPoly, rfl, hres⟩
      · rw [hnone]
        rcases specMap_get_insert_elim hg1 with ⟨hln, hty⟩ | ⟨hne, hg0⟩
        · have hnm : mkName x.1 = mkName target := (congrArg LocalName.raw hln).symm
          have hbt : (mkName x.1 == mkName target) = true := hnm ▸ beq_self_eq_true _
          exact Or.inl ⟨x.1, x.2, by simp [hbt], by unfold resolvePolyTy?; rw [hr, hty]; rfl⟩
        · have hnm : mkName x.1 ≠ mkName target := fun h => hne (congrArg LocalName.mk h.symm)
          have hbf : (mkName x.1 == mkName target) = false := beq_eq_false_iff_ne.mpr hnm
          exact Or.inr ⟨by simp [hbf], hg0⟩
  rcases haux xs (SpecMap.empty, [], st0) resLocals hfor hget with hhit | ⟨_, hnone⟩
  · exact hhit
  · rw [specMap_get_empty] at hnone; cases hnone

private theorem forIn_pure_yield {α β : Type} (xs : List α) (b0 : β) (f : α → β → β) :
    ∃ res, forIn (m := Except String) xs b0 (fun a b => Except.ok (ForInStep.yield (f a b))) = Except.ok res := by
  induction xs generalizing b0 with
  | nil => exact ⟨b0, rfl⟩
  | cons x xs ih => rw [List.forIn_cons]; exact ih (f x b0)

private theorem except_ok_tyvar00_elim {α : Type} {pt : PolyTyDef} {err : String} {e2 : Except String α} {v : α}
    (h : (if (!match (Except.ok pt : Except String PolyTyDef) with | Except.ok (.TypeVar 0 0) => true | _ => false) = true
      then Except.error err else e2) = Except.ok v) :
    e2 = Except.ok v := by
  cases pt with
  | TypeVar a b =>
    cases a with
    | zero =>
      cases b with
      | zero => simpa using h
      | succ _ => simp only [Bool.not_false, ↓reduceIte] at h; cases h
    | succ _ => simp only [Bool.not_false, ↓reduceIte] at h; cases h
  | _ => simp only [Bool.not_false, ↓reduceIte] at h; cases h

private theorem internVTable?_cases {T : Type} [Target T] {bundle : PolyBundle}
    {globalId : Nat} {vtEnv : MonoEnv} {st0 st1 : MonoState} {vtName : VTableName} {fuel' : Nat}
    (hint : internVTable? T bundle globalId vtEnv st0 (fuel' + 1) = .ok (vtName, st1)) :
    (st1 = st0 ∧ ∃ env', env' == vtEnv ∧ ({ globalId, env := env' }, vtName) ∈ st0.vtableAssigned) ∨
    ∃ (vtd : PolyVTableDecl) (rSelf : ResolvedTy) (sz : Specr.Size) (al : Specr.Align)
      (cells : Specr.SpecList (Offset × Specr.Size))
      (selfDestructRef? : Option ResolvedTraitRef)
      (res1 res2 : MonoState × SpecMap TraitMethodName FnName),
      findVTableDecl? bundle globalId = .ok vtd ∧
      resolvePoly? T bundle vtEnv vtd.selfTy true = .ok rSelf ∧
      rSelf.pointee.layout = .Sized sz al ∧
      rSelf.pointee.unsafe_cells = .Sized cells ∧
      st0.vtableAssigned.find? (fun p => p.1 == ({ globalId, env := vtEnv } : VTableMonoKey)) = none ∧
      forIn vtd.methods
        ({ st0 with
          vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) :: st0.vtableAssigned
          nextVTableId := st0.nextVTableId + 1 }, SpecMap.empty)
        (fun (item : Nat × PolyFunRef) (__s : MonoState × SpecMap TraitMethodName FnName) => do
          let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun item.2) __s.1
          pure (ForInStep.yield (nxtSt, (__s.2.insert ⟨mkName item.1⟩ fnName).2))) = .ok res1 ∧
      forIn vtd.superSlots res1 (fun (ss : PolyVTableSuperSlot) (__s : MonoState × SpecMap TraitMethodName FnName) => do
        let (superVtName, nxtSt) ← match ss.target with
          | .Global gid tArgs cArgs trArgs =>
            let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
            let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
            let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
            internVTable? T bundle gid { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents } __s.1 fuel'
          | .TraitRef trId =>
            match ← resolveTraitRef? T bundle vtEnv trId with
            | .Impl sImplId sImplTys sImplConsts sImplTrs =>
              let sTimpl ← findTraitImpl? bundle sImplId
              let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
              match sTimpl.vtableGlobalId with
              | some sVtGid => internVTable? T bundle sVtGid sEnv __s.1 fuel'
              | none => internSynthesizedVTable? T bundle sImplId sEnv __s.1 fuel'
            | .Builtin sTid _ _ =>
              internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? __s.1
            | other =>
              throw s!"supertrait slot {ss.slotIdx} of VTable `{vtd.name}` resolved to {repr other}"
        let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId nxtSt
        pure (ForInStep.yield (nxtSt2, (__s.2.insert ⟨mkName ss.slotIdx⟩ getterFn).2))) = .ok res2 ∧
      vtName = ⟨mkName st0.nextVTableId⟩ ∧
      st1 = { res2.1 with vtables := (res2.1.vtables.insert vtName
        { trait_name := ⟨mkName vtd.traitId⟩, size := sz, align := al, cells := cells, methods := res2.2 }).2 } := by
  unfold internVTable? at hint; dsimp only at hint
  split at hint
  · rename_i k _ hfind
    have hpred := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    cases hint
    cases k with | mk gid env' =>
    simp only [BEq.beq] at hpred
    rcases Bool.and_eq_true _ _ |>.mp hpred with ⟨hgid, henv⟩
    rw [beq_iff_eq] at hgid
    exact Or.inl ⟨rfl, env', henv, by rw [← hgid]; exact hmem⟩
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hint
    cases hvtd : findVTableDecl? bundle globalId with
    | error _ => rw [hvtd] at hint; cases hint
    | ok vtd =>
      rw [hvtd] at hint; dsimp only at hint
      cases hrSelf : resolvePoly? T bundle vtEnv vtd.selfTy true with
      | error _ => rw [hrSelf] at hint; cases hint
      | ok rSelf =>
        rw [hrSelf] at hint; dsimp only at hint
        cases hlay : rSelf.pointee.layout with
        | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
        | Sized sz al =>
          rw [hlay] at hint; dsimp only at hint
          cases hcells : rSelf.pointee.unsafe_cells with
          | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
          | Sized cells =>
            rw [hcells] at hint; dsimp only at hint
            obtain ⟨sd, hdo⟩ : ∃ sd : Option ResolvedTraitRef,
                (do
                  let curSt0 : MonoState := {
                    st0 with
                      vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) :: st0.vtableAssigned
                      nextVTableId := st0.nextVTableId + 1
                  }
                  let res1 ← forIn vtd.methods (curSt0, SpecMap.empty)
                    (fun (item : Nat × PolyFunRef) (__s : MonoState × SpecMap TraitMethodName FnName) => do
                      let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun item.2) __s.1
                      pure (ForInStep.yield (nxtSt, (__s.2.insert ⟨mkName item.1⟩ fnName).2)))
                  let res2 ← forIn vtd.superSlots res1
                    (fun (ss : PolyVTableSuperSlot) (__s : MonoState × SpecMap TraitMethodName FnName) => do
                      let (superVtName, nxtSt) ← match ss.target with
                        | .Global gid tArgs cArgs trArgs =>
                          let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
                          let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
                          let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
                          internVTable? T bundle gid { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents } __s.1 fuel'
                        | .TraitRef trId =>
                          match ← resolveTraitRef? T bundle vtEnv trId with
                          | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                            let sTimpl ← findTraitImpl? bundle sImplId
                            let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                            match sTimpl.vtableGlobalId with
                            | some sVtGid => internVTable? T bundle sVtGid sEnv __s.1 fuel'
                            | none => internSynthesizedVTable? T bundle sImplId sEnv __s.1 fuel'
                          | .Builtin sTid _ _ =>
                            internBuiltinSizedVTable? T bundle sTid rSelf sd __s.1
                          | other =>
                            throw s!"supertrait slot {ss.slotIdx} of VTable `{vtd.name}` resolved to {repr other}"
                      let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId nxtSt
                      pure (ForInStep.yield (nxtSt2, (__s.2.insert ⟨mkName ss.slotIdx⟩ getterFn).2)))
                  pure ((⟨mkName st0.nextVTableId⟩ : VTableName), { res2.1 with vtables := (res2.1.vtables.insert ⟨mkName st0.nextVTableId⟩
                    { trait_name := ⟨mkName vtd.traitId⟩, size := sz, align := al, cells := cells, methods := res2.2 }).2 })) =
                Except.ok (vtName, st1) := by
              split at hint
              · split at hint <;> try (cases hint; done)
                split at hint
                · split at hint
                  · split at hint <;> try (cases hint; done)
                    exact ⟨_, hint⟩
                  · exact ⟨_, hint⟩
                · exact ⟨_, hint⟩
              · exact ⟨_, hint⟩
            simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
              throwThe, MonadExceptOf.throw] at hdo
            split at hdo <;> try (cases hdo; done)
            rename_i res1 hfor1
            split at hdo <;> try (cases hdo; done)
            rename_i res2 hfor2
            cases hdo
            exact Or.inr ⟨vtd, rSelf, sz, al, cells, sd, res1, res2, rfl, hrSelf, hlay, hcells,
              by assumption, hfor1, hfor2, rfl, rfl⟩

private theorem internSynthesizedVTable?_cases {T : Type} [Target T] {bundle : PolyBundle}
    {implId : Nat} {vtEnv : MonoEnv} {st0 st1 : MonoState} {vtName : VTableName} {fuel' : Nat}
    (hint : internSynthesizedVTable? T bundle implId vtEnv st0 (fuel' + 1) = .ok (vtName, st1)) :
    (st1 = st0 ∧ ∃ env', env' == vtEnv ∧ ((implId, env'), vtName) ∈ st0.synthVTables) ∨
    ∃ (timpl : PolyTraitImpl) (td : PolyTraitDecl) (selfPolyTy : PolyTyId)
      (rSelf : ResolvedTy) (sz : Specr.Size) (al : Specr.Align)
      (cells : Specr.SpecList (Offset × Specr.Size))
      (selfDestructRef? : Option ResolvedTraitRef)
      (res : MonoState × SpecMap TraitMethodName FnName),
      findTraitImpl? bundle implId = .ok timpl ∧
      findTraitDecl? bundle timpl.traitId = .ok td ∧
      timpl.implTypeArgs[0]? = some selfPolyTy ∧
      resolvePoly? T bundle vtEnv selfPolyTy true = .ok rSelf ∧
      rSelf.pointee.layout = .Sized sz al ∧
      rSelf.pointee.unsafe_cells = .Sized cells ∧
      st0.synthVTables.find? (fun p => p.1 == (implId, vtEnv)) = none ∧
      forIn (td.vtableMethodSlots.getD (List.range td.methods.length))
        ({ st0 with
          synthVTables := ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) :: st0.synthVTables
          nextVTableId := st0.nextVTableId + 1 }, SpecMap.empty)
        (fun (slotIdx : Nat) (__s : MonoState × SpecMap TraitMethodName FnName) =>
          match td.vtableMethodMap.find? (fun (p : Nat × Nat) => p.2 == slotIdx) with
          | some (methodId, _) =>
            match timpl.methods.find? (fun (p : Nat × PolyFunRef) => p.1 == methodId) with
            | some (_, methodFun) => do
              let v ← internVTableMethodShim? T bundle td methodId vtEnv methodFun __s.1
              pure (ForInStep.yield (v.2, (__s.2.insert ⟨mkName slotIdx⟩ v.1).2))
            | _ => throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {methodId} for vtable slot {slotIdx}"
          | none =>
            if td.vtableMethodSlots.isNone then
              match timpl.methods.find? (fun (p : Nat × PolyFunRef) => p.1 == slotIdx) with
              | some (_, methodFun) => do
                let v ← internVTableMethodShim? T bundle td slotIdx vtEnv methodFun __s.1
                pure (ForInStep.yield (v.2, (__s.2.insert ⟨mkName slotIdx⟩ v.1).2))
              | _ => throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {slotIdx} for synthesized vtable"
            else if td.dropSlot? == some slotIdx then
              match selfDestructRef? with
              | some dRef => do
                let v ← internDropShimForDestruct? T bundle td.id rSelf dRef __s.1
                pure (ForInStep.yield (v.2, (__s.2.insert ⟨mkName slotIdx⟩ v.1).2))
              | none => throw s!"TraitImpl `{timpl.name}` (#{implId}) missing Self: Destruct proof for vtable slot {slotIdx}"
            else
              match td.superTraitSlots.find? (fun (p : Nat × Nat × Nat) => p.1 == slotIdx) with
              | some (_, impIdx, superTraitId) =>
                match timpl.impliedTraitRefs[impIdx]? with
                | some superTrId => do
                  let rt ← resolveTraitRef? T bundle vtEnv superTrId
                  let v ← match rt with
                    | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                      let sTimpl ← findTraitImpl? bundle sImplId
                      let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                      match sTimpl.vtableGlobalId with
                      | some sVtGid => internVTable? T bundle sVtGid sEnv __s.1 fuel'
                      | none => internSynthesizedVTable? T bundle sImplId sEnv __s.1 fuel'
                    | .Builtin sTid _ _ =>
                      internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? __s.1
                    | other =>
                      throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
                  let g := internSuperVTableGetter? v.1 superTraitId v.2
                  pure (ForInStep.yield (g.2, (__s.2.insert ⟨mkName slotIdx⟩ g.1).2))
                | _ => throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {impIdx} for supertrait slot {slotIdx}"
              | _ => throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method for vtable slot {slotIdx}") = .ok res ∧
      vtName = ⟨mkName st0.nextVTableId⟩ ∧
      st1 = { res.1 with vtables := (res.1.vtables.insert vtName
        { trait_name := ⟨mkName td.id⟩, size := sz, align := al, cells := cells, methods := res.2 }).2 } := by
  unfold internSynthesizedVTable? at hint; dsimp only at hint
  split at hint
  · rename_i k _ hfind
    have hpred := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    cases hint
    simp only [BEq.beq] at hpred
    rcases Bool.and_eq_true _ _ |>.mp hpred with ⟨hk1, hk2⟩
    have hk1Eq := of_decide_eq_true hk1
    exact Or.inl ⟨rfl, k.2, hk2, by rw [← hk1Eq]; exact hmem⟩
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hint
    cases htimpl : findTraitImpl? bundle implId with
    | error _ => rw [htimpl] at hint; cases hint
    | ok timpl =>
      rw [htimpl] at hint; dsimp only at hint
      cases htd : findTraitDecl? bundle timpl.traitId with
      | error _ => rw [htd] at hint; cases hint
      | ok td =>
        rw [htd] at hint; dsimp only at hint
        cases hself : timpl.implTypeArgs[0]? with
        | none => rw [hself] at hint; cases hint
        | some selfPolyTy =>
          rw [hself] at hint; dsimp only at hint
          cases hrSelf : resolvePoly? T bundle vtEnv selfPolyTy true with
          | error _ => rw [hrSelf] at hint; cases hint
          | ok rSelf =>
            rw [hrSelf] at hint; dsimp only at hint
            cases hlay : rSelf.pointee.layout with
            | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
            | Sized sz al =>
              rw [hlay] at hint; dsimp only at hint
              cases hcells : rSelf.pointee.unsafe_cells with
              | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
              | Sized cells =>
                rw [hcells] at hint; dsimp only at hint
                cases hsd : td.selfDestructClauseIdx? with
                | none =>
                  rw [hsd] at hint; dsimp only at hint
                  split at hint <;> try (cases hint; done)
                  rename_i res hfor
                  cases hint
                  exact Or.inr ⟨timpl, td, selfPolyTy, rSelf, sz, al, cells, none, res,
                    rfl, htd, hself, hrSelf, hlay, hcells, by assumption,
                    by dsimp only; simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
                      throwThe, MonadExceptOf.throw] at hfor ⊢; exact hfor, rfl, rfl⟩
                | some dIdx =>
                  rw [hsd] at hint; dsimp only at hint
                  cases himp : timpl.impliedTraitRefs[dIdx]? with
                  | none => rw [himp] at hint; cases hint
                  | some dTrId =>
                    rw [himp] at hint; dsimp only at hint
                    cases hdr : resolveTraitRef? T bundle vtEnv dTrId with
                    | error _ => rw [hdr] at hint; cases hint
                    | ok dRef =>
                      rw [hdr] at hint; dsimp only at hint
                      split at hint <;> try (cases hint; done)
                      rename_i res hfor
                      cases hint
                      exact Or.inr ⟨timpl, td, selfPolyTy, rSelf, sz, al, cells, some dRef, res,
                        rfl, htd, hself, hrSelf, hlay, hcells, by assumption,
                        by dsimp only; simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
                          throwThe, MonadExceptOf.throw] at hfor ⊢; exact hfor, rfl, rfl⟩

end SpecialHelpers
/-! ## Section 4: `PromotedFunInst` & `FunInst.asPromoted` -/

section PromotedFunSection

local macro "prom_warn_sameNonWarn" pid:term "," s0:term : tactic => `(tactic| (
  generalize (8 : Nat) = fuel
  generalize $pid = pid0
  generalize $s0 = sInit
  revert pid0 sInit
  induction fuel with
  | zero =>
    intro pid0 sInit
    conv => rhs; whnf
    exact SameNonWarn.refl sInit
  | succ fuel' ih =>
    intro pid0 sInit
    conv => rhs; whnf
    split
    · exact SameNonWarn.refl sInit
    · split
      all_goals try exact SameNonWarn.refl sInit
      all_goals try exact ih _ sInit
      · rename_i pt alloc? _
        refine SameNonWarn.trans (ih pt sInit) ?_
        cases alloc? with
        | none => exact SameNonWarn.refl _
        | some a' => exact ih a' _
      · rename_i declId tArgs _ _ _
        refine SameNonWarn.trans ?_ (list_foldl_sameNonWarn tArgs _ (fun s t => ih t s) _)
        split
        · split
          · exact addWarning_sameNonWarn sInit _
          · exact SameNonWarn.refl sInit
        · exact SameNonWarn.refl sInit))

private theorem forIn_except_mono {α S : Type} (xs : List α)
    (R : S → S → Prop) (hRefl : ∀ s, R s s) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (step : α → S → Except String (ForInStep S))
    (hstep : ∀ x a b, step x a = .ok b → ∃ a', b = .yield a' ∧ R a a')
    {s0 s1 : S} (hfor : forIn xs s0 step = .ok s1) : R s0 s1 := by
  induction xs generalizing s0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hRefl s0
  | cons x rest ih =>
    rw [List.forIn_cons] at hfor
    simp only [bind, Except.bind, pure, Except.pure] at hfor
    obtain ⟨st, hst, hfor⟩ := except_bind_ok hfor
    obtain ⟨a', rfl, hr⟩ := hstep x s0 st hst
    exact hTrans s0 a' s1 hr (ih hfor)

private theorem prom_ite_except_elim {c : Prop} [Decidable c] {α β : Type}
    {t e : Except α β} {v : β} (h : (if c then t else e) = .ok v) :
    (c ∧ t = .ok v) ∨ (¬c ∧ e = .ok v) := by
  by_cases hc : c
  · simp [hc] at h; exact Or.inl ⟨hc, h⟩
  · simp [hc] at h; exact Or.inr ⟨hc, h⟩

private theorem internInst_preserves_constAndProm (st : MonoState) (k : MonoKey) :
    (internInst st k).2.constInitCaches = st.constInitCaches ∧
    (internInst st k).2.staticInitLockGlobal? = st.staticInitLockGlobal? ∧
    (internInst st k).2.staticInitData = st.staticInitData ∧
    (internInst st k).2.promotedGlobals = st.promotedGlobals := by
  unfold internInst; dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def AssignedCoh (st : MonoState) : Prop :=
  (∀ fid p, p ∈ st.assignedByFun.getD fid [] → p ∈ st.assigned ∧ p.1.funId = fid) ∧
  (∀ p ∈ st.assigned, p ∈ st.assignedByFun.getD p.1.funId []) ∧
  st.assigned.Pairwise (fun a b => (a.1 == b.1) = false)

private theorem AssignedCoh.of_cachesCoherent {T : Type} [Target T] {bundle : PolyBundle}
    {st : MonoState} (hc : MonoState.CachesCoherent T bundle st) : AssignedCoh st :=
  ⟨hc.assignedByFun_sub, hc.assignedByFun_compl, hc.assigned_beq_pw⟩

private theorem internInst_assignedCoh (st : MonoState) (key : MonoKey)
    (hcoh : AssignedCoh st) :
    AssignedCoh (internInst st key).2 ∧
    ∃ pk, (pk == key) = true ∧ (pk, (internInst st key).1) ∈ (internInst st key).2.assigned := by
  rcases hcoh with ⟨hsub, hcompl, hpw⟩
  cases hfind1 : (st.assignedByFun.getD key.funId []).find? (fun p => p.1 == key) with
  | some p =>
    rcases p with ⟨pk, pnm⟩
    have hmem : (pk, pnm) ∈ st.assignedByFun.getD key.funId [] := List.mem_of_find?_eq_some hfind1
    have hpred : (pk == key) = true := List.find?_some (p := fun p : MonoKey × FnName => p.1 == key) hfind1
    have hass : (pk, pnm) ∈ st.assigned := (hsub key.funId (pk, pnm) hmem).1
    have heq : internInst st key = (pnm, st) := by simp [internInst, hfind1]
    rw [heq]
    exact ⟨⟨hsub, hcompl, hpw⟩, pk, hpred, hass⟩
  | none =>
    cases hfind2 : (if st.assignedByFun.isEmpty then st.assigned.find? (fun p => p.1 == key) else none) with
    | some p =>
      rcases p with ⟨pk, pnm⟩
      have hheq : st.assignedByFun.isEmpty = true ∧ st.assigned.find? (fun p => p.1 == key) = some (pk, pnm) := by
        split at hfind2
        · exact ⟨‹_›, hfind2⟩
        · cases hfind2
      have hmem : (pk, pnm) ∈ st.assigned := List.mem_of_find?_eq_some hheq.2
      have hpred : (pk == key) = true := List.find?_some (p := fun p : MonoKey × FnName => p.1 == key) hheq.2
      have heq : internInst st key = (pnm, st) := by simp [internInst, hfind1, hheq.1, hheq.2]
      rw [heq]
      exact ⟨⟨hsub, hcompl, hpw⟩, pk, hpred, hmem⟩
    | none =>
      let nm : FnName := ⟨mkName st.nextFnId⟩
      let st' : MonoState := { st with
        worklist := st.worklist ++ [(key, nm)]
        assigned := (key, nm) :: st.assigned
        assignedByFun := st.assignedByFun.insert key.funId ((key, nm) :: st.assignedByFun.getD key.funId [])
        nextFnId := st.nextFnId + 1 }
      have heq : internInst st key = (nm, st') := by
        simp [internInst, hfind1, hfind2, nm, st']
      rw [heq]
      have hnotBeqAss : ∀ p ∈ st.assigned, (key == p.1) = false := by
        intro p hp
        cases hbeq : (key == p.1) with
        | false => rfl
        | true =>
          have hfunId : p.1.funId = key.funId := by
            rcases key with ⟨f1, e1, s1, cg1, ca1⟩
            rcases p with ⟨⟨f2, e2, s2, cg2, ca2⟩, pnm⟩
            change (f1 == f2 && e1 == e2 && s1 == s2 && cg1 == cg2 && ca1 == ca2) = true at hbeq
            simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
            exact hbeq.1.1.1.1.symm
          have hinB : p ∈ st.assignedByFun.getD key.funId [] := by
            rw [← hfunId]; exact hcompl p hp
          exact absurd (BEq.symm hbeq) (List.find?_eq_none.mp hfind1 p hinB)
      refine ⟨⟨fun fid p hp => ?_, fun p hp => ?_, List.pairwise_cons.mpr ⟨hnotBeqAss, hpw⟩⟩,
        key, beq_self_eq_true key, List.mem_cons_self ..⟩
      · dsimp only [st'] at hp
        rw [Std.HashMap.getD_insert] at hp
        split at hp
        · rename_i heqf
          simp only [beq_iff_eq] at heqf; subst heqf
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨List.mem_cons_self .., rfl⟩
          · have hsub' := hsub key.funId p hp
            exact ⟨List.mem_cons_of_mem _ hsub'.1, hsub'.2⟩
        · have hsub' := hsub fid p hp
          exact ⟨List.mem_cons_of_mem _ hsub'.1, hsub'.2⟩
      · dsimp only [st'] at hp ⊢
        rw [Std.HashMap.getD_insert]
        rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · split
          · rename_i heqf
            simp only [beq_iff_eq] at heqf
            rw [heqf]
            exact List.mem_cons_of_mem _ (hcompl p hp)
          · exact hcompl p hp

private theorem internInst_tbl_fnOfKey {st finalSt : MonoState} {prog : Program} {tbl : MonoTables}
    (key : MonoKey) (hcoh : AssignedCoh st)
    (hraw : MonoState.RawSub (internInst st key).2 finalSt)
    (hemb : MonoTables.Embedded finalSt prog tbl) :
    tbl.fnOfKey key = some (internInst st key).1 := by
  obtain ⟨hcoh', pk, hpk, hmem⟩ := internInst_assignedCoh st key hcoh
  have hfind := list_find?_reverse_map_snd_of_beq_mem_eqv (internInst st key).2.assigned key pk
    (internInst st key).1 hcoh'.2.2 hmem hpk
  rcases hraw.assigned_ext with ⟨pref, hp⟩
  exact hemb.fn_sub key _ (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ hfind)

private def cacheGlobalNames (st : MonoState) : List GlobalName :=
  st.staticInitLockGlobal?.toList ++
  st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
  st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2])

private def CacheIdsDisj (st : MonoState) : Prop :=
  (cacheGlobalNames st).Nodup ∧
  ∀ g ∈ cacheGlobalNames st, ∃ n < st.nextPromotedGlobalId, g = ⟨mkName n⟩

private theorem CacheIdsDisj.of_cachesCoherent {T : Type} [Target T] {bundle : PolyBundle}
    {st : MonoState} (hc : MonoState.CachesCoherent T bundle st) : CacheIdsDisj st := by
  refine ⟨hc.promoted_cache_disj, fun g hg => ?_⟩
  simp only [cacheGlobalNames, List.mem_append, Option.mem_toList, List.mem_flatMap,
    List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with (hl | ⟨⟨gid, bn, fn⟩, hmem, rfl | rfl⟩) | ⟨⟨⟨fid, env'⟩, rbn, fn⟩, hmem, rfl | rfl⟩
  · exact hc.promoted_ids _ (hc.staticInitLock_prom g hl)
  · rcases hc.staticInitData_prom gid g fn hmem with ⟨⟨_, hb⟩, _, _⟩
    exact hc.promoted_ids _ hb
  · rcases hc.staticInitData_prom gid bn g hmem with ⟨_, hf, _⟩
    exact hc.promoted_ids _ hf
  · rcases hc.constInitCaches_prom fid env' g fn hmem with ⟨_, _, ⟨_, hb⟩, _, _⟩
    exact hc.promoted_ids _ hb
  · rcases hc.constInitCaches_prom fid env' rbn g hmem with ⟨_, _, _, hf, _⟩
    exact hc.promoted_ids _ hf

private theorem CacheIdsDisj.fresh_not_mem {st : MonoState} (h : CacheIdsDisj st)
    {m : Nat} (hle : st.nextPromotedGlobalId ≤ m) (hfit : m < UInt32.size) :
    (⟨mkName m⟩ : GlobalName) ∉ cacheGlobalNames st := by
  intro hm
  rcases h.2 _ hm with ⟨n, hn, hnm⟩
  exact globalName_mkName_ne hfit (Nat.lt_trans (Nat.lt_of_lt_of_le hn hle) hfit) (by omega) hnm

private theorem CacheIdsDisj.of_eq {st st' : MonoState} (h : CacheIdsDisj st)
    (hle : st.nextPromotedGlobalId ≤ st'.nextPromotedGlobalId)
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData = st.staticInitData)
    (hcic : st'.constInitCaches = st.constInitCaches) :
    CacheIdsDisj st' := by
  have heq : cacheGlobalNames st' = cacheGlobalNames st := by
    simp only [cacheGlobalNames, hlock, hsid, hcic]
  rw [CacheIdsDisj, heq]
  exact ⟨h.1, fun g hg => let ⟨n, hn, hnm⟩ := h.2 g hg; ⟨n, Nat.lt_of_lt_of_le hn hle, hnm⟩⟩

private theorem nodup_insert_two_mid {α : Type} {a b : List α} {x y : α}
    (hnd : (a ++ b).Nodup) (hxy : x ≠ y)
    (hx : x ∉ a ++ b) (hy : y ∉ a ++ b) :
    (a ++ x :: y :: b).Nodup := by
  rw [List.nodup_append] at hnd ⊢
  rcases hnd with ⟨ha, hb, hab⟩
  simp only [List.mem_append, not_or] at hx hy
  refine ⟨ha, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hy.2, hb⟩⟩, fun z hz w hw heq => ?_⟩
  · rcases List.mem_cons.mp hm with rfl | hm'
    · exact hxy rfl
    · exact hx.2 hm'
  · subst heq
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hx.1 hz
    · rcases List.mem_cons.mp hw' with rfl | hw''
      · exact hy.1 hz
      · exact hab z hz z hw'' rfl

private theorem CacheIdsDisj.ensureStaticInitLock {st : MonoState} (h : CacheIdsDisj st)
    (hfit : (MiniRust.Poly.ensureStaticInitLock st).2.nextPromotedGlobalId < UInt32.size) :
    CacheIdsDisj (MiniRust.Poly.ensureStaticInitLock st).2 := by
  unfold MiniRust.Poly.ensureStaticInitLock at hfit ⊢
  dsimp only at hfit ⊢
  split
  · exact h
  · rename_i hnone
    simp only [hnone] at hfit
    have hfresh := h.fresh_not_mem (Nat.le_refl _) (Nat.lt_trans (Nat.lt_succ_self _) hfit)
    have hprev : cacheGlobalNames st =
        st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
        st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) := by
      simp [cacheGlobalNames, hnone]
    have hcur : cacheGlobalNames { st with
        nextPromotedGlobalId := st.nextPromotedGlobalId + 1
        staticInitLockGlobal? := some ⟨mkName st.nextPromotedGlobalId⟩
        promotedGlobals := (⟨mkName st.nextPromotedGlobalId⟩,
          { bytes := [some 0], relocations := [], align := Align.ONE }) :: st.promotedGlobals } =
        ⟨mkName st.nextPromotedGlobalId⟩ :: cacheGlobalNames st := by
      rw [hprev]; rfl
    rw [CacheIdsDisj, hcur]
    refine ⟨List.nodup_cons.mpr ⟨hfresh, h.1⟩, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨st.nextPromotedGlobalId, Nat.lt_succ_self _, rfl⟩
    · rcases h.2 g hg' with ⟨n, hn, hnm⟩
      exact ⟨n, Nat.lt_succ_of_lt hn, hnm⟩

private theorem CacheIdsDisj.cons_staticInitData {st st' : MonoState} {gid : Nat}
    (h : CacheIdsDisj st)
    (hle : st.nextPromotedGlobalId + 2 ≤ st'.nextPromotedGlobalId)
    (hfit : st'.nextPromotedGlobalId < UInt32.size)
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData =
      (gid, ⟨mkName st.nextPromotedGlobalId⟩, ⟨mkName (st.nextPromotedGlobalId + 1)⟩) :: st.staticInitData)
    (hcic : st'.constInitCaches = st.constInitCaches) :
    CacheIdsDisj st' := by
  have h0lt : st.nextPromotedGlobalId < UInt32.size := by omega
  have h1lt : st.nextPromotedGlobalId + 1 < UInt32.size := by omega
  have hx := h.fresh_not_mem (Nat.le_refl _) h0lt
  have hy := h.fresh_not_mem (Nat.le_succ _) h1lt
  have hxy : (⟨mkName st.nextPromotedGlobalId⟩ : GlobalName) ≠ ⟨mkName (st.nextPromotedGlobalId + 1)⟩ :=
    globalName_mkName_ne h0lt h1lt (by omega)
  have hnd : (cacheGlobalNames st').Nodup := by
    simp only [cacheGlobalNames, hlock, hsid, hcic, List.flatMap_cons, List.cons_append,
      List.nil_append, List.append_assoc]
    have hnd0 := h.1
    simp only [cacheGlobalNames, List.append_assoc] at hnd0 hx hy
    exact nodup_insert_two_mid hnd0 hxy hx hy
  refine ⟨hnd, fun g hg => ?_⟩
  simp only [cacheGlobalNames, hlock, hsid, hcic, List.flatMap_cons, List.mem_append,
    List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with (hl | ((rfl | rfl) | hs)) | hc
  · rcases h.2 g (by simp [cacheGlobalNames, hl]) with ⟨n, hn, hnm⟩
    exact ⟨n, by omega, hnm⟩
  · exact ⟨st.nextPromotedGlobalId, by omega, rfl⟩
  · exact ⟨st.nextPromotedGlobalId + 1, by omega, rfl⟩
  · rcases h.2 g (by simp [cacheGlobalNames, hs]) with ⟨n, hn, hnm⟩
    exact ⟨n, by omega, hnm⟩
  · rcases h.2 g (by simp [cacheGlobalNames, hc]) with ⟨n, hn, hnm⟩
    exact ⟨n, by omega, hnm⟩

private theorem CacheIdsDisj.cons_constInitCaches {st st' : MonoState} {k : Nat × MonoEnv}
    (h : CacheIdsDisj st)
    (hle : st.nextPromotedGlobalId + 2 ≤ st'.nextPromotedGlobalId)
    (hfit : st'.nextPromotedGlobalId < UInt32.size)
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData = st.staticInitData)
    (hcic : st'.constInitCaches =
      (k, ⟨mkName st.nextPromotedGlobalId⟩, ⟨mkName (st.nextPromotedGlobalId + 1)⟩) :: st.constInitCaches) :
    CacheIdsDisj st' := by
  have h0lt : st.nextPromotedGlobalId < UInt32.size := by omega
  have h1lt : st.nextPromotedGlobalId + 1 < UInt32.size := by omega
  have hx := h.fresh_not_mem (Nat.le_refl _) h0lt
  have hy := h.fresh_not_mem (Nat.le_succ _) h1lt
  have hxy : (⟨mkName st.nextPromotedGlobalId⟩ : GlobalName) ≠ ⟨mkName (st.nextPromotedGlobalId + 1)⟩ :=
    globalName_mkName_ne h0lt h1lt (by omega)
  have hnd : (cacheGlobalNames st').Nodup := by
    simp only [cacheGlobalNames, hlock, hsid, hcic, List.flatMap_cons, List.cons_append,
      List.nil_append]
    exact nodup_insert_two_mid h.1 hxy hx hy
  refine ⟨hnd, fun g hg => ?_⟩
  simp only [cacheGlobalNames, hlock, hsid, hcic, List.flatMap_cons, List.mem_append,
    List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with (hl | hs) | ((rfl | rfl) | hc)
  · rcases h.2 g (by simp [cacheGlobalNames, hl]) with ⟨n, hn, hnm⟩
    exact ⟨n, by omega, hnm⟩
  · rcases h.2 g (by simp [cacheGlobalNames, hs]) with ⟨n, hn, hnm⟩
    exact ⟨n, by omega, hnm⟩
  · exact ⟨st.nextPromotedGlobalId, by omega, rfl⟩
  · exact ⟨st.nextPromotedGlobalId + 1, by omega, rfl⟩
  · rcases h.2 g (by simp [cacheGlobalNames, hc]) with ⟨n, hn, hnm⟩
    exact ⟨n, by omega, hnm⟩

private def CachePromGapInv (lo hi0 : Nat) (st : MonoState) : Prop :=
  lo ≤ st.nextPromotedGlobalId ∧
  CacheIdsDisj st ∧
  (∀ lockName, st.staticInitLockGlobal? = some lockName →
    (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals) ∧
  (∀ g ∈ cacheGlobalNames st,
    ∃ n < st.nextPromotedGlobalId, g = ⟨mkName n⟩ ∧ (n < hi0 ∨ lo ≤ n))

private theorem CachePromGapInv.of_cachesCoherent {T : Type} [Target T] {bundle : PolyBundle}
    {st : MonoState} (hc : MonoState.CachesCoherent T bundle st) :
    CachePromGapInv st.nextPromotedGlobalId st.nextPromotedGlobalId st := by
  refine ⟨Nat.le_refl _, CacheIdsDisj.of_cachesCoherent hc, hc.staticInitLock_prom, fun g hg => ?_⟩
  rcases (CacheIdsDisj.of_cachesCoherent hc).2 g hg with ⟨n, hn, hnm⟩
  exact ⟨n, hn, hnm, Or.inl hn⟩

private theorem CachePromGapInv.of_rawSub_eq {lo hi0 : Nat} {st st' : MonoState}
    (h : CachePromGapInv lo hi0 st) (hraw : MonoState.RawSub st st')
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData = st.staticInitData)
    (hcic : st'.constInitCaches = st.constInitCaches) :
    CachePromGapInv lo hi0 st' := by
  refine ⟨Nat.le_trans h.1 hraw.nextProm_le,
    CacheIdsDisj.of_eq h.2.1 hraw.nextProm_le hlock hsid hcic,
    fun lockName hl => ?_,
    fun g hg => ?_⟩
  · rw [hlock] at hl
    rcases hraw.promoted_ext with ⟨pref, hpref⟩
    rw [hpref]
    exact List.mem_append_right pref (h.2.2.1 lockName hl)
  · have heq : cacheGlobalNames st' = cacheGlobalNames st := by
      simp only [cacheGlobalNames, hlock, hsid, hcic]
    rw [heq] at hg
    rcases h.2.2.2 g hg with ⟨n, hn, hnm, hdisj⟩
    exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hdisj⟩

private theorem CachePromGapInv.ensureStaticInitLock {lo hi0 : Nat} {st : MonoState}
    (h : CachePromGapInv lo hi0 st)
    (hfit : (MiniRust.Poly.ensureStaticInitLock st).2.nextPromotedGlobalId < UInt32.size) :
    CachePromGapInv lo hi0 (MiniRust.Poly.ensureStaticInitLock st).2 := by
  have hdisj := CacheIdsDisj.ensureStaticInitLock h.2.1 hfit
  unfold MiniRust.Poly.ensureStaticInitLock at hfit ⊢
  dsimp only at hfit ⊢
  split
  · exact h
  · rename_i hnone
    have hprev : cacheGlobalNames st =
        st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
        st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) := by
      simp [cacheGlobalNames, hnone]
    have hcur : cacheGlobalNames { st with
        nextPromotedGlobalId := st.nextPromotedGlobalId + 1
        staticInitLockGlobal? := some ⟨mkName st.nextPromotedGlobalId⟩
        promotedGlobals := (⟨mkName st.nextPromotedGlobalId⟩,
          { bytes := [some 0], relocations := [], align := Align.ONE }) :: st.promotedGlobals } =
        ⟨mkName st.nextPromotedGlobalId⟩ :: cacheGlobalNames st := by
      rw [hprev]; rfl
    refine ⟨Nat.le_trans h.1 (Nat.le_succ _), ?_, fun lockName hl => ?_, fun g hg => ?_⟩
    · simpa [MiniRust.Poly.ensureStaticInitLock, hnone] using hdisj
    · cases hl; exact List.mem_cons_self ..
    · rw [hcur] at hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨st.nextPromotedGlobalId, Nat.lt_succ_self _, rfl, Or.inr h.1⟩
      · rcases h.2.2.2 g hg' with ⟨n, hn, hnm, hgap⟩
        exact ⟨n, Nat.lt_succ_of_lt hn, hnm, hgap⟩

private theorem CachePromGapInv.cons_staticInitData {lo hi0 : Nat} {st st' : MonoState} {gid : Nat}
    (h : CachePromGapInv lo hi0 st)
    (hraw : MonoState.RawSub st st')
    (hle : st.nextPromotedGlobalId + 2 ≤ st'.nextPromotedGlobalId)
    (hfit : st'.nextPromotedGlobalId < UInt32.size)
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData =
      (gid, ⟨mkName st.nextPromotedGlobalId⟩, ⟨mkName (st.nextPromotedGlobalId + 1)⟩) :: st.staticInitData)
    (hcic : st'.constInitCaches = st.constInitCaches) :
    CachePromGapInv lo hi0 st' := by
  refine ⟨Nat.le_trans h.1 hraw.nextProm_le,
    CacheIdsDisj.cons_staticInitData h.2.1 hle hfit hlock hsid hcic,
    fun lockName hl => ?_,
    fun g hg => ?_⟩
  · rw [hlock] at hl
    rcases hraw.promoted_ext with ⟨pref, hpref⟩
    rw [hpref]; exact List.mem_append_right pref (h.2.2.1 lockName hl)
  · simp only [cacheGlobalNames, hlock, hsid, hcic, List.flatMap_cons, List.mem_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with (hl | ((rfl | rfl) | hs)) | hc
    · rcases h.2.2.2 g (by simp [cacheGlobalNames, hl]) with ⟨n, hn, hnm, hgap⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hgap⟩
    · exact ⟨st.nextPromotedGlobalId, by omega, rfl, Or.inr h.1⟩
    · exact ⟨st.nextPromotedGlobalId + 1, by omega, rfl, Or.inr (Nat.le_trans h.1 (Nat.le_succ _))⟩
    · rcases h.2.2.2 g (by simp [cacheGlobalNames, hs]) with ⟨n, hn, hnm, hgap⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hgap⟩
    · rcases h.2.2.2 g (by simp [cacheGlobalNames, hc]) with ⟨n, hn, hnm, hgap⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hgap⟩

private theorem CachePromGapInv.cons_constInitCaches {lo hi0 : Nat} {st st' : MonoState} {k : Nat × MonoEnv}
    (h : CachePromGapInv lo hi0 st)
    (hraw : MonoState.RawSub st st')
    (hle : st.nextPromotedGlobalId + 2 ≤ st'.nextPromotedGlobalId)
    (hfit : st'.nextPromotedGlobalId < UInt32.size)
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData = st.staticInitData)
    (hcic : st'.constInitCaches =
      (k, ⟨mkName st.nextPromotedGlobalId⟩, ⟨mkName (st.nextPromotedGlobalId + 1)⟩) :: st.constInitCaches) :
    CachePromGapInv lo hi0 st' := by
  refine ⟨Nat.le_trans h.1 hraw.nextProm_le,
    CacheIdsDisj.cons_constInitCaches h.2.1 hle hfit hlock hsid hcic,
    fun lockName hl => ?_,
    fun g hg => ?_⟩
  · rw [hlock] at hl
    rcases hraw.promoted_ext with ⟨pref, hpref⟩
    rw [hpref]; exact List.mem_append_right pref (h.2.2.1 lockName hl)
  · simp only [cacheGlobalNames, hlock, hsid, hcic, List.flatMap_cons, List.mem_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with (hl | hs) | ((rfl | rfl) | hc)
    · rcases h.2.2.2 g (by simp [cacheGlobalNames, hl]) with ⟨n, hn, hnm, hgap⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hgap⟩
    · rcases h.2.2.2 g (by simp [cacheGlobalNames, hs]) with ⟨n, hn, hnm, hgap⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hgap⟩
    · exact ⟨st.nextPromotedGlobalId, by omega, rfl, Or.inr h.1⟩
    · exact ⟨st.nextPromotedGlobalId + 1, by omega, rfl, Or.inr (Nat.le_trans h.1 (Nat.le_succ _))⟩
    · rcases h.2.2.2 g (by simp [cacheGlobalNames, hc]) with ⟨n, hn, hnm, hgap⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn hraw.nextProm_le, hnm, hgap⟩

private def PromStateStep (st st' : MonoState) : Prop :=
  MonoState.RawSub st st' ∧
  st'.constInitCaches = st.constInitCaches ∧
  (PromCacheKeysCoh st → PromCacheKeysCoh st') ∧
  (∀ lo hi0, CachePromGapInv lo hi0 st → st'.nextPromotedGlobalId < UInt32.size → CachePromGapInv lo hi0 st')

private theorem PromStateStep.refl (s : MonoState) : PromStateStep s s :=
  ⟨MonoState.RawSub.refl s, rfl, (fun h => h), (fun _ _ h _ => h)⟩

private theorem PromStateStep.trans {s0 s1 s2 : MonoState}
    (h01 : PromStateStep s0 s1) (h12 : PromStateStep s1 s2) : PromStateStep s0 s2 :=
  ⟨MonoState.RawSub.trans h01.1 h12.1,
   h12.2.1.trans h01.2.1,
   (fun hc => h12.2.2.1 (h01.2.2.1 hc)),
   (fun lo hi0 hg hfit2 => h12.2.2.2 lo hi0 (h01.2.2.2 lo hi0 hg (Nat.lt_of_le_of_lt h12.1.nextProm_le hfit2)) hfit2)⟩

private theorem PromStateStep.of_sameCacheFields {st st' : MonoState}
    (hraw : MonoState.RawSub st st')
    (hcic : st'.constInitCaches = st.constInitCaches)
    (hlock : st'.staticInitLockGlobal? = st.staticInitLockGlobal?)
    (hsid : st'.staticInitData = st.staticInitData)
    (hcoh : PromCacheKeysCoh st → PromCacheKeysCoh st') :
    PromStateStep st st' :=
  ⟨hraw, hcic, hcoh, fun _ _ hg _ => CachePromGapInv.of_rawSub_eq hg hraw hlock hsid hcic⟩

private theorem nodup_flatMap_pair_sub {α β : Type} {sub sup : List (α × β × β)}
    (hsub : sub.Nodup) (hmem : ∀ t ∈ sub, t ∈ sup)
    (hnd : (sup.flatMap (fun p => [p.2.1, p.2.2])).Nodup) :
    (sub.flatMap (fun p => [p.2.1, p.2.2])).Nodup := by
  induction sub with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    rcases List.nodup_cons.mp hsub with ⟨htNotMem, htsNd⟩
    have ihts := ih htsNd (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
    obtain ⟨l1, l2, hsup⟩ := List.append_of_mem (hmem t (List.mem_cons_self ..))
    have hnd' := hnd
    rw [hsup] at hnd'
    simp only [List.flatMap_append, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_append] at hnd'
    rcases hnd' with ⟨_, hright, hcross⟩
    rcases List.nodup_cons.mp hright with ⟨ht1, ht2r⟩
    rcases List.nodup_cons.mp ht2r with ⟨ht2, _⟩
    have ht12 : t.2.1 ≠ t.2.2 := fun heq => ht1 (heq ▸ List.mem_cons_self ..)
    have htNotRest : ∀ x, (x = t.2.1 ∨ x = t.2.2) → x ∉ ts.flatMap (fun p => [p.2.1, p.2.2]) := by
      intro x hx hm
      rcases List.mem_flatMap.mp hm with ⟨u, hu, hxu⟩
      have hut : u ≠ t := fun heq => htNotMem (heq ▸ hu)
      have huSup := hmem u (List.mem_cons_of_mem _ hu)
      rw [hsup, List.mem_append, List.mem_cons] at huSup
      rcases huSup with hu1 | rfl | hu2
      · exact hcross x (List.mem_flatMap.mpr ⟨u, hu1, hxu⟩) x (by
          rcases hx with rfl | rfl
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
      · exact hut rfl
      · rcases hx with rfl | rfl
        · exact ht1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu2, hxu⟩))
        · exact ht2 (List.mem_flatMap.mpr ⟨u, hu2, hxu⟩)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    exact List.nodup_cons.mpr ⟨fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact ht12 heq
      · exact htNotRest _ (Or.inl rfl) hm',
      List.nodup_cons.mpr ⟨htNotRest _ (Or.inr rfl), ihts⟩⟩

private theorem constInitCache_pair_disj {st : MonoState} {fid : Nat} {env' : MonoEnv}
    {rbn fn : GlobalName}
    (hnd : (cacheGlobalNames st).Nodup)
    (hc : ((fid, env'), rbn, fn) ∈ st.constInitCaches) :
    rbn ≠ fn ∧
    (∀ lockName, st.staticInitLockGlobal? = some lockName → lockName ≠ rbn ∧ lockName ≠ fn) ∧
    (∀ g ∈ st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]), g ≠ rbn ∧ g ≠ fn) := by
  have hnd' := hnd
  simp only [cacheGlobalNames] at hnd'
  rcases List.nodup_append.mp hnd' with ⟨hls, hcic, hcross⟩
  have hpair : ([((fid, env'), rbn, fn)].flatMap (fun p => [p.2.1, p.2.2])).Nodup :=
    nodup_flatMap_pair_sub (List.pairwise_singleton _ _) (fun t ht => by
      simp only [List.mem_singleton] at ht; exact ht ▸ hc) hcic
  have hne : rbn ≠ fn := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
      List.mem_singleton] at hpair
    exact hpair.1
  have hrbMem : rbn ∈ st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) :=
    List.mem_flatMap.mpr ⟨_, hc, List.mem_cons_self ..⟩
  have hfnMem : fn ∈ st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2]) :=
    List.mem_flatMap.mpr ⟨_, hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  refine ⟨hne, fun lockName hl => ?_, fun g hg => ?_⟩
  · have hm : lockName ∈ st.staticInitLockGlobal?.toList ++ st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) :=
      List.mem_append_left _ (Option.mem_toList.mpr hl)
    exact ⟨hcross _ hm _ hrbMem, hcross _ hm _ hfnMem⟩
  · have hm : g ∈ st.staticInitLockGlobal?.toList ++ st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) :=
      List.mem_append_right _ hg
    exact ⟨hcross _ hm _ hrbMem, hcross _ hm _ hfnMem⟩

private theorem outer_cache_globals_nodup {st : MonoState} {fid : Nat} {env' : MonoEnv}
    {lockName retBufName flagName : GlobalName} {entries : List StaticInitEntry}
    (hnd : (cacheGlobalNames st).Nodup)
    (hlock : st.staticInitLockGlobal? = some lockName)
    (hc : ((fid, env'), retBufName, flagName) ∈ st.constInitCaches)
    (hentNd : (entries.map (·.gid)).Nodup)
    (hentMem : ∀ e ∈ entries, (e.gid, e.bufName, e.flagName) ∈ st.staticInitData) :
    (lockName :: retBufName :: flagName :: entries.flatMap (fun e => [e.bufName, e.flagName])).Nodup := by
  rcases constInitCache_pair_disj hnd hc with ⟨hrf, hlockC, hsidC⟩
  rcases hlockC lockName hlock with ⟨hlr, hlf⟩
  have hnd' := hnd
  simp only [cacheGlobalNames, hlock, Option.toList_some] at hnd'
  rcases List.nodup_append.mp hnd' with ⟨hls, _, _⟩
  rcases List.nodup_cons.mp hls with ⟨hlockSid, hsidNd⟩
  have hsubEq : entries.flatMap (fun e => [e.bufName, e.flagName]) =
      (entries.map (fun e => (e.gid, e.bufName, e.flagName))).flatMap (fun p => [p.2.1, p.2.2]) := by
    simp [List.flatMap_map]
  have hsubNd : (entries.map (fun e => (e.gid, e.bufName, e.flagName))).Nodup := by
    have hpw : entries.Pairwise (fun a b => a.gid ≠ b.gid) := List.pairwise_map.mp hentNd
    exact List.pairwise_map.mpr (hpw.imp (fun h heq => h (congrArg Prod.fst heq)))
  have hentFlatNd : (entries.flatMap (fun e => [e.bufName, e.flagName])).Nodup := by
    rw [hsubEq]
    exact nodup_flatMap_pair_sub hsubNd (fun t ht => by
      rcases List.mem_map.mp ht with ⟨e, he, rfl⟩
      exact hentMem e he) hsidNd
  have hentToSid : ∀ g ∈ entries.flatMap (fun e => [e.bufName, e.flagName]),
      g ∈ st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) := by
    intro g hg
    rcases List.mem_flatMap.mp hg with ⟨e, he, hge⟩
    exact List.mem_flatMap.mpr ⟨(e.gid, e.bufName, e.flagName), hentMem e he, hge⟩
  refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
    List.nodup_cons.mpr ⟨fun hm => ?_, hentFlatNd⟩⟩⟩
  · rcases List.mem_cons.mp hm with rfl | hm1
    · exact hlr rfl
    · rcases List.mem_cons.mp hm1 with rfl | hm2
      · exact hlf rfl
      · exact hlockSid (hentToSid _ hm2)
  · rcases List.mem_cons.mp hm with rfl | hm1
    · exact hrf rfl
    · exact (hsidC _ (hentToSid _ hm1)).1 rfl
  · exact (hsidC _ (hentToSid _ hm)).2 rfl

local macro "solve_prom_locals_find" hfor:ident "," hget:ident : tactic => `(tactic| (
  refine instantiatePolyLocals?_get_reverse_find? _ (fun x a b hs => ?_) $hfor _ _ $hget
  try dsimp only at hs
  split at hs <;> try (cases hs; done)
  rename_i r hr
  by_cases hne : (r.poTree != PointeeOnlyTree.plain) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hs
    cases hs
    refine ⟨r, _, hr, ?_, by rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]⟩
    prom_warn_sameNonWarn x.snd, a.snd.snd
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hs
    cases hs
    refine ⟨r, _, hr, ?_, by rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]⟩
    prom_warn_sameNonWarn x.snd, a.snd.snd))

local macro "solve_prom_locals" hfor:ident : tactic => `(tactic| (
  refine instantiatePolyLocals?_step_wf _ (fun x a b hs => ?_) $hfor
  try dsimp only at hs
  split at hs <;> try (cases hs; done)
  rename_i r hr
  by_cases hne : (r.poTree != PointeeOnlyTree.plain) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hs
    cases hs
    refine ⟨r, _, hr, ?_, by rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]⟩
    prom_warn_sameNonWarn x.snd, a.snd.snd
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hs
    cases hs
    refine ⟨r, _, hr, ?_, by rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]⟩
    prom_warn_sameNonWarn x.snd, a.snd.snd))

/-- Each `(targetLoc, ptPolyId) ∈ pf.promotedLocals` is allocated in `st.promotedGlobals` as an
    uninitialized (none bytes) buffer of `rPt.ty`'s layout, embedded in `prog.globals`, and recorded in `subs`. -/
structure PromotedSubsWf (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (env : MonoEnv) (pf : PolyFunction) (st : MonoState)
    (subs : List (Nat × GlobalName × Ty)) : Prop where
  subs_nodup : (subs.map (·.2.1)).Nodup
  subs_complete : ∀ targetLoc ptPolyId, (targetLoc, ptPolyId) ∈ pf.promotedLocals →
    ∃ bufName rPt sz al,
      (targetLoc, bufName, rPt.ty) ∈ subs ∧
      resolvePoly? T bundle env ptPolyId = .ok rPt ∧
      rPt.ty.layout? T = some (.Sized sz al) ∧
      (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st.promotedGlobals ∧
      prog.globals.get bufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
  subs_sound : ∀ targetLoc bufName ty, (targetLoc, bufName, ty) ∈ subs →
    ∃ ptPolyId rPt sz al,
      (targetLoc, ptPolyId) ∈ pf.promotedLocals ∧
      resolvePoly? T bundle env ptPolyId = .ok rPt ∧
      rPt.ty = ty ∧
      rPt.ty.layout? T = some (.Sized sz al) ∧
      (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st.promotedGlobals ∧
      prog.globals.get bufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }

private theorem PromotedSubsWf.of_rawSub {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {env : MonoEnv} {pf : PolyFunction} {s0 s1 : MonoState} {subs : List (Nat × GlobalName × Ty)}
    (hraw : MonoState.RawSub s0 s1) (h : PromotedSubsWf T bundle prog env pf s0 subs) :
    PromotedSubsWf T bundle prog env pf s1 subs := by
  rcases hraw.promoted_ext with ⟨pref, hpref⟩
  refine ⟨h.subs_nodup, fun tl pid hm => ?_, fun tl bn ty hm => ?_⟩
  · rcases h.subs_complete tl pid hm with ⟨bn, rPt, sz, al, hm', hr, hl, hpg, hgg⟩
    exact ⟨bn, rPt, sz, al, hm', hr, hl, by rw [hpref]; exact List.mem_append_right pref hpg, hgg⟩
  · rcases h.subs_sound tl bn ty hm with ⟨pid, rPt, sz, al, hm', hr, hty, hl, hpg, hgg⟩
    exact ⟨pid, rPt, sz, al, hm', hr, hty, hl, by rw [hpref]; exact List.mem_append_right pref hpg, hgg⟩

/-- Public mirror of `placeExprTy?` (`tcb/PolyMiniRust/Monomorphize.lean`). -/
def specPlaceExprTy? (locals : SpecMap LocalName Ty) : PlaceExpr → Option Ty
  | .Local name => locals.get name
  | .Deref _ ty => some ty
  | .Field root field =>
    match specPlaceExprTy? locals root with
    | some (.Tuple sizedFields _ unsizedField) =>
      if field ≥ 0 then
        let idx := field.toNat
        if idx < sizedFields.length then
          (sizedFields[idx]?).map Prod.snd
        else if idx == sizedFields.length then
          unsizedField
        else none
      else none
    | some (.Union fields _ _ _) =>
      if field ≥ 0 then
        (fields[field.toNat]?).map Prod.snd
      else none
    | _ => none
  | .Index root _ =>
    match specPlaceExprTy? locals root with
    | some (.Array elem _) | some (.Slice elem) => some elem
    | _ => none
  | .Downcast root disc =>
    match specPlaceExprTy? locals root with
    | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
    | _ => none

mutual
  /-- Public mirror of `collectPlaceNonEnumDiscPlaces?`. -/
  def specCollectPlaceNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyPlaceExpr → Except String (List PolyPlaceExpr)
    | .Local _ | .Global _ _ _ => return []
    | .Deref operand _ => specCollectValueNonEnumDiscPlaces? T bundle env operand
    | .Field root _ | .Downcast root _ _ => specCollectPlaceNonEnumDiscPlaces? T bundle env root
    | .Index root index => do
      let ps1 ← specCollectPlaceNonEnumDiscPlaces? T bundle env root
      let ps2 ← specCollectValueNonEnumDiscPlaces? T bundle env index
      return ps1 ++ ps2

  /-- Public mirror of `collectValueListNonEnumDiscPlaces?`. -/
  def specCollectValueListNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      List PolyValueExpr → Except String (List PolyPlaceExpr)
    | [] => return []
    | v :: rest => do
      let ps1 ← specCollectValueNonEnumDiscPlaces? T bundle env v
      let ps2 ← specCollectValueListNonEnumDiscPlaces? T bundle env rest
      return ps1 ++ ps2

  /-- Public mirror of `collectValueNonEnumDiscPlaces?`. -/
  def specCollectValueNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyValueExpr → Except String (List PolyPlaceExpr)
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => return []
    | .Tuple elems _ => specCollectValueListNonEnumDiscPlaces? T bundle env elems
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v =>
      specCollectValueNonEnumDiscPlaces? T bundle env v
    | .GetDiscriminant place placeTy? => do
      let inner ← specCollectPlaceNonEnumDiscPlaces? T bundle env place
      match placeTy? with
      | some ptId =>
        let mPt ← resolvePolyTy? T bundle env ptId
        match mPt with
        | .Enum .. => return inner
        | _ => return inner ++ [place]
      | none => return inner
    | .Load place | .AddrOf place _ => specCollectPlaceNonEnumDiscPlaces? T bundle env place
    | .BinOp _ l r => do
      let ps1 ← specCollectValueNonEnumDiscPlaces? T bundle env l
      let ps2 ← specCollectValueNonEnumDiscPlaces? T bundle env r
      return ps1 ++ ps2
end

/-- Public mirror of `collectStmtNonEnumDiscPlaces?`. -/
def specCollectStmtNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyStatement → Except String (List PolyPlaceExpr)
  | .Assign dest src => do
    let ps1 ← specCollectPlaceNonEnumDiscPlaces? T bundle env dest
    let ps2 ← specCollectValueNonEnumDiscPlaces? T bundle env src
    return ps1 ++ ps2
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    specCollectPlaceNonEnumDiscPlaces? T bundle env p
  | .StorageLive _ | .StorageDead _ => return []

/-- Public mirror of `collectArgNonEnumDiscPlaces?`. -/
def specCollectArgNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyArgumentExpr → Except String (List PolyPlaceExpr)
  | .ByValue v => specCollectValueNonEnumDiscPlaces? T bundle env v
  | .InPlace p => specCollectPlaceNonEnumDiscPlaces? T bundle env p

/-- Public mirror of `collectTermNonEnumDiscPlaces?`. -/
def specCollectTermNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyTerminator → Except String (List PolyPlaceExpr)
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => return []
  | .Switch val _ _ | .StartUnwind val _ => specCollectValueNonEnumDiscPlaces? T bundle env val
  | .Intrinsic _ args ret _ => do
    let ps1 ← specCollectValueListNonEnumDiscPlaces? T bundle env args
    let ps2 ← specCollectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps1 ++ ps2
  | .Call _ _ args ret _ _ => do
    let mut ps : List PolyPlaceExpr := []
    for a in args do
      ps := ps ++ (← specCollectArgNonEnumDiscPlaces? T bundle env a)
    let pr ← specCollectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps ++ pr
  | .CallIndirect fnVal _ args ret _ _ => do
    let mut ps ← specCollectValueNonEnumDiscPlaces? T bundle env fnVal
    for a in args do
      ps := ps ++ (← specCollectArgNonEnumDiscPlaces? T bundle env a)
    let pr ← specCollectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps ++ pr
  | .Drop place _ _ _ _ _ packedSub? _ => do
    let ps1 ← specCollectPlaceNonEnumDiscPlaces? T bundle env place
    match packedSub? with
    | some (base, _, _) =>
      let ps2 ← specCollectPlaceNonEnumDiscPlaces? T bundle env base
      return ps1 ++ ps2
    | none => return ps1

/-- Public mirror of `isDestructTraitDecl`. -/
def specIsDestructTraitDecl (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td => td.langItem == some "Destruct"
  | none => false

/-- Public mirror of `traitRefDeclId?`. -/
def specTraitRefDeclId? (bundle : PolyBundle) : ResolvedTraitRef → Option Nat
  | .Impl implId _ _ _ => (bundle.traitImpls.find? (·.id == implId)).map (·.traitId)
  | .Builtin tid _ _ => some tid
  | .Dyn tid _ _ _ _ _ _ _ _ => some tid
  | .UnsupportedDynAssocBound tid => some tid
  | .NoopDestruct | .UnknownDestruct => none

/-- Public mirror of the unwind block kind calculation in `instantiatePolyFunction?`. -/
def specUwKindOf (blocks : List (Nat × PolyBasicBlock)) (u : Nat) (blkKind : BbKind) : BbKind :=
  match blocks.find? (·.1 == u) with
  | some (_, ublk) => ublk.kind
  | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate

private theorem specPlaceExprTy?_eq_of_rec
    (f : SpecMap LocalName Ty → PlaceExpr → Option Ty)
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none) :
    ∀ locals p, f locals p = specPlaceExprTy? locals p := by
  intro locals p
  cases p with
  | Local name => exact hL locals name
  | Deref op ty => exact hD locals op ty
  | Field root field =>
    rw [hF, specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals root]; rfl
  | Index root idx =>
    rw [hI, specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals root]; rfl
  | Downcast root disc =>
    rw [hDc, specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals root]; rfl

private theorem specPlaceExprTy?_of_eq
    {f : SpecMap LocalName Ty → PlaceExpr → Option Ty}
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none)
    {locals : SpecMap LocalName Ty} {p : PlaceExpr} {optTy : Option Ty}
    (h : f locals p = optTy) :
    specPlaceExprTy? locals p = optTy := by
  rw [← specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals p]; exact h

private theorem specPlaceExprTy?_not_int
    {f : SpecMap LocalName Ty → PlaceExpr → Option Ty}
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none)
    {locals : SpecMap LocalName Ty} {p : PlaceExpr}
    (h : ∀ destIt, f locals p = some (.Int destIt) → False) :
    match specPlaceExprTy? locals p with
    | some (.Int _) => False
    | _ => True := by
  rw [← specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals p]
  cases hf : f locals p with
  | none => trivial
  | some ty =>
    cases ty with
    | Int it => exact h it hf
    | _ => trivial

private theorem specPlaceExprTy?_nonenum_val_true
    {f : SpecMap LocalName Ty → PlaceExpr → Option Ty}
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none)
    (locals : SpecMap LocalName Ty) (p : PlaceExpr)
    (hb : (f locals p == some unitTy) = true) :
    ValueExpr.Tuple [] unitTy =
    (if specPlaceExprTy? locals p == some unitTy then ValueExpr.Tuple [] unitTy
     else ValueExpr.Constant (.Int 0) (.Int (match specPlaceExprTy? locals p with
       | some (.Int it) => it
       | _ => u8IntTy))) := by
  rw [← specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals p, hb]; rfl

private theorem specPlaceExprTy?_nonenum_val_false
    {f : SpecMap LocalName Ty → PlaceExpr → Option Ty}
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none)
    (locals : SpecMap LocalName Ty) (p : PlaceExpr)
    (hb : (f locals p == some unitTy) = false) :
    ValueExpr.Constant (.Int 0) (.Int (match f locals p with
      | some (.Int it) => it
      | _ => u8IntTy)) =
    (if specPlaceExprTy? locals p == some unitTy then ValueExpr.Tuple [] unitTy
     else ValueExpr.Constant (.Int 0) (.Int (match specPlaceExprTy? locals p with
       | some (.Int it) => it
       | _ => u8IntTy))) := by
  rw [← specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals p, hb]; rfl

private theorem specPlaceExprTy?_elide_ret_true
    {f : SpecMap LocalName Ty → PlaceExpr → Option Ty}
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none)
    (locals : SpecMap LocalName Ty) (p : PlaceExpr)
    (hb : (f locals p == some unitTy) = true) :
    ([Statement.Assign p (.Tuple [] unitTy)] : List Statement) =
    (if specPlaceExprTy? locals p == some unitTy then [Statement.Assign p (.Tuple [] unitTy)] else []) := by
  rw [← specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals p, hb]; rfl

private theorem specPlaceExprTy?_elide_ret_false
    {f : SpecMap LocalName Ty → PlaceExpr → Option Ty}
    (hL : ∀ locals name, f locals (.Local name) = locals.get name)
    (hD : ∀ locals op ty, f locals (.Deref op ty) = some ty)
    (hF : ∀ locals root field, f locals (.Field root field) =
      match f locals root with
      | some (.Tuple sizedFields _ unsizedField) =>
        if field ≥ 0 then
          let idx := field.toNat
          if idx < sizedFields.length then (sizedFields[idx]?).map Prod.snd
          else if idx == sizedFields.length then unsizedField
          else none
        else none
      | some (.Union fields _ _ _) =>
        if field ≥ 0 then (fields[field.toNat]?).map Prod.snd else none
      | _ => none)
    (hI : ∀ locals root idx, f locals (.Index root idx) =
      match f locals root with
      | some (.Array elem _) | some (.Slice elem) => some elem
      | _ => none)
    (hDc : ∀ locals root disc, f locals (.Downcast root disc) =
      match f locals root with
      | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
      | _ => none)
    (locals : SpecMap LocalName Ty) (p : PlaceExpr)
    (hb : (f locals p == some unitTy) = false) :
    ([] : List Statement) =
    (if specPlaceExprTy? locals p == some unitTy then [Statement.Assign p (.Tuple [] unitTy)] else []) := by
  rw [← specPlaceExprTy?_eq_of_rec f hL hD hF hI hDc locals p, hb]; rfl

mutual
  private theorem specCollectPlace_eq_of_rec (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (fP : PolyPlaceExpr → Except String (List PolyPlaceExpr))
      (fVL : List PolyValueExpr → Except String (List PolyPlaceExpr))
      (fV : PolyValueExpr → Except String (List PolyPlaceExpr))
      (hP_local : ∀ n, fP (.Local n) = .ok [])
      (hP_global : ∀ g r t, fP (.Global g r t) = .ok [])
      (hP_deref : ∀ v t, fP (.Deref v t) = fV v)
      (hP_field : ∀ r f, fP (.Field r f) = fP r)
      (hP_down : ∀ r d t, fP (.Downcast r d t) = fP r)
      (hP_idx : ∀ r i, fP (.Index r i) = (do let ps1 ← fP r; let ps2 ← fV i; return ps1 ++ ps2))
      (hVL_nil : fVL [] = .ok [])
      (hVL_cons : ∀ v rest, fVL (v :: rest) = (do let ps1 ← fV v; let ps2 ← fVL rest; return ps1 ++ ps2))
      (hV_const : ∀ c t, fV (.Constant c t) = .ok [])
      (hV_size : ∀ t, fV (.SizeOf t) = .ok [])
      (hV_align : ∀ t, fV (.AlignOf t) = .ok [])
      (hV_tup : ∀ es t, fV (.Tuple es t) = fVL es)
      (hV_rep : ∀ v c t, fV (.Repeat v c t) = fV v)
      (hV_uni : ∀ i v t, fV (.Union i v t) = fV v)
      (hV_var : ∀ i j v t, fV (.Variant i j v t) = fV v)
      (hV_unop : ∀ op v, fV (.UnOp op v) = fV v)
      (hV_disc : ∀ p pt, fV (.GetDiscriminant p pt) = (do
        let inner ← fP p
        match pt with
        | some ptId =>
          let mPt ← resolvePolyTy? T bundle env ptId
          match mPt with
          | .Enum .. => return inner
          | _ => return inner ++ [p]
        | none => return inner))
      (hV_load : ∀ p, fV (.Load p) = fP p)
      (hV_addr : ∀ p t, fV (.AddrOf p t) = fP p)
      (hV_bin : ∀ op l r, fV (.BinOp op l r) = (do let ps1 ← fV l; let ps2 ← fV r; return ps1 ++ ps2))
      (p : PolyPlaceExpr) :
      fP p = specCollectPlaceNonEnumDiscPlaces? T bundle env p := by
    cases p with
    | Local n => exact hP_local n
    | Global g r t => exact hP_global g r t
    | Deref v t =>
      rw [hP_deref]
      exact specCollectValue_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin v
    | Field r f =>
      rw [hP_field]
      exact specCollectPlace_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin r
    | Downcast r d t =>
      rw [hP_down]
      exact specCollectPlace_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin r
    | Index r i =>
      rw [hP_idx,
        specCollectPlace_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin r,
        specCollectValue_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin i]
      rfl

  private theorem specCollectValueList_eq_of_rec (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (fP : PolyPlaceExpr → Except String (List PolyPlaceExpr))
      (fVL : List PolyValueExpr → Except String (List PolyPlaceExpr))
      (fV : PolyValueExpr → Except String (List PolyPlaceExpr))
      (hP_local : ∀ n, fP (.Local n) = .ok [])
      (hP_global : ∀ g r t, fP (.Global g r t) = .ok [])
      (hP_deref : ∀ v t, fP (.Deref v t) = fV v)
      (hP_field : ∀ r f, fP (.Field r f) = fP r)
      (hP_down : ∀ r d t, fP (.Downcast r d t) = fP r)
      (hP_idx : ∀ r i, fP (.Index r i) = (do let ps1 ← fP r; let ps2 ← fV i; return ps1 ++ ps2))
      (hVL_nil : fVL [] = .ok [])
      (hVL_cons : ∀ v rest, fVL (v :: rest) = (do let ps1 ← fV v; let ps2 ← fVL rest; return ps1 ++ ps2))
      (hV_const : ∀ c t, fV (.Constant c t) = .ok [])
      (hV_size : ∀ t, fV (.SizeOf t) = .ok [])
      (hV_align : ∀ t, fV (.AlignOf t) = .ok [])
      (hV_tup : ∀ es t, fV (.Tuple es t) = fVL es)
      (hV_rep : ∀ v c t, fV (.Repeat v c t) = fV v)
      (hV_uni : ∀ i v t, fV (.Union i v t) = fV v)
      (hV_var : ∀ i j v t, fV (.Variant i j v t) = fV v)
      (hV_unop : ∀ op v, fV (.UnOp op v) = fV v)
      (hV_disc : ∀ p pt, fV (.GetDiscriminant p pt) = (do
        let inner ← fP p
        match pt with
        | some ptId =>
          let mPt ← resolvePolyTy? T bundle env ptId
          match mPt with
          | .Enum .. => return inner
          | _ => return inner ++ [p]
        | none => return inner))
      (hV_load : ∀ p, fV (.Load p) = fP p)
      (hV_addr : ∀ p t, fV (.AddrOf p t) = fP p)
      (hV_bin : ∀ op l r, fV (.BinOp op l r) = (do let ps1 ← fV l; let ps2 ← fV r; return ps1 ++ ps2))
      (vs : List PolyValueExpr) :
      fVL vs = specCollectValueListNonEnumDiscPlaces? T bundle env vs := by
    cases vs with
    | nil => exact hVL_nil
    | cons v rest =>
      rw [hVL_cons,
        specCollectValue_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin v,
        specCollectValueList_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin rest]
      rfl

  private theorem specCollectValue_eq_of_rec (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (fP : PolyPlaceExpr → Except String (List PolyPlaceExpr))
      (fVL : List PolyValueExpr → Except String (List PolyPlaceExpr))
      (fV : PolyValueExpr → Except String (List PolyPlaceExpr))
      (hP_local : ∀ n, fP (.Local n) = .ok [])
      (hP_global : ∀ g r t, fP (.Global g r t) = .ok [])
      (hP_deref : ∀ v t, fP (.Deref v t) = fV v)
      (hP_field : ∀ r f, fP (.Field r f) = fP r)
      (hP_down : ∀ r d t, fP (.Downcast r d t) = fP r)
      (hP_idx : ∀ r i, fP (.Index r i) = (do let ps1 ← fP r; let ps2 ← fV i; return ps1 ++ ps2))
      (hVL_nil : fVL [] = .ok [])
      (hVL_cons : ∀ v rest, fVL (v :: rest) = (do let ps1 ← fV v; let ps2 ← fVL rest; return ps1 ++ ps2))
      (hV_const : ∀ c t, fV (.Constant c t) = .ok [])
      (hV_size : ∀ t, fV (.SizeOf t) = .ok [])
      (hV_align : ∀ t, fV (.AlignOf t) = .ok [])
      (hV_tup : ∀ es t, fV (.Tuple es t) = fVL es)
      (hV_rep : ∀ v c t, fV (.Repeat v c t) = fV v)
      (hV_uni : ∀ i v t, fV (.Union i v t) = fV v)
      (hV_var : ∀ i j v t, fV (.Variant i j v t) = fV v)
      (hV_unop : ∀ op v, fV (.UnOp op v) = fV v)
      (hV_disc : ∀ p pt, fV (.GetDiscriminant p pt) = (do
        let inner ← fP p
        match pt with
        | some ptId =>
          let mPt ← resolvePolyTy? T bundle env ptId
          match mPt with
          | .Enum .. => return inner
          | _ => return inner ++ [p]
        | none => return inner))
      (hV_load : ∀ p, fV (.Load p) = fP p)
      (hV_addr : ∀ p t, fV (.AddrOf p t) = fP p)
      (hV_bin : ∀ op l r, fV (.BinOp op l r) = (do let ps1 ← fV l; let ps2 ← fV r; return ps1 ++ ps2))
      (v : PolyValueExpr) :
      fV v = specCollectValueNonEnumDiscPlaces? T bundle env v := by
    cases v with
    | Constant c t => exact hV_const c t
    | Tuple es t =>
      rw [hV_tup]
      exact specCollectValueList_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin es
    | Repeat w c t =>
      rw [hV_rep]
      exact specCollectValue_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin w
    | Union i w t =>
      rw [hV_uni]
      exact specCollectValue_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin w
    | Variant i j w t =>
      rw [hV_var]
      exact specCollectValue_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin w
    | GetDiscriminant p pt =>
      rw [hV_disc,
        specCollectPlace_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin p]
      rfl
    | Load p =>
      rw [hV_load]
      exact specCollectPlace_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin p
    | AddrOf p t =>
      rw [hV_addr]
      exact specCollectPlace_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin p
    | UnOp op w =>
      rw [hV_unop]
      exact specCollectValue_eq_of_rec T bundle env fP fVL fV
        hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
        hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin w
    | BinOp op l r =>
      rw [hV_bin,
        specCollectValue_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin l,
        specCollectValue_eq_of_rec T bundle env fP fVL fV
          hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
          hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin r]
      rfl
    | SizeOf t => exact hV_size t
    | AlignOf t => exact hV_align t
end

private theorem specCollectPlace_ok_of_rec {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    {fP : PolyPlaceExpr → Except String (List PolyPlaceExpr)}
    {fVL : List PolyValueExpr → Except String (List PolyPlaceExpr)}
    {fV : PolyValueExpr → Except String (List PolyPlaceExpr)}
    {p : PolyPlaceExpr} {dps : List PolyPlaceExpr} (h : fP p = .ok dps)
    (hP_local : ∀ n, fP (.Local n) = .ok [])
    (hP_global : ∀ g r t, fP (.Global g r t) = .ok [])
    (hP_deref : ∀ v t, fP (.Deref v t) = fV v)
    (hP_field : ∀ r f, fP (.Field r f) = fP r)
    (hP_down : ∀ r d t, fP (.Downcast r d t) = fP r)
    (hP_idx : ∀ r i, fP (.Index r i) = (do let ps1 ← fP r; let ps2 ← fV i; return ps1 ++ ps2))
    (hVL_nil : fVL [] = .ok [])
    (hVL_cons : ∀ v rest, fVL (v :: rest) = (do let ps1 ← fV v; let ps2 ← fVL rest; return ps1 ++ ps2))
    (hV_const : ∀ c t, fV (.Constant c t) = .ok [])
    (hV_size : ∀ t, fV (.SizeOf t) = .ok [])
    (hV_align : ∀ t, fV (.AlignOf t) = .ok [])
    (hV_tup : ∀ es t, fV (.Tuple es t) = fVL es)
    (hV_rep : ∀ v c t, fV (.Repeat v c t) = fV v)
    (hV_uni : ∀ i v t, fV (.Union i v t) = fV v)
    (hV_var : ∀ i j v t, fV (.Variant i j v t) = fV v)
    (hV_unop : ∀ op v, fV (.UnOp op v) = fV v)
    (hV_disc : ∀ p pt, fV (.GetDiscriminant p pt) = (do
      let inner ← fP p
      match pt with
      | some ptId =>
        let mPt ← resolvePolyTy? T bundle env ptId
        match mPt with
        | .Enum .. => return inner
        | _ => return inner ++ [p]
      | none => return inner))
    (hV_load : ∀ p, fV (.Load p) = fP p)
    (hV_addr : ∀ p t, fV (.AddrOf p t) = fP p)
    (hV_bin : ∀ op l r, fV (.BinOp op l r) = (do let ps1 ← fV l; let ps2 ← fV r; return ps1 ++ ps2)) :
    specCollectPlaceNonEnumDiscPlaces? T bundle env p = .ok dps := by
  rwa [← specCollectPlace_eq_of_rec T bundle env fP fVL fV
    hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
    hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin p]

private theorem specCollectStmt_ok_of_rec {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    {fS : PolyStatement → Except String (List PolyPlaceExpr)}
    {fP : PolyPlaceExpr → Except String (List PolyPlaceExpr)}
    {fVL : List PolyValueExpr → Except String (List PolyPlaceExpr)}
    {fV : PolyValueExpr → Except String (List PolyPlaceExpr)}
    {s : PolyStatement} {dps : List PolyPlaceExpr} (h : fS s = .ok dps)
    (hS_assign : ∀ dest src, fS (.Assign dest src) = (do let ps1 ← fP dest; let ps2 ← fV src; return ps1 ++ ps2))
    (hS_pm : ∀ p, fS (.PlaceMention p) = fP p)
    (hS_sd : ∀ p a v, fS (.SetDiscriminant p a v) = fP p)
    (hS_val : ∀ p f, fS (.Validate p f) = fP p)
    (hS_deinit : ∀ p, fS (.Deinit p) = fP p)
    (hS_live : ∀ l, fS (.StorageLive l) = .ok [])
    (hS_dead : ∀ l, fS (.StorageDead l) = .ok [])
    (hP_local : ∀ n, fP (.Local n) = .ok [])
    (hP_global : ∀ g r t, fP (.Global g r t) = .ok [])
    (hP_deref : ∀ v t, fP (.Deref v t) = fV v)
    (hP_field : ∀ r f, fP (.Field r f) = fP r)
    (hP_down : ∀ r d t, fP (.Downcast r d t) = fP r)
    (hP_idx : ∀ r i, fP (.Index r i) = (do let ps1 ← fP r; let ps2 ← fV i; return ps1 ++ ps2))
    (hVL_nil : fVL [] = .ok [])
    (hVL_cons : ∀ v rest, fVL (v :: rest) = (do let ps1 ← fV v; let ps2 ← fVL rest; return ps1 ++ ps2))
    (hV_const : ∀ c t, fV (.Constant c t) = .ok [])
    (hV_size : ∀ t, fV (.SizeOf t) = .ok [])
    (hV_align : ∀ t, fV (.AlignOf t) = .ok [])
    (hV_tup : ∀ es t, fV (.Tuple es t) = fVL es)
    (hV_rep : ∀ v c t, fV (.Repeat v c t) = fV v)
    (hV_uni : ∀ i v t, fV (.Union i v t) = fV v)
    (hV_var : ∀ i j v t, fV (.Variant i j v t) = fV v)
    (hV_unop : ∀ op v, fV (.UnOp op v) = fV v)
    (hV_disc : ∀ p pt, fV (.GetDiscriminant p pt) = (do
      let inner ← fP p
      match pt with
      | some ptId =>
        let mPt ← resolvePolyTy? T bundle env ptId
        match mPt with
        | .Enum .. => return inner
        | _ => return inner ++ [p]
      | none => return inner))
    (hV_load : ∀ p, fV (.Load p) = fP p)
    (hV_addr : ∀ p t, fV (.AddrOf p t) = fP p)
    (hV_bin : ∀ op l r, fV (.BinOp op l r) = (do let ps1 ← fV l; let ps2 ← fV r; return ps1 ++ ps2)) :
    specCollectStmtNonEnumDiscPlaces? T bundle env s = .ok dps := by
  have hP := fun p => specCollectPlace_eq_of_rec T bundle env fP fVL fV
    hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
    hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin p
  have hV := fun v => specCollectValue_eq_of_rec T bundle env fP fVL fV
    hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
    hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin v
  cases s with
  | Assign dest src => rw [hS_assign, hP dest, hV src] at h; exact h
  | PlaceMention p => rw [hS_pm, hP p] at h; exact h
  | SetDiscriminant p _ _ => rw [hS_sd, hP p] at h; exact h
  | Validate p _ => rw [hS_val, hP p] at h; exact h
  | Deinit p => rw [hS_deinit, hP p] at h; exact h
  | StorageLive _ => rw [hS_live] at h; exact h
  | StorageDead _ => rw [hS_dead] at h; exact h

private theorem specCollectTerm_ok_of_rec {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    {fT : PolyTerminator → Except String (List PolyPlaceExpr)}
    {fA : PolyArgumentExpr → Except String (List PolyPlaceExpr)}
    {fP : PolyPlaceExpr → Except String (List PolyPlaceExpr)}
    {fVL : List PolyValueExpr → Except String (List PolyPlaceExpr)}
    {fV : PolyValueExpr → Except String (List PolyPlaceExpr)}
    {term : PolyTerminator} {dps : List PolyPlaceExpr} (h : fT term = .ok dps)
    (hT_goto : ∀ b, fT (.Goto b) = .ok [])
    (hT_unreach : fT .Unreachable = .ok [])
    (hT_ret : fT .Return = .ok [])
    (hT_stop : ∀ b, fT (.StopUnwind b) = .ok [])
    (hT_res : fT .ResumeUnwind = .ok [])
    (hT_sw : ∀ v m d, fT (.Switch v m d) = fV v)
    (hT_su : ∀ v u, fT (.StartUnwind v u) = fV v)
    (hT_intr : ∀ op args ret nb, fT (.Intrinsic op args ret nb) = (do
      let ps1 ← fVL args; let ps2 ← fP ret; return ps1 ++ ps2))
    (hT_call : ∀ cal cc args ret nb uw, fT (.Call cal cc args ret nb uw) = (do
      let mut ps : List PolyPlaceExpr := []
      for a in args do ps := ps ++ (← fA a)
      let pr ← fP ret
      return ps ++ pr))
    (hT_ci : ∀ fn cc args ret nb uw, fT (.CallIndirect fn cc args ret nb uw) = (do
      let mut ps ← fV fn
      for a in args do ps := ps ++ (← fA a)
      let pr ← fP ret
      return ps ++ pr))
    (hT_drop : ∀ p ty cal nb uw pa ps deads, fT (.Drop p ty cal nb uw pa ps deads) = (do
      let ps1 ← fP p
      match ps with
      | some (base, _, _) => let ps2 ← fP base; return ps1 ++ ps2
      | none => return ps1))
    (hA_val : ∀ v, fA (.ByValue v) = fV v)
    (hA_pl : ∀ p, fA (.InPlace p) = fP p)
    (hP_local : ∀ n, fP (.Local n) = .ok [])
    (hP_global : ∀ g r t, fP (.Global g r t) = .ok [])
    (hP_deref : ∀ v t, fP (.Deref v t) = fV v)
    (hP_field : ∀ r f, fP (.Field r f) = fP r)
    (hP_down : ∀ r d t, fP (.Downcast r d t) = fP r)
    (hP_idx : ∀ r i, fP (.Index r i) = (do let ps1 ← fP r; let ps2 ← fV i; return ps1 ++ ps2))
    (hVL_nil : fVL [] = .ok [])
    (hVL_cons : ∀ v rest, fVL (v :: rest) = (do let ps1 ← fV v; let ps2 ← fVL rest; return ps1 ++ ps2))
    (hV_const : ∀ c t, fV (.Constant c t) = .ok [])
    (hV_size : ∀ t, fV (.SizeOf t) = .ok [])
    (hV_align : ∀ t, fV (.AlignOf t) = .ok [])
    (hV_tup : ∀ es t, fV (.Tuple es t) = fVL es)
    (hV_rep : ∀ v c t, fV (.Repeat v c t) = fV v)
    (hV_uni : ∀ i v t, fV (.Union i v t) = fV v)
    (hV_var : ∀ i j v t, fV (.Variant i j v t) = fV v)
    (hV_unop : ∀ op v, fV (.UnOp op v) = fV v)
    (hV_disc : ∀ p pt, fV (.GetDiscriminant p pt) = (do
      let inner ← fP p
      match pt with
      | some ptId =>
        let mPt ← resolvePolyTy? T bundle env ptId
        match mPt with
        | .Enum .. => return inner
        | _ => return inner ++ [p]
      | none => return inner))
    (hV_load : ∀ p, fV (.Load p) = fP p)
    (hV_addr : ∀ p t, fV (.AddrOf p t) = fP p)
    (hV_bin : ∀ op l r, fV (.BinOp op l r) = (do let ps1 ← fV l; let ps2 ← fV r; return ps1 ++ ps2)) :
    specCollectTermNonEnumDiscPlaces? T bundle env term = .ok dps := by
  have hP := fun p => specCollectPlace_eq_of_rec T bundle env fP fVL fV
    hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
    hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin p
  have hVL := fun vs => specCollectValueList_eq_of_rec T bundle env fP fVL fV
    hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
    hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin vs
  have hV := fun v => specCollectValue_eq_of_rec T bundle env fP fVL fV
    hP_local hP_global hP_deref hP_field hP_down hP_idx hVL_nil hVL_cons
    hV_const hV_size hV_align hV_tup hV_rep hV_uni hV_var hV_unop hV_disc hV_load hV_addr hV_bin v
  have hA : ∀ a, fA a = specCollectArgNonEnumDiscPlaces? T bundle env a := by
    intro a; cases a with | ByValue v => rw [hA_val, hV v]; rfl | InPlace p => rw [hA_pl, hP p]; rfl
  have hA_fun : fA = specCollectArgNonEnumDiscPlaces? T bundle env := funext hA
  cases term with
  | Goto _ => rw [hT_goto] at h; exact h
  | Unreachable => rw [hT_unreach] at h; exact h
  | Return => rw [hT_ret] at h; exact h
  | StopUnwind _ => rw [hT_stop] at h; exact h
  | ResumeUnwind => rw [hT_res] at h; exact h
  | Switch v _ _ => rw [hT_sw, hV v] at h; exact h
  | StartUnwind v _ => rw [hT_su, hV v] at h; exact h
  | Intrinsic _ args ret _ => rw [hT_intr, hVL args, hP ret] at h; exact h
  | Call _ _ args ret _ _ => rw [hT_call, hA_fun, hP ret] at h; exact h
  | CallIndirect fn _ args ret _ _ => rw [hT_ci, hV fn, hA_fun, hP ret] at h; exact h
  | Drop p ty cal nb uw pa ps deads =>
    have hP_fun : fP = specCollectPlaceNonEnumDiscPlaces? T bundle env := funext hP
    rw [hT_drop, hP_fun] at h; exact h

local macro "spec_collect_place_term" h:ident : term => `(
  specCollectPlace_ok_of_rec $h
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))

local macro "spec_collect_term_term" h:ident : term => `(
  specCollectTerm_ok_of_rec $h
    (fun _ => rfl) rfl rfl (fun _ => rfl) rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))

local macro "solve_spec_collect_place" h:ident : tactic => `(tactic| (
  exact spec_collect_place_term $h))

local macro "solve_spec_collect_stmt" h:ident : tactic => `(tactic| (
  exact specCollectStmt_ok_of_rec $h
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)))

local macro "solve_spec_collect_term" h:ident : tactic => `(tactic| (
  exact spec_collect_term_term $h))

/-- Lowering relation for a list of non-enum discriminant `PolyPlaceExpr`s emitted as
    `.PlaceMention` statements (`for dp in discPlaces do ...`). -/
inductive PromDiscPlacesRel (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localTrees : List (Nat × PointeeOnlyTree)) :
    MonoState → List PolyPlaceExpr → List Statement → MonoState → Prop where
  | nil (st : MonoState) :
      PromCacheKeysCoh st →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees st [] [] st
  | cons {st0 st1 st2 : MonoState} {dp : PolyPlaceExpr} {mDp : PlaceExpr}
      {dps : List PolyPlaceExpr} {ms : List Statement} :
      lowerPlace? T bundle env dp st0 promotedSubs {} localTrees = .ok (mDp, st1) →
      PromRawEmbedded st1 prog tbl →
      PromCacheKeysCoh st0 →
      PromCacheKeysCoh st1 →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees st1 dps ms st2 →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees st0 (dp :: dps) (.PlaceMention mDp :: ms) st2

/-- Statement lowering relation for `instantiatePolyFunction?` with `noRetagLocals = {}`:
    - `skip`: skips `StorageLive`/`StorageDead` on `promotedSubs` locals, or non-entry
      `Validate (.Local lid) false` only when `curLocals.get ⟨mkName lid⟩ = some lty` and
      `!tyNeedsValidate lty = true`.
    - `emit`: lowers `discPlaces` to `.PlaceMention`s and then lowers `s` via `lowerStmt?`.
    - `emitNonEnumDisc`: lowers `discPlaces` and `dest`, emitting constant `0`/`()` for non-Enum `GetDiscriminant`. -/
inductive PromStmtListRel (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (curLocals : SpecMap LocalName Ty)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localTrees : List (Nat × PointeeOnlyTree)) :
    MonoState → List PolyStatement → List Statement → MonoState → Prop where
  | nil (st : MonoState) :
      PromCacheKeysCoh st →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st [] [] st
  | skip {st st' : MonoState} {s : PolyStatement} {ps : List PolyStatement} {ms : List Statement} :
      (match s with
       | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc) = true
       | .Validate (.Local lid) false =>
         ∃ lty, curLocals.get ⟨mkName lid⟩ = some lty ∧ !tyNeedsValidate lty = true
       | _ => False) →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st ps ms st' →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st (s :: ps) ms st'
  | emit {st0 stMid st1 st2 : MonoState} {s : PolyStatement} {dps : List PolyPlaceExpr}
      {dpStmts : List Statement} {m : Statement}
      {ps : List PolyStatement} {ms : List Statement} :
      (match (generalizing := false) s with
       | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc) = false
       | .Validate (.Local lid) false =>
         ∀ lty, curLocals.get ⟨mkName lid⟩ = some lty → tyNeedsValidate lty = true
       | _ => True) →
      (match (generalizing := false) s with
       | .Assign dest (.GetDiscriminant _ (some ptId)) =>
         ∃ mPt mDest stDest, resolvePolyTy? T bundle env ptId = .ok mPt ∧
           lowerPlace? T bundle env dest stMid promotedSubs {} localTrees = .ok (mDest, stDest) ∧
           match mPt with
           | .Enum _ enumDiscTy _ _ _ =>
             match specPlaceExprTy? curLocals mDest with
             | some (.Int destIt) => (destIt != enumDiscTy) = false
             | _ => True
           | _ => False
       | _ => True) →
      specCollectStmtNonEnumDiscPlaces? T bundle env s = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees st0 dps dpStmts stMid →
      lowerStmt? T bundle env s stMid promotedSubs {} localTrees = .ok (m, st1) →
      PromRawEmbedded st1 prog tbl →
      PromCacheKeysCoh stMid →
      PromCacheKeysCoh st1 →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st1 ps ms st2 →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st0 (s :: ps) (dpStmts ++ m :: ms) st2
  | emitEnumDiscCast {st0 stMid st1 st2 st3 : MonoState} {dest place : PolyPlaceExpr}
      {ptId : PolyTyId} {variants : SpecMap Int Variant} {enumDiscTy : IntType}
      {discr : Discriminator} {sz : Size} {al : Align} {destIt : IntType}
      {dps : List PolyPlaceExpr} {dpStmts : List Statement}
      {mDest mPlace : PlaceExpr}
      {ps : List PolyStatement} {ms : List Statement} :
      resolvePolyTy? T bundle env ptId = .ok (.Enum variants enumDiscTy discr sz al) →
      specCollectStmtNonEnumDiscPlaces? T bundle env (.Assign dest (.GetDiscriminant place (some ptId))) = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees st0 dps dpStmts stMid →
      lowerPlace? T bundle env dest stMid promotedSubs {} localTrees = .ok (mDest, st1) →
      specPlaceExprTy? curLocals mDest = some (.Int destIt) →
      (destIt != enumDiscTy) = true →
      lowerPlace? T bundle env place st1 promotedSubs {} localTrees = .ok (mPlace, st2) →
      PromRawEmbedded st1 prog tbl →
      PromRawEmbedded st2 prog tbl →
      PromCacheKeysCoh stMid →
      PromCacheKeysCoh st1 →
      PromCacheKeysCoh st2 →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st2 ps ms st3 →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st0
        (.Assign dest (.GetDiscriminant place (some ptId)) :: ps)
        (dpStmts ++ .Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)) :: ms) st3
  | emitNonEnumDisc {st0 stMid st1 st2 : MonoState} {dest place : PolyPlaceExpr}
      {ptId : PolyTyId} {mPt : Ty} {dps : List PolyPlaceExpr} {dpStmts : List Statement}
      {mDest : PlaceExpr} {mVal : ValueExpr}
      {ps : List PolyStatement} {ms : List Statement} :
      resolvePolyTy? T bundle env ptId = .ok mPt →
      (match mPt with | .Enum .. => False | _ => True) →
      specCollectStmtNonEnumDiscPlaces? T bundle env (.Assign dest (.GetDiscriminant place (some ptId))) = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees st0 dps dpStmts stMid →
      lowerPlace? T bundle env dest stMid promotedSubs {} localTrees = .ok (mDest, st1) →
      mVal = (if specPlaceExprTy? curLocals mDest == some unitTy then .Tuple [] unitTy
              else .Constant (.Int 0) (.Int (match specPlaceExprTy? curLocals mDest with
                | some (.Int it) => it
                | _ => u8IntTy))) →
      PromRawEmbedded st1 prog tbl →
      PromCacheKeysCoh stMid →
      PromCacheKeysCoh st1 →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st1 ps ms st2 →
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees st0
        (.Assign dest (.GetDiscriminant place (some ptId)) :: ps) (dpStmts ++ .Assign mDest mVal :: ms) st2

/-- Relational specification of lowering one block's terminator in `instantiatePolyFunction?`
    (handling `.Drop` inline lowering, `.Call` noop-destruct elision, and `discPlaces` mentions). -/
inductive PromTermStep (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (effInStaticInit : Bool)
    (localTrees : List (Nat × PointeeOnlyTree)) (uwKindOf : Nat → BbKind → BbKind) :
    PolyTerminator → BbKind →
    SpecMap LocalName Ty → Nat → Nat → SpecMap BbName BasicBlock → MonoState →
    List Statement → Terminator →
    SpecMap LocalName Ty → Nat → Nat → SpecMap BbName BasicBlock → MonoState → Prop where
  | dropNoop {place : PolyPlaceExpr} {ty : PolyTyId} {callee : PolyCallee}
      {nextBlock : Nat} {unwindBlock : Option Nat} {packAlign? : Option Nat}
      {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
      {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
      {blks0 : SpecMap BbName BasicBlock} {s0 s1 s2 : MonoState}
      {resolvedCallee : ResolvedCallee} {dps : List PolyPlaceExpr} {dpStmts : List Statement}
      {mPlace : PlaceExpr} {tree : PointeeOnlyTree} :
      resolveCalleeFull? T bundle env callee = .ok resolvedCallee →
      dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok false →
      specCollectPlaceNonEnumDiscPlaces? T bundle env place = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s0 dps dpStmts s1 →
      lowerPlaceCore? T bundle env place s1 promotedSubs {} true localTrees = .ok (mPlace, tree, s2) →
      PromRawEmbedded s2 prog tbl →
      PromCacheKeysCoh s2 →
      PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads) blkKind
        loc0 nl0 nb0 blks0 s0
        (dpStmts ++ (.PlaceMention mPlace ::
          ((placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩)))
        (.Goto ⟨mkName nextBlock⟩)
        loc0 nl0 nb0 blks0 s2
  | dropCallNoStage {place : PolyPlaceExpr} {ty : PolyTyId} {callee : PolyCallee}
      {nextBlock : Nat} {unwindBlock : Option Nat} {packAlign? : Option Nat}
      {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
      {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
      {blks0 blks1 : SpecMap BbName BasicBlock} {s0 s1 s2 s3 : MonoState}
      {resolvedCallee : ResolvedCallee} {dps : List PolyPlaceExpr} {dpStmts : List Statement}
      {mk : PointerMetaKind} {mPlace : PlaceExpr} {tree : PointeeOnlyTree}
      {nb1 : Nat} {uwBb? : Option BbName} {mTerm : Terminator} :
      resolveCalleeFull? T bundle env callee = .ok resolvedCallee →
      dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok true →
      (packAlign? = none ∨ ∃ packN r sz al, packAlign? = some packN ∧
        resolvePoly? T bundle env ty true = .ok r ∧
        r.pointee.layout = .Sized sz al ∧ (al.bytes.toNat > packN) = false) →
      specCollectPlaceNonEnumDiscPlaces? T bundle env place = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s0 dps dpStmts s1 →
      resolveMetaKind? T bundle env ty = .ok mk →
      lowerPlaceCore? T bundle env place s1 promotedSubs {} true localTrees = .ok (mPlace, tree, s2) →
      PromRawEmbedded s2 prog tbl →
      PromCacheKeysCoh s2 →
      (let retLoc : LocalName := ⟨mkName nl0⟩
       let afterBb : BbName := ⟨mkName nb0⟩
       let placeDeadStmts := (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩
       let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
       let blksAfter := (blks0.insert afterBb { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind }).2
       ((unwindBlock = none ∧ uwBb? = none ∧ nb1 = nb0 + 1 ∧ blks1 = blksAfter) ∨
        (∃ u, unwindBlock = some u ∧ uwBb? = some ⟨mkName (nb0 + 1)⟩ ∧ nb1 = nb0 + 2 ∧
          blks1 = (blksAfter.insert ⟨mkName (nb0 + 1)⟩ { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwKindOf u blkKind }).2))) →
      lowerResolvedCall? T bundle resolvedCallee .Rust
        [.ByValue (.AddrOf mPlace (.Raw mk))] (.Local ⟨mkName nl0⟩)
        (some ⟨mkName nb0⟩) uwBb? s2 effInStaticInit [] [] none = .ok (mTerm, s3) →
      PromRawEmbedded s3 prog tbl →
      PromCacheKeysCoh s3 →
      PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads) blkKind
        loc0 nl0 nb0 blks0 s0
        (dpStmts ++ [.StorageLive ⟨mkName nl0⟩]) mTerm
        (loc0.insert ⟨mkName nl0⟩ unitTy).2 (nl0 + 1) nb1 blks1 s3
  | dropCallStage {place : PolyPlaceExpr} {ty : PolyTyId} {callee : PolyCallee}
      {nextBlock : Nat} {unwindBlock : Option Nat} {packN : Nat}
      {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
      {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
      {blks0 blks1 : SpecMap BbName BasicBlock} {s0 s1 s2 s3 : MonoState}
      {resolvedCallee : ResolvedCallee} {r : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
      {mTy : Ty} {sz' : Specr.Size} {al' : Specr.Align}
      {dps : List PolyPlaceExpr} {dpStmts : List Statement} {stageLoadExpr : ValueExpr}
      {nb1 : Nat} {uwBb? : Option BbName} {mTerm : Terminator} :
      resolveCalleeFull? T bundle env callee = .ok resolvedCallee →
      dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok true →
      resolvePoly? T bundle env ty true = .ok r →
      r.pointee.layout = .Sized sz al →
      (al.bytes.toNat > packN) = true →
      resolvePolyTy? T bundle env ty = .ok mTy →
      mTy.layout? T = some (.Sized sz' al') →
      specCollectPlaceNonEnumDiscPlaces? T bundle env
        (match packedSub? with | some (base, _, _) => base | none => place) = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s0 dps dpStmts s1 →
      ((∃ base fromIdx count mBase, packedSub? = some (base, fromIdx, count) ∧
          lowerPlace? T bundle env base s1 promotedSubs {} localTrees = .ok (mBase, s2) ∧
          stageLoadExpr = ValueExpr.Tuple ((List.range count).map fun i =>
            ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) (.Int (IntType.usizeTy T))))) mTy) ∨
       (∃ mPlace, packedSub? = none ∧
          lowerPlace? T bundle env place s1 promotedSubs {} localTrees = .ok (mPlace, s2) ∧
          stageLoadExpr = ValueExpr.Load mPlace)) →
      PromRawEmbedded s2 prog tbl →
      PromCacheKeysCoh s2 →
      (let retLoc : LocalName := ⟨mkName nl0⟩
       let tmpLoc : LocalName := ⟨mkName (nl0 + 1)⟩
       let afterBb : BbName := ⟨mkName nb0⟩
       let placeDeadStmts := (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩
       let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
       let blksAfter := (blks0.insert afterBb { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind }).2
       ((unwindBlock = none ∧ uwBb? = none ∧ nb1 = nb0 + 1 ∧ blks1 = blksAfter) ∨
        (∃ u, unwindBlock = some u ∧ uwBb? = some ⟨mkName (nb0 + 1)⟩ ∧ nb1 = nb0 + 2 ∧
          blks1 = (blksAfter.insert ⟨mkName (nb0 + 1)⟩ { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwKindOf u blkKind }).2))) →
      lowerResolvedCall? T bundle resolvedCallee .Rust
        [.ByValue (.AddrOf (.Local ⟨mkName (nl0 + 1)⟩)
          (.Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)))]
        (.Local ⟨mkName nl0⟩)
        (some ⟨mkName nb0⟩) uwBb? s2 effInStaticInit [] [] none = .ok (mTerm, s3) →
      PromRawEmbedded s3 prog tbl →
      PromCacheKeysCoh s3 →
      PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        (.Drop place ty callee nextBlock unwindBlock (some packN) packedSub? placeDeads) blkKind
        loc0 nl0 nb0 blks0 s0
        (dpStmts ++ [.StorageLive ⟨mkName (nl0 + 1)⟩, .Assign (.Local ⟨mkName (nl0 + 1)⟩) stageLoadExpr] ++
          (if tyNeedsValidate mTy then [.Validate (.Local ⟨mkName (nl0 + 1)⟩) false] else []) ++
          [.StorageLive ⟨mkName nl0⟩])
        mTerm
        ((loc0.insert ⟨mkName nl0⟩ unitTy).2.insert ⟨mkName (nl0 + 1)⟩ mTy).2 (nl0 + 2) nb1 blks1 s3
  | callElideSome {callee : PolyCallee} {cc : CallingConvention}
      {args : List PolyArgumentExpr} {ret : PolyPlaceExpr} {nextOpt unwindOpt : Option Nat}
      {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
      {blks0 : SpecMap BbName BasicBlock} {s0 s1 s2 s3 s4 : MonoState}
      {p : PolyPlaceExpr} {dps retDps : List PolyPlaceExpr}
      {dpStmts retDpStmts retAssignStmts : List Statement}
      {mP mRet : PlaceExpr} {tree : PointeeOnlyTree} :
      resolveCalleeFull? T bundle env callee = .ok .noopDestruct →
      (∃ pt, args = [.ByValue (.AddrOf p pt)]) →
      specCollectPlaceNonEnumDiscPlaces? T bundle env p = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s0 dps dpStmts s1 →
      lowerPlaceCore? T bundle env p s1 promotedSubs {} true localTrees = .ok (mP, tree, s2) →
      PromRawEmbedded s2 prog tbl →
      PromCacheKeysCoh s2 →
      specCollectPlaceNonEnumDiscPlaces? T bundle env ret = .ok retDps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s2 retDps retDpStmts s3 →
      lowerPlace? T bundle env ret s3 promotedSubs {} localTrees = .ok (mRet, s4) →
      retAssignStmts = (if specPlaceExprTy? loc0 mRet == some unitTy then [.Assign mRet (.Tuple [] unitTy)] else []) →
      PromRawEmbedded s4 prog tbl →
      PromCacheKeysCoh s4 →
      PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        (.Call callee cc args ret nextOpt unwindOpt) blkKind
        loc0 nl0 nb0 blks0 s0
        (dpStmts ++ [.PlaceMention mP] ++ retDpStmts ++ retAssignStmts)
        (match (generalizing := false) nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
        loc0 nl0 nb0 blks0 s4
  | callElideNone {callee : PolyCallee} {cc : CallingConvention}
      {args : List PolyArgumentExpr} {ret : PolyPlaceExpr} {nextOpt unwindOpt : Option Nat}
      {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
      {blks0 : SpecMap BbName BasicBlock} {s0 s1 s2 : MonoState}
      {retDps : List PolyPlaceExpr} {retDpStmts retAssignStmts : List Statement}
      {mRet : PlaceExpr} :
      resolveCalleeFull? T bundle env callee = .ok .noopDestruct →
      (¬∃ p pt, args = [.ByValue (.AddrOf p pt)]) →
      specCollectPlaceNonEnumDiscPlaces? T bundle env ret = .ok retDps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s0 retDps retDpStmts s1 →
      lowerPlace? T bundle env ret s1 promotedSubs {} localTrees = .ok (mRet, s2) →
      retAssignStmts = (if specPlaceExprTy? loc0 mRet == some unitTy then [.Assign mRet (.Tuple [] unitTy)] else []) →
      PromRawEmbedded s2 prog tbl →
      PromCacheKeysCoh s2 →
      PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        (.Call callee cc args ret nextOpt unwindOpt) blkKind
        loc0 nl0 nb0 blks0 s0
        (retDpStmts ++ retAssignStmts)
        (match (generalizing := false) nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
        loc0 nl0 nb0 blks0 s2
  | other {term : PolyTerminator} {blkKind : BbKind}
      {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
      {blks0 : SpecMap BbName BasicBlock} {s0 s1 s2 : MonoState}
      {dps : List PolyPlaceExpr} {dpStmts : List Statement} {mTerm : Terminator} :
      (match (generalizing := false) term with
       | .Drop .. => False
       | .Call callee _ _ _ _ _ =>
         ∃ rc, resolveCalleeFull? T bundle env callee = .ok rc ∧
           rc ≠ .noopDestruct
       | _ => True) →
      specCollectTermNonEnumDiscPlaces? T bundle env term = .ok dps →
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees s0 dps dpStmts s1 →
      lowerTerm? T bundle env term s1 promotedSubs effInStaticInit {} [] none localTrees = .ok (mTerm, s2) →
      PromRawEmbedded s2 prog tbl →
      PromCacheKeysCoh s2 →
      PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        term blkKind loc0 nl0 nb0 blks0 s0 dpStmts mTerm loc0 nl0 nb0 blks0 s2

/-- Lowered basic block specification for a single `(bid, pbb)` step under `promotedSubs`,
    `effInStaticInit`, and `localTrees`, threading `localsMap`, `nextLid`, `nextBid`, `blocksMap`,
    `PromRawEmbedded`, and `PromCacheKeysCoh`. -/
structure PromBlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (effInStaticInit : Bool)
    (localTrees : List (Nat × PointeeOnlyTree)) (uwKindOf : Nat → BbKind → BbKind)
    (bid : Nat) (pbb : PolyBasicBlock)
    (loc0 : SpecMap LocalName Ty) (nl0 nb0 : Nat) (blks0 : SpecMap BbName BasicBlock)
    (loc1 : SpecMap LocalName Ty) (nl1 nb1 : Nat) (blks1 : SpecMap BbName BasicBlock) : Prop where
  block_ok : ∃ s0 s1 s2 stmtPrefix termStmts mTerm blksMid,
    PromRawEmbedded s0 prog tbl ∧
    PromCacheKeysCoh s0 ∧
    PromStmtListRel T bundle prog tbl env loc0 promotedSubs localTrees
      s0 pbb.statements stmtPrefix s1 ∧
    PromRawEmbedded s1 prog tbl ∧
    PromCacheKeysCoh s1 ∧
    PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
      pbb.terminator pbb.kind loc0 nl0 nb0 blks0 s1 termStmts mTerm loc1 nl1 nb1 blksMid s2 ∧
    PromRawEmbedded s2 prog tbl ∧
    PromCacheKeysCoh s2 ∧
    blks1 = (blksMid.insert ⟨mkName bid⟩ {
      statements := stmtPrefix ++ termStmts
      terminator := mTerm
      kind := pbb.kind
    }).2

/-- Lowered block-list soundness threading `(localsMap, nextLid, nextBid, blocksMap)` across `blocks`. -/
inductive PromBlocksWf (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (effInStaticInit : Bool)
    (localTrees : List (Nat × PointeeOnlyTree)) (uwKindOf : Nat → BbKind → BbKind) :
    List (Nat × PolyBasicBlock) →
    SpecMap LocalName Ty → Nat → Nat → SpecMap BbName BasicBlock →
    SpecMap LocalName Ty → Nat → Nat → SpecMap BbName BasicBlock → Prop where
  | nil (localsMap : SpecMap LocalName Ty) (nextLid nextBid : Nat) (blks : SpecMap BbName BasicBlock) :
      PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        [] localsMap nextLid nextBid blks localsMap nextLid nextBid blks
  | cons {bid : Nat} {pbb : PolyBasicBlock} {rest : List (Nat × PolyBasicBlock)}
      {loc0 loc1 loc2 : SpecMap LocalName Ty} {nl0 nl1 nl2 nb0 nb1 nb2 : Nat}
      {blks0 blks1 blks2 : SpecMap BbName BasicBlock} :
      PromBlockInst T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        bid pbb loc0 nl0 nb0 blks0 loc1 nl1 nb1 blks1 →
      PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        rest loc1 nl1 nb1 blks1 loc2 nl2 nb2 blks2 →
      PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
        ((bid, pbb) :: rest) loc0 nl0 nb0 blks0 loc2 nl2 nb2 blks2

/-- Lock-free + `STATIC_INIT_LOCK` outer header blocks `0..8` for `ConstOrPromoted` functions
    (`inStaticInit = false`). -/
def constOuterHeaderBlks (pf : PolyFunction) (retTy : Ty)
    (retBufName flagName lockName : GlobalName) (innerFnName : FnName)
    (preStartBb postStartBb : BbName) : List (BbName × BasicBlock) :=
  let retLocal : LocalName := ⟨mkName pf.ret⟩
  let flagTmpLoc : LocalName := ⟨mkName (pf.ret + 1)⟩
  let unitTmpLoc : LocalName := ⟨mkName (pf.ret + 2)⟩
  let rawPtrTy : Ty := .Ptr (.Raw .None)
  let retBufPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
  let flagPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
  let lockPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
  let retBufLoad : ValueExpr := .Load (.Deref retBufPtrExpr retTy)
  let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
  let fastRetBb : BbName := ⟨mkName 4⟩
  let slowRetBb : BbName := ⟨mkName 5⟩
  let constChkBb : BbName := ⟨mkName 6⟩
  let constSwBb : BbName := ⟨mkName 7⟩
  let constCallBb : BbName := ⟨mkName 8⟩
  [ (⟨mkName 0⟩, {
      statements := [.StorageLive flagTmpLoc]
      terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some ⟨mkName 1⟩)
      kind := .Regular
    }),
    (⟨mkName 1⟩, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
      kind := .Regular
    }),
    (⟨mkName 2⟩, {
      statements := []
      terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1]
        (.Local flagTmpLoc) (some ⟨mkName 3⟩)
      kind := .Regular
    }),
    (⟨mkName 3⟩, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 preStartBb).2) ⟨mkName 2⟩
      kind := .Regular
    }),
    (fastRetBb, {
      statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) retBufLoad]
      terminator := .Return
      kind := .Regular
    }),
    (slowRetBb, {
      statements := [.StorageDead unitTmpLoc, .Assign (.Local retLocal) retBufLoad]
      terminator := .Return
      kind := .Regular
    }),
    (constChkBb, {
      statements := []
      terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some constSwBb)
      kind := .Regular
    }),
    (constSwBb, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 constCallBb).2) postStartBb
      kind := .Regular
    }),
    (constCallBb, {
      statements := []
      terminator := .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr))
        pf.callingConvention [] (.Local retLocal) (some postStartBb) none
      kind := .Regular
    }) ]

/-- Six cache-check / store-ret / publish blocks appended to `ConstOrPromoted` inner
    initializers (`inStaticInit = true`), parameterized by post-loop `(nextLid, nextBid)`. -/
def constInnerExtraBlks (pf : PolyFunction) (retTy : Ty) (retBufName flagName : GlobalName)
    (nextLid nextBid : Nat) : List (BbName × BasicBlock) :=
  let retLocal : LocalName := ⟨mkName pf.ret⟩
  let flagTmpLoc : LocalName := ⟨mkName nextLid⟩
  let unitTmpLoc : LocalName := ⟨mkName (nextLid + 1)⟩
  let entryBb : BbName := ⟨mkName nextBid⟩
  let checkBb : BbName := ⟨mkName (nextBid + 1)⟩
  let goBb : BbName := ⟨mkName (nextBid + 2)⟩
  let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
  let doneRetBb : BbName := ⟨mkName (nextBid + 4)⟩
  let cachedBb : BbName := ⟨mkName (nextBid + 5)⟩
  let rawPtrTy : Ty := .Ptr (.Raw .None)
  let retBufPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
  let flagPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
  let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
  let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
  [ (entryBb, {
      statements := [.StorageLive flagTmpLoc]
      terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some checkBb)
      kind := .Regular
    }),
    (checkBb, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 goBb).2) cachedBb
      kind := .Regular
    }),
    (goBb, {
      statements := [.StorageDead flagTmpLoc]
      terminator := .Goto ⟨mkName pf.start⟩
      kind := .Regular
    }),
    (storeRetBb, {
      statements := [.Assign retBufPlace (.Load (.Local retLocal)), .StorageLive unitTmpLoc]
      terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local unitTmpLoc) (some doneRetBb)
      kind := .Regular
    }),
    (doneRetBb, {
      statements := [.StorageDead unitTmpLoc]
      terminator := .Return
      kind := .Regular
    }),
    (cachedBb, {
      statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load retBufPlace)]
      terminator := .Return
      kind := .Regular
    }) ]

/-- Provenance of a `StaticInitEntry` allocated or looked up by `ensureStaticInitEntry?`
    during `ConstOrPromoted` outer wrapper generation. -/
structure StaticInitEntryWf (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (st0 st1 : MonoState) (e : StaticInitEntry)
    (allowedCyclicGids : List Nat) : Prop where
  static_decl : ∃ (g : PolyGlobalDecl) (initFid : Nat) (initEnv : MonoEnv) (initPf : PolyFunction)
      (sz : Specr.Size) (al : Specr.Align) (cyclicGids : List Nat),
    bundle.globals.find? (·.id == e.gid) = some g ∧
    g.isStatic = true ∧
    g.isThreadLocal = false ∧
    g.initFun? = some initFid ∧
    findFun? bundle initFid = .ok initPf ∧
    initPf.args = [] ∧
    g.initTypeArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true) =
      .ok initEnv.tyArgs ∧
    g.initConstArgs.mapM (resolveConstInt? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) =
      .ok initEnv.constArgs ∧
    resolveTraitRefsWithParents? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.initTraitRefs =
      .ok (initEnv.traitArgs, initEnv.traitArgParents) ∧
    (∃ initRetPoly,
      initPf.locals.find? (·.1 == initPf.ret) = some (initPf.ret, initRetPoly) ∧
      resolvePolyTy? T bundle initEnv initRetPoly = .ok e.gTy) ∧
    e.initCc = initPf.callingConvention ∧
    resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok e.gTy ∧
    e.gTy.layout? T = some (.Sized sz al) ∧
    tbl.staticInitData e.gid = some (e.bufName, e.flagName) ∧
    (e.gid, e.bufName, e.flagName) ∈ st1.staticInitData ∧
    (∀ cg ∈ cyclicGids, cg ∈ allowedCyclicGids) ∧
    (let ik : MonoKey := ⟨initFid, initEnv, true, cyclicGids, []⟩
     tbl.fnOfKey ik = some e.initFnName ∧
     ∃ preSt : MonoState, MonoState.RawSub st0 preSt ∧
       e.initFnName = (internInst preSt ik).1 ∧ MonoState.RawSub (internInst preSt ik).2 st1) ∧
    (e.bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ st1.promotedGlobals ∧
    (e.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals ∧
    prog.globals.get e.bufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al } ∧
    prog.globals.get e.flagName = some { bytes := [some 0], relocations := [], align := Align.ONE }

/-- Full relational specification of functions covered by `FunInst.promoted`:
    - `regularPromoted`: `pf.constInitKind = .None`, `pf.promotedLocals ≠ []`, lowered body directly.
    - `staticInit`: `pf.constInitKind = .StaticInit`, allocated `promotedGlobals` buffers + lowered body.
    - `constOrPromotedOuter`: `pf.constInitKind = .ConstOrPromoted` with `inStaticInit = false`,
      lock-free wrapper calling `innerFnName`, with exact `appendStaticInitChain`/`appendPublishAndUnlock`
      blocks whose IDs satisfy `9 ≤ id < nextId3` (disjoint from header blocks `0..8`), and `PromPolyLocalsWf`.
    - `constOrPromotedInner`: `pf.constInitKind = .ConstOrPromoted` with `inStaticInit = true`,
      allocated `promotedGlobals` buffers + `.Return`-rewritten body + cache wrapper, with
      unconditional `lockName`/`flagName` `prog.globals.get` invariants, `retBufName` guarded
      by `nextLid < UInt32.size →`, and pairwise cache-global disjointness. -/
inductive PromotedFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) : Prop where
  | regularPromoted (st1 : MonoState) (effInStaticInit : Bool)
      (localTrees : List (Nat × PointeeOnlyTree)) (baseLocals : SpecMap LocalName Ty)
      (nextLid nextBid : Nat) :
      pf.constInitKind = .None →
      pf.promotedLocals ≠ [] →
      MonoTables.Embedded st1 prog tbl →
      PromGlobalsBounded (bundleBasePromId bundle) st1 →
      st1.nextPromotedGlobalId < UInt32.size →
      fn.args = pf.args.map (fun id => ⟨mkName id⟩) →
      fn.ret = ⟨mkName pf.ret⟩ →
      fn.start = ⟨mkName pf.start⟩ →
      fn.calling_convention = pf.callingConvention →
      fn.implicit_writes = pf.implicitWrites →
      PromPolyLocalsWf T bundle env pf baseLocals →
      PromPolyLocalTreesWf T bundle env pf localTrees →
      PromBlocksWf T bundle prog tbl env [] effInStaticInit localTrees (specUwKindOf pf.blocks) pf.blocks
        baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
        (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
        fn.locals nextLid nextBid fn.blocks →
      PromotedFunInst T bundle prog tbl pf env fn
  | staticInit (st1 : MonoState) (promotedSubs : List (Nat × GlobalName × Ty))
      (localTrees : List (Nat × PointeeOnlyTree)) (baseLocals : SpecMap LocalName Ty)
      (nextLid nextBid : Nat) :
      pf.constInitKind = .StaticInit →
      MonoTables.Embedded st1 prog tbl →
      PromGlobalsBounded (bundleBasePromId bundle) st1 →
      st1.nextPromotedGlobalId < UInt32.size →
      fn.args = pf.args.map (fun id => ⟨mkName id⟩) →
      fn.ret = ⟨mkName pf.ret⟩ →
      fn.start = ⟨mkName pf.start⟩ →
      fn.calling_convention = pf.callingConvention →
      fn.implicit_writes = pf.implicitWrites →
      PromPolyLocalsWf T bundle env pf baseLocals →
      PromPolyLocalTreesWf T bundle env pf localTrees →
      PromotedSubsWf T bundle prog env pf st1 promotedSubs →
      (∀ gName ∈ promotedSubs.map (·.2.1),
        (∀ ln, st1.staticInitLockGlobal? = some ln → gName ≠ ln) ∧
        (∀ gid bn fn, (gid, bn, fn) ∈ st1.staticInitData → gName ≠ bn ∧ gName ≠ fn) ∧
        (∀ fid env' rbn fn, ((fid, env'), rbn, fn) ∈ st1.constInitCaches → gName ≠ rbn ∧ gName ≠ fn)) →
      PromBlocksWf T bundle prog tbl env promotedSubs true localTrees (specUwKindOf pf.blocks) pf.blocks
        baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
        (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
        fn.locals nextLid nextBid fn.blocks →
      PromotedFunInst T bundle prog tbl pf env fn
  | constOrPromotedOuter (st0 st1 : MonoState) (baseLocals : SpecMap LocalName Ty) (retTy : Ty)
      (retBufName flagName lockName : GlobalName) (innerFnName : FnName)
      (innerCyclicGids : List Nat)
      (preEntries postEntries : List StaticInitEntry)
      (preStartBb postStartBb pubStartBb : BbName)
      (preBlks postBlks pubBlks : List (BbName × BasicBlock))
      (nextId1 nextId2 nextId3 : Nat)
      (extraBlks : List (BbName × BasicBlock)) :
      pf.constInitKind = .ConstOrPromoted →
      MonoTables.Embedded st1 prog tbl →
      PromGlobalsBounded (bundleBasePromId bundle) st1 →
      st1.nextPromotedGlobalId < UInt32.size →
      pf.args = [] →
      fn.args = [] →
      fn.ret = ⟨mkName pf.ret⟩ →
      fn.start = ⟨mkName 0⟩ →
      fn.calling_convention = pf.callingConvention →
      fn.implicit_writes = pf.implicitWrites →
      PromPolyLocalsWf T bundle env pf baseLocals →
      baseLocals.get ⟨mkName pf.ret⟩ = some retTy →
      (∃ env', (env' == env) = true ∧ ((pf.id, env'), retBufName, flagName) ∈ st1.constInitCaches) →
      tbl.constInitCache pf.id env = some (retBufName, flagName) →
      st1.staticInitLockGlobal? = some lockName →
      tbl.staticInitLock = some lockName →
      (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals →
      prog.globals.get lockName = some { bytes := [some 0], relocations := [], align := Align.ONE } →
      (∃ sz al, retTy.layout? T = some (.Sized sz al) ∧
        (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals ∧
        (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st1.promotedGlobals ∧
        prog.globals.get flagName = some { bytes := [some 0], relocations := [], align := Align.ONE } ∧
        prog.globals.get retBufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) →
      (preEntries.map (·.gid) ++ postEntries.map (·.gid)).Nodup →
      (lockName :: retBufName :: flagName :: (preEntries ++ postEntries).flatMap (fun e => [e.bufName, e.flagName])).Nodup →
      (∀ e ∈ preEntries ++ postEntries,
        StaticInitEntryWf T bundle prog tbl st0 st1 e ((preEntries ++ postEntries).map (·.gid))) →
      (∀ gid ∈ innerCyclicGids, gid ∈ postEntries.map (·.gid)) →
      preEntries.length + postEntries.length ≤ bundle.globals.size →
      (9 + 4 * bundle.globals.size + 2 < UInt32.size → nextId3 < UInt32.size) →
      (pubStartBb, pubBlks, nextId1) = appendPublishAndUnlock
        ((preEntries ++ postEntries).map (·.flagName) ++ [flagName]) lockName
        ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩ →
      (postStartBb, postBlks, nextId2) = appendStaticInitChain
        postEntries ⟨mkName (pf.ret + 1)⟩ nextId1 pubStartBb →
      (preStartBb, preBlks, nextId3) = appendStaticInitChain
        preEntries ⟨mkName (pf.ret + 1)⟩ nextId2 ⟨mkName 6⟩ →
      nextId3 = 9 + 4 * (preEntries.length + postEntries.length) + 2 →
      extraBlks = preBlks ++ postBlks ++ pubBlks →
      (∀ p ∈ extraBlks, ∃ id, 9 ≤ id ∧ id < nextId3 ∧ p.1 = ⟨mkName id⟩) →
      (let ik : MonoKey := ⟨pf.id, env, true, innerCyclicGids, []⟩
       tbl.fnOfKey ik = some innerFnName ∧
       ∃ preSt : MonoState, MonoState.RawSub st0 preSt ∧
         innerFnName = (internInst preSt ik).1 ∧ st1 = (internInst preSt ik).2) →
      fn.locals = (((SpecMap.empty.insert ⟨mkName pf.ret⟩ retTy).2.insert
        ⟨mkName (pf.ret + 1)⟩ (.Int u8IntTy)).2.insert ⟨mkName (pf.ret + 2)⟩ unitTy).2 →
      fn.blocks = (constOuterHeaderBlks pf retTy retBufName flagName lockName innerFnName preStartBb postStartBb ++
        extraBlks).foldl (fun acc p => (acc.insert p.1 p.2).2) SpecMap.empty →
      PromotedFunInst T bundle prog tbl pf env fn
  | constOrPromotedInner (st1 : MonoState) (promotedSubs : List (Nat × GlobalName × Ty))
      (localTrees : List (Nat × PointeeOnlyTree))
      (baseLocals postLocals : SpecMap LocalName Ty) (baseBlocks : SpecMap BbName BasicBlock)
      (retTy : Ty) (retBufName flagName lockName : GlobalName) (nextLid nextBid : Nat) :
      pf.constInitKind = .ConstOrPromoted →
      MonoTables.Embedded st1 prog tbl →
      PromGlobalsBounded (bundleBasePromId bundle) st1 →
      st1.nextPromotedGlobalId < UInt32.size →
      pf.args = [] →
      fn.args = [] →
      fn.ret = ⟨mkName pf.ret⟩ →
      1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) ≤ nextLid →
      1 + pf.blocks.foldl (fun m p => max m p.1) pf.start ≤ nextBid →
      fn.start = ⟨mkName nextBid⟩ →
      fn.calling_convention = pf.callingConvention →
      fn.implicit_writes = pf.implicitWrites →
      PromPolyLocalsWf T bundle env pf baseLocals →
      PromPolyLocalTreesWf T bundle env pf localTrees →
      postLocals.get ⟨mkName pf.ret⟩ = some retTy →
      (nextLid < UInt32.size → baseLocals.get ⟨mkName pf.ret⟩ = some retTy) →
      fn.locals = ((postLocals.insert ⟨mkName nextLid⟩ (.Int u8IntTy)).2.insert
        ⟨mkName (nextLid + 1)⟩ unitTy).2 →
      PromotedSubsWf T bundle prog env pf st1 promotedSubs →
      (∀ gName ∈ promotedSubs.map (·.2.1), gName ≠ retBufName ∧ gName ≠ flagName ∧ gName ≠ lockName) →
      (∀ gName ∈ promotedSubs.map (·.2.1),
        (∀ ln, st1.staticInitLockGlobal? = some ln → gName ≠ ln) ∧
        (∀ gid bn fn, (gid, bn, fn) ∈ st1.staticInitData → gName ≠ bn ∧ gName ≠ fn) ∧
        (∀ fid env' rbn fn, ((fid, env'), rbn, fn) ∈ st1.constInitCaches → gName ≠ rbn ∧ gName ≠ fn)) →
      (lockName ≠ retBufName ∧ lockName ≠ flagName ∧ retBufName ≠ flagName) →
      (baseBlocks.entries.map Prod.fst).Nodup →
      PromBlocksWf T bundle prog tbl env promotedSubs true localTrees (specUwKindOf pf.blocks) pf.blocks
        baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
        (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
        postLocals nextLid nextBid baseBlocks →
      st1.staticInitLockGlobal? = some lockName →
      tbl.staticInitLock = some lockName →
      (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals →
      prog.globals.get lockName = some { bytes := [some 0], relocations := [], align := Align.ONE } →
      (∃ env', (env' == env) = true ∧ ((pf.id, env'), retBufName, flagName) ∈ st1.constInitCaches) →
      tbl.constInitCache pf.id env = some (retBufName, flagName) →
      (∃ sz al, retTy.layout? T = some (.Sized sz al) ∧
        (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals ∧
        prog.globals.get flagName = some { bytes := [some 0], relocations := [], align := Align.ONE } ∧
        (nextLid < UInt32.size →
          (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st1.promotedGlobals ∧
          prog.globals.get retBufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al })) →
      (let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
       let blocksRewritten := baseBlocks.entries.foldl (fun acc (bn, b) =>
         let b' := match b.terminator with
           | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
           | _ => b
         (acc.insert bn b').2) SpecMap.empty
       fn.blocks = (constInnerExtraBlks pf retTy retBufName flagName nextLid nextBid).foldl
         (fun acc p => (acc.insert p.1 p.2).2) blocksRewritten) →
      PromotedFunInst T bundle prog tbl pf env fn

private theorem equivBEq_nat_monoEnv : EquivBEq (Nat × MonoEnv) :=
  { symm := fun {a b} h => by
      change (b.1 == a.1 && b.2 == a.2) = true
      change (a.1 == b.1 && a.2 == b.2) = true at h
      rw [Bool.and_eq_true] at h ⊢
      exact ⟨BEq.symm h.1, BEq.symm h.2⟩
    trans := fun {a b c} h1 h2 => by
      change (a.1 == c.1 && a.2 == c.2) = true
      change (a.1 == b.1 && a.2 == b.2) = true at h1
      change (b.1 == c.1 && b.2 == c.2) = true at h2
      rw [Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨BEq.trans h1.1 h2.1, BEq.trans h1.2 h2.2⟩ }

private theorem ensureConstInitCache?_spec {T : Type} [Target T] (pfun : PolyFunction)
    (key : MonoKey) (retTy : Ty) (st st' : MonoState)
    (retBufName flagName lockName : GlobalName)
    (h : ensureConstInitCache? T pfun key retTy st = .ok (retBufName, flagName, lockName, st')) :
    pfun.args = [] ∧
    (∃ env', (env' == key.env) = true ∧ ((key.funId, env'), retBufName, flagName) ∈ st'.constInitCaches) ∧
    (st.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false) →
      st'.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false)) ∧
    st'.staticInitLockGlobal? = some lockName ∧
    (st.staticInitLockGlobal? = some lockName ∨
      (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st'.promotedGlobals) ∧
    (∀ lo hi0, CachePromGapInv lo hi0 st → st'.nextPromotedGlobalId < UInt32.size → CachePromGapInv lo hi0 st') ∧
    MonoState.RawSub st st' ∧
    st'.staticInitData = st.staticInitData ∧
    st'.assigned = st.assigned ∧
    st'.assignedByFun = st.assignedByFun ∧
    ∃ sz al, retTy.layout? T = some (.Sized sz al) ∧
      ((∃ env', (env' == key.env) = true ∧
          st.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) = some ((key.funId, env'), retBufName, flagName) ∧
          st' = (ensureStaticInitLock st).2) ∨
        (st.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) = none ∧
         retBufName = ⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩ ∧
         flagName = ⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩ ∧
         st.nextPromotedGlobalId ≤ (ensureStaticInitLock st).2.nextPromotedGlobalId ∧
         st'.staticInitLockGlobal? = (ensureStaticInitLock st).2.staticInitLockGlobal? ∧
         st'.constInitCaches = ((key.funId, key.env), retBufName, flagName) :: (ensureStaticInitLock st).2.constInitCaches ∧
         (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st'.promotedGlobals ∧
         (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st'.promotedGlobals ∧
         st'.nextPromotedGlobalId = (ensureStaticInitLock st).2.nextPromotedGlobalId + 2)) := by
  letI := equivBEq_nat_monoEnv
  have hraw := ensureConstInitCache?_rawSub T pfun key retTy st st' retBufName flagName lockName h
  unfold ensureConstInitCache? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  rename_i hempty
  have hargsNil : pfun.args = [] := by
    cases hpa : pfun.args with
    | nil => rfl
    | cons _ _ => simp [hpa] at hempty
  split at h <;> try (cases h; done)
  rename_i sz al hlay
  have hlockMem : (ensureStaticInitLock st).2.staticInitLockGlobal? = some (ensureStaticInitLock st).1 := by
    unfold MiniRust.Poly.ensureStaticInitLock; dsimp only
    split
    · rename_i lockNm hfind; exact hfind
    · rfl
  have hlockOrigOrProm : st.staticInitLockGlobal? = some (ensureStaticInitLock st).1 ∨
      ((ensureStaticInitLock st).1, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈
        (ensureStaticInitLock st).2.promotedGlobals := by
    unfold MiniRust.Poly.ensureStaticInitLock; dsimp only
    split
    · rename_i lockNm hfind; exact Or.inl hfind
    · exact Or.inr (List.mem_cons_self ..)
  have hlockNextLe : st.nextPromotedGlobalId ≤ (ensureStaticInitLock st).2.nextPromotedGlobalId := by
    unfold MiniRust.Poly.ensureStaticInitLock; dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  have hlockAssEq : (ensureStaticInitLock st).2.assigned = st.assigned ∧
      (ensureStaticInitLock st).2.assignedByFun = st.assignedByFun := by
    unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split <;> exact ⟨rfl, rfl⟩
  have hcCachesEq : (ensureStaticInitLock st).2.constInitCaches = st.constInitCaches := by
    unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split <;> rfl
  have hsiDataEq : (ensureStaticInitLock st).2.staticInitData = st.staticInitData := by
    unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split <;> rfl
  have hsiLockSL : (ensureStaticInitLock st).2.staticInitLockGlobal? = some (ensureStaticInitLock st).1 := hlockMem
  have hfinish : ∀
      (h0 : (match (ensureStaticInitLock st).2.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) with
        | some (_, rbn, fn) =>
          (Except.ok (rbn, fn, (ensureStaticInitLock st).1, (ensureStaticInitLock st).2) : Except String _)
        | none =>
          let retBufId := (ensureStaticInitLock st).2.nextPromotedGlobalId
          let flagId := retBufId + 1
          let rbn : GlobalName := ⟨mkName retBufId⟩
          let fn : GlobalName := ⟨mkName flagId⟩
          let retBufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
          Except.ok (rbn, fn, (ensureStaticInitLock st).1, { (ensureStaticInitLock st).2 with
            nextPromotedGlobalId := flagId + 1
            constInitCaches := ((key.funId, key.env), rbn, fn) :: (ensureStaticInitLock st).2.constInitCaches
            promotedGlobals := (rbn, retBufGlobal) :: (fn, flagGlobal) :: (ensureStaticInitLock st).2.promotedGlobals
          })) = .ok (retBufName, flagName, lockName, st')),
      (∃ env', (env' == key.env) = true ∧ ((key.funId, env'), retBufName, flagName) ∈ st'.constInitCaches) ∧
      (st.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false) →
        st'.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false)) ∧
      st'.staticInitLockGlobal? = some lockName ∧
      (st.staticInitLockGlobal? = some lockName ∨
        (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st'.promotedGlobals) ∧
      (∀ lo hi0, CachePromGapInv lo hi0 st → st'.nextPromotedGlobalId < UInt32.size → CachePromGapInv lo hi0 st') ∧
      st'.staticInitData = st.staticInitData ∧
      st'.assigned = st.assigned ∧
      st'.assignedByFun = st.assignedByFun ∧
      ((∃ env', (env' == key.env) = true ∧
          st.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) = some ((key.funId, env'), retBufName, flagName) ∧
          st' = (ensureStaticInitLock st).2) ∨
        (st.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) = none ∧
         retBufName = ⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩ ∧
         flagName = ⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩ ∧
         st.nextPromotedGlobalId ≤ (ensureStaticInitLock st).2.nextPromotedGlobalId ∧
         st'.staticInitLockGlobal? = (ensureStaticInitLock st).2.staticInitLockGlobal? ∧
         st'.constInitCaches = ((key.funId, key.env), retBufName, flagName) :: (ensureStaticInitLock st).2.constInitCaches ∧
         (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st'.promotedGlobals ∧
         (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st'.promotedGlobals ∧
         st'.nextPromotedGlobalId = (ensureStaticInitLock st).2.nextPromotedGlobalId + 2)) := by
    intro h0
    cases hfind : (ensureStaticInitLock st).2.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) with
    | some val =>
      rw [hfind] at h0
      rcases val with ⟨⟨k1, k2⟩, rbn', fn'⟩
      cases h0
      have hpred := List.find?_some hfind
      have hmem := List.mem_of_find?_eq_some hfind
      change (k1 == key.funId && k2 == key.env) = true at hpred
      rw [Bool.and_eq_true] at hpred
      rcases hpred with ⟨h1, h2⟩
      have hk1 : k1 = key.funId := of_decide_eq_true h1
      subst hk1
      refine ⟨⟨k2, h2, hmem⟩, fun hpw => by rw [hcCachesEq]; exact hpw, hlockMem, hlockOrigOrProm,
        fun _ _ hinv hfit => CachePromGapInv.ensureStaticInitLock hinv hfit, hsiDataEq, hlockAssEq.1, hlockAssEq.2,
        Or.inl ⟨k2, h2, ?_, rfl⟩⟩
      rw [← hcCachesEq]; exact hfind
    | none =>
      rw [hfind] at h0
      cases h0
      have hmissRaw : ∀ s : MonoState, MonoState.RawSub s { s with
          nextPromotedGlobalId := s.nextPromotedGlobalId + 1 + 1
          constInitCaches := ((key.funId, key.env), ⟨mkName s.nextPromotedGlobalId⟩, ⟨mkName (s.nextPromotedGlobalId + 1)⟩) :: s.constInitCaches
          promotedGlobals := (⟨mkName s.nextPromotedGlobalId⟩, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ::
            (⟨mkName (s.nextPromotedGlobalId + 1)⟩, { bytes := [some 0], relocations := [], align := Align.ONE }) :: s.promotedGlobals } :=
        fun s => {
          MonoState.RawSub.refl s with
          nextProm_le := by dsimp only; omega
          constInitCaches_ext := ⟨[_], rfl⟩
          promoted_ext := ⟨[_, _], rfl⟩
          promoted_new := fun q hq => by
            dsimp only at hq; simp only [List.mem_cons] at hq
            rcases hq with rfl | rfl | hq
            · exact Or.inr ⟨s.nextPromotedGlobalId, Nat.le_refl _, by dsimp only; omega, rfl⟩
            · exact Or.inr ⟨s.nextPromotedGlobalId + 1, Nat.le_succ _, by dsimp only; omega, rfl⟩
            · exact Or.inl hq
        }
      refine ⟨⟨key.env, beq_self_eq_true key.env, List.mem_cons_self ..⟩, fun hpw => ?_, hlockMem, ?_,
        fun _ _ hinv hfit => ?_,
        hsiDataEq, hlockAssEq.1, hlockAssEq.2, Or.inr ⟨?_, rfl, rfl, hlockNextLe, rfl, rfl, ?_, ?_, rfl⟩⟩
      · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, by rw [hcCachesEq]; exact hpw⟩
        have hfalse : ¬((b.1 == (key.funId, key.env)) = true) := List.find?_eq_none.mp hfind b hb
        cases heq : ((key.funId, key.env) == b.1) with
        | false => rfl
        | true => exact absurd (BEq.symm heq) hfalse
      · rcases hlockOrigOrProm with hl | hl
        · exact Or.inl hl
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
      · have hfitSL : (ensureStaticInitLock st).2.nextPromotedGlobalId < UInt32.size := by
          dsimp only at hfit; omega
        exact CachePromGapInv.cons_constInitCaches
          (CachePromGapInv.ensureStaticInitLock hinv hfitSL) (hmissRaw _) (by dsimp only; omega) hfit rfl rfl rfl
      · rw [← hcCachesEq]; exact hfind
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hres : (∃ env', (env' == key.env) = true ∧ ((key.funId, env'), retBufName, flagName) ∈ st'.constInitCaches) ∧
      (st.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false) →
        st'.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false)) ∧
      st'.staticInitLockGlobal? = some lockName ∧
      (st.staticInitLockGlobal? = some lockName ∨
        (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st'.promotedGlobals) ∧
      (∀ lo hi0, CachePromGapInv lo hi0 st → st'.nextPromotedGlobalId < UInt32.size → CachePromGapInv lo hi0 st') ∧
      st'.staticInitData = st.staticInitData ∧
      st'.assigned = st.assigned ∧
      st'.assignedByFun = st.assignedByFun ∧
      ((∃ env', (env' == key.env) = true ∧
          st.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) = some ((key.funId, env'), retBufName, flagName) ∧
          st' = (ensureStaticInitLock st).2) ∨
        (st.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) = none ∧
         retBufName = ⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩ ∧
         flagName = ⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩ ∧
         st.nextPromotedGlobalId ≤ (ensureStaticInitLock st).2.nextPromotedGlobalId ∧
         st'.staticInitLockGlobal? = (ensureStaticInitLock st).2.staticInitLockGlobal? ∧
         st'.constInitCaches = ((key.funId, key.env), retBufName, flagName) :: (ensureStaticInitLock st).2.constInitCaches ∧
         (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st'.promotedGlobals ∧
         (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st'.promotedGlobals ∧
         st'.nextPromotedGlobalId = (ensureStaticInitLock st).2.nextPromotedGlobalId + 2)) := by
    split at h
    · split at h
      · split at h
        · cases h
        · exact hfinish h
      · exact hfinish h
    · exact hfinish h
  exact ⟨hargsNil, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hraw,
    hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1, sz, al, hlay, hres.2.2.2.2.2.2.2.2⟩

/-- Prove `PromotedSubsWf` and `MonoState.RawSub` across the `pf.promotedLocals` allocation loop. -/
private theorem prom_subs_loop_wf {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pf : PolyFunction} {cur0 stFinal : MonoState}
    {resProm : MonoState × List (Nat × GlobalName × Ty)}
    (hrawEnd : MonoState.RawSub resProm.1 stFinal)
    (hfit : stFinal.nextPromotedGlobalId < UInt32.size)
    (hemb : MonoTables.Embedded stFinal prog tbl)
    (hfor : forIn pf.promotedLocals (cur0, ([] : List (Nat × GlobalName × Ty)))
      (fun (p : Nat × PolyTyId) (__s : MonoState × List (Nat × GlobalName × Ty)) => do
        let rPt ← resolvePoly? T bundle env p.2
        match rPt.ty.layout? T with
        | some (.Sized sz al) =>
          let bufId := __s.1.nextPromotedGlobalId
          let bufName : GlobalName := ⟨mkName bufId⟩
          let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          pure (ForInStep.yield ({ __s.1 with
            nextPromotedGlobalId := bufId + 1
            promotedGlobals := (bufName, bufGlobal) :: __s.1.promotedGlobals },
            (p.1, bufName, rPt.ty) :: __s.2))
        | _ => throw s!"promoted local #{p.1} in `{pf.name}` is not sized: {repr rPt.ty}") = .ok resProm) :
    PromotedSubsWf T bundle prog env pf resProm.1 resProm.2 ∧
    MonoState.RawSub cur0 resProm.1 ∧
    resProm.1.staticInitLockGlobal? = cur0.staticInitLockGlobal? ∧
    (∀ gName ∈ resProm.2.map (·.2.1),
      ∃ pid, cur0.nextPromotedGlobalId ≤ pid ∧ pid < resProm.1.nextPromotedGlobalId ∧ gName = ⟨mkName pid⟩) := by
  have hembProm : PromRawEmbedded resProm.1 prog tbl :=
    PromRawEmbedded.of_embedded hrawEnd hemb
  have hfitRes : resProm.1.nextPromotedGlobalId < UInt32.size :=
    Nat.lt_of_le_of_lt hrawEnd.nextProm_le hfit
  have hstep_sub : ∀ (x : Nat × PolyTyId) (a : MonoState × List (Nat × GlobalName × Ty))
      (b : ForInStep (MonoState × List (Nat × GlobalName × Ty))),
      (do
        let rPt ← resolvePoly? T bundle env x.2
        match rPt.ty.layout? T with
        | some (.Sized sz al) =>
          let bufId := a.1.nextPromotedGlobalId
          let bufName : GlobalName := ⟨mkName bufId⟩
          let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          pure (ForInStep.yield ({ a.1 with
            nextPromotedGlobalId := bufId + 1
            promotedGlobals := (bufName, bufGlobal) :: a.1.promotedGlobals },
            (x.1, bufName, rPt.ty) :: a.2))
        | _ => throw s!"promoted local #{x.1} in `{pf.name}` is not sized: {repr rPt.ty}") = .ok b →
      ∃ rPt sz al a',
        b = .yield a' ∧
        resolvePoly? T bundle env x.2 = .ok rPt ∧
        rPt.ty.layout? T = some (.Sized sz al) ∧
        a' = ({ a.1 with
          nextPromotedGlobalId := a.1.nextPromotedGlobalId + 1
          promotedGlobals := (⟨mkName a.1.nextPromotedGlobalId⟩,
            { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) :: a.1.promotedGlobals },
          (x.1, ⟨mkName a.1.nextPromotedGlobalId⟩, rPt.ty) :: a.2) ∧
        MonoState.RawSub a.1 a'.1 := by
    intro x a b hs
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hs
    split at hs <;> try (cases hs; done)
    rename_i rPt hrPt
    split at hs <;> try (cases hs; done)
    rename_i sz al hlay
    cases hs
    refine ⟨rPt, sz, al, _, rfl, hrPt, hlay, rfl, ?_⟩
    exact {
      MonoState.RawSub.refl _ with
      nextProm_le := Nat.le_succ _
      promoted_ext := ⟨[_], rfl⟩
      promoted_new := fun q hq => by
        dsimp only at hq; simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inr ⟨a.1.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
        · exact Or.inl hq
    }
  let SInv : MonoState × List (Nat × GlobalName × Ty) → Prop := fun p =>
    MonoState.RawSub cur0 p.1 ∧
    p.1.staticInitLockGlobal? = cur0.staticInitLockGlobal? ∧
    (∀ gName ∈ p.2.map (·.2.1),
      ∃ pid, cur0.nextPromotedGlobalId ≤ pid ∧ pid < p.1.nextPromotedGlobalId ∧ gName = ⟨mkName pid⟩) ∧
    (p.2.map (·.2.1)).Pairwise (fun g1 g2 =>
      ∃ n1 n2, n2 < n1 ∧ n1 < p.1.nextPromotedGlobalId ∧ g1 = ⟨mkName n1⟩ ∧ g2 = ⟨mkName n2⟩) ∧
    (∀ targetLoc bufName ty, (targetLoc, bufName, ty) ∈ p.2 →
      ∃ ptPolyId rPt sz al,
        (targetLoc, ptPolyId) ∈ pf.promotedLocals ∧
        resolvePoly? T bundle env ptPolyId = .ok rPt ∧
        rPt.ty = ty ∧ rPt.ty.layout? T = some (.Sized sz al) ∧
        (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ p.1.promotedGlobals)
  have hsinv : SInv resProm := by
    refine list_forIn_except_inv pf.promotedLocals (cur0, []) resProm _ SInv
      ⟨MonoState.RawSub.refl _, rfl, (fun _ hm => by cases hm), List.Pairwise.nil, (fun _ _ _ hm => by cases hm)⟩
      (fun x hx p hp _ hstep => by
        obtain ⟨rPt, sz, al, _, rfl, hrPt, hlay, rfl, hstepRaw⟩ := hstep_sub x p _ hstep
        refine ⟨MonoState.RawSub.trans hp.1 hstepRaw, hp.2.1, fun gName hg => ?_, ?_, fun tl bn ty hm => ?_⟩
        · rw [List.map_cons, List.mem_cons] at hg
          rcases hg with rfl | htail
          · exact ⟨p.1.nextPromotedGlobalId, hp.1.nextProm_le, Nat.lt_succ_self _, rfl⟩
          · rcases hp.2.2.1 gName htail with ⟨pid, hlo, hhi, hnm⟩
            exact ⟨pid, hlo, Nat.lt_succ_of_lt hhi, hnm⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun g2 hg2 => ?_, ?_⟩
          · rcases hp.2.2.1 g2 hg2 with ⟨n2, _, hhi2, hnm2⟩
            exact ⟨p.1.nextPromotedGlobalId, n2, hhi2, Nat.lt_succ_self _, rfl, hnm2⟩
          · exact hp.2.2.2.1.imp (fun ⟨n1, n2, hlt, hhi, h1, h2⟩ =>
              ⟨n1, n2, hlt, Nat.lt_succ_of_lt hhi, h1, h2⟩)
        · rcases List.mem_cons.mp hm with hhead | htail
          · cases hhead
            exact ⟨x.2, rPt, sz, al, hx, hrPt, rfl, hlay, List.mem_cons_self ..⟩
          · rcases hp.2.2.2.2 tl bn ty htail with ⟨pid, rp, s, a, hmem, hr, hty, hl, hpg⟩
            exact ⟨pid, rp, s, a, hmem, hr, hty, hl, List.mem_cons_of_mem _ hpg⟩)
      hfor
  have hnodup : (resProm.2.map (·.2.1)).Nodup :=
    hsinv.2.2.2.1.imp (fun {a b} ⟨n1, n2, hlt, hbd, ha, hb⟩ =>
      ha ▸ hb ▸ globalName_mkName_ne (Nat.lt_trans hbd hfitRes)
        (Nat.lt_trans (Nat.lt_trans hlt hbd) hfitRes) (Nat.ne_of_gt hlt))
  have hcomp : ∀ (xs : List (Nat × PolyTyId)) (a0 : MonoState × List (Nat × GlobalName × Ty)),
      forIn xs a0 (fun (p : Nat × PolyTyId) (__s : MonoState × List (Nat × GlobalName × Ty)) => do
        let rPt ← resolvePoly? T bundle env p.2
        match rPt.ty.layout? T with
        | some (.Sized sz al) =>
          let bufId := __s.1.nextPromotedGlobalId
          let bufName : GlobalName := ⟨mkName bufId⟩
          let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          pure (ForInStep.yield ({ __s.1 with
            nextPromotedGlobalId := bufId + 1
            promotedGlobals := (bufName, bufGlobal) :: __s.1.promotedGlobals },
            (p.1, bufName, rPt.ty) :: __s.2))
        | _ => throw s!"promoted local #{p.1} in `{pf.name}` is not sized: {repr rPt.ty}") = .ok resProm →
      ∀ targetLoc ptPolyId, (targetLoc, ptPolyId) ∈ xs →
        ∃ bufName rPt sz al,
          (targetLoc, bufName, rPt.ty) ∈ resProm.2 ∧
          resolvePoly? T bundle env ptPolyId = .ok rPt ∧
          rPt.ty.layout? T = some (.Sized sz al) ∧
          (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ resProm.1.promotedGlobals := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hm; cases hm
    | cons x rest ih =>
      intro a0 hy tl pid hm
      rw [List.forIn_cons] at hy
      cases hst : (do
        let rPt ← resolvePoly? T bundle env x.2
        match rPt.ty.layout? T with
        | some (.Sized sz al) =>
          let bufId := a0.1.nextPromotedGlobalId
          let bufName : GlobalName := ⟨mkName bufId⟩
          let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          pure (ForInStep.yield ({ a0.1 with
            nextPromotedGlobalId := bufId + 1
            promotedGlobals := (bufName, bufGlobal) :: a0.1.promotedGlobals },
            (x.1, bufName, rPt.ty) :: a0.2))
        | _ => throw s!"promoted local #{x.1} in `{pf.name}` is not sized: {repr rPt.ty}") with
      | error _ => rw [hst] at hy; cases hy
      | ok st' =>
        rw [hst] at hy
        obtain ⟨rPt, sz, al, a', rfl, hrPt, hlay, ha', _⟩ := hstep_sub x a0 st' hst
        dsimp only [bind, Except.bind, pure, Except.pure] at hy
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hpres : MonoState.RawSub a'.1 resProm.1 ∧ ∀ e, e ∈ a'.2 → e ∈ resProm.2 := by
            refine forIn_except_mono rest
              (fun (u v : MonoState × List (Nat × GlobalName × Ty)) =>
                MonoState.RawSub u.1 v.1 ∧ ∀ e, e ∈ u.2 → e ∈ v.2)
              (fun u => ⟨MonoState.RawSub.refl _, fun _ h => h⟩)
              (fun _ _ _ h1 h2 => ⟨MonoState.RawSub.trans h1.1 h2.1, fun e he => h2.2 e (h1.2 e he)⟩)
              _ (fun y q _ hsy => by
                obtain ⟨_, _, _, _, rfl, _, _, rfl, hsub⟩ := hstep_sub y q _ hsy
                exact ⟨_, rfl, hsub, fun _ hm' => List.mem_cons_of_mem _ hm'⟩) hy
          rw [ha'] at hpres
          rcases hpres.1.promoted_ext with ⟨pref, hpref⟩
          exact ⟨⟨mkName a0.1.nextPromotedGlobalId⟩, rPt, sz, al,
            hpres.2 _ (List.mem_cons_self ..), hrPt, hlay,
            by rw [hpref]; exact List.mem_append_right pref (List.mem_cons_self ..)⟩
        · exact ih _ hy tl pid hrest
  refine ⟨⟨hnodup, fun tl pid hm => ?_, fun tl bn ty hm => ?_⟩, hsinv.1, hsinv.2.1, hsinv.2.2.1⟩
  · rcases hcomp pf.promotedLocals (cur0, []) hfor tl pid hm with ⟨bn, rp, s, a, hbn, hr, hl, hpg⟩
    exact ⟨bn, rp, s, a, hbn, hr, hl, hpg, hembProm.promoted_sub bn _ hpg⟩
  · rcases hsinv.2.2.2.2 tl bn ty hm with ⟨pid, rp, s, a, hp', hr, hty, hl, hpg⟩
    exact ⟨pid, rp, s, a, hp', hr, hty, hl, hpg, hembProm.promoted_sub bn _ hpg⟩

private theorem PromCacheKeysCoh.toAssignedCoh {st : MonoState} (h : PromCacheKeysCoh st) :
    AssignedCoh st :=
  ⟨h.assignedByFun_sub, h.assignedByFun_compl, h.assigned_beq_pw⟩

private theorem PromCacheKeysCoh.internInst (st : MonoState) (key : MonoKey)
    (h : PromCacheKeysCoh st) : PromCacheKeysCoh (internInst st key).2 := by
  have hass := (internInst_assignedCoh st key h.toAssignedCoh).1
  have hf : ∀ (a b : MonoState),
      a.vtableAssigned = b.vtableAssigned → a.synthVTables = b.synthVTables →
      a.builtinSizedVTables = b.builtinSizedVTables → a.dropShims = b.dropShims →
      a.vtableMethodShims = b.vtableMethodShims → a.superGetters = b.superGetters →
      a.dynTrampolines = b.dynTrampolines → a.builtinCopyClones = b.builtinCopyClones →
      a.staticGlobalGetters = b.staticGlobalGetters → a.staticInitAddrs = b.staticInitAddrs →
      a.constInitCaches = b.constInitCaches → a.staticInitData = b.staticInitData →
      AssignedCoh a → PromCacheKeysCoh b → PromCacheKeysCoh a := by
    intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ha hb
    exact {
      assignedByFun_sub := ha.1
      assignedByFun_compl := ha.2.1
      assigned_beq_pw := ha.2.2
      vtAssigned_beq_pw := h1 ▸ hb.vtAssigned_beq_pw
      synthVt_beq_pw := h2 ▸ hb.synthVt_beq_pw
      builtinVt_beq_pw := h3 ▸ hb.builtinVt_beq_pw
      dropShims_beq_pw := h4 ▸ hb.dropShims_beq_pw
      vtableMethodShims_nodup := h5 ▸ hb.vtableMethodShims_nodup
      superGetters_nodup := h6 ▸ hb.superGetters_nodup
      dynTramp_nodup := h7 ▸ hb.dynTramp_nodup
      builtinCopyClones_beq_pw := h8 ▸ hb.builtinCopyClones_beq_pw
      staticGetters_nodup := h9 ▸ hb.staticGetters_nodup
      staticInitAddrs_nodup := h10 ▸ hb.staticInitAddrs_nodup
      constInitCaches_beq_pw := h11 ▸ hb.constInitCaches_beq_pw
      staticInitData_nodup := h12 ▸ hb.staticInitData_nodup
    }
  cases hfind1 : (st.assignedByFun.getD key.funId []).find? (fun p => p.1 == key) with
  | some _ =>
    have heq : (MiniRust.Poly.internInst st key).2 = st := by simp [MiniRust.Poly.internInst, hfind1]
    rw [heq]; exact h
  | none =>
    cases hfind2 : (if st.assignedByFun.isEmpty then st.assigned.find? (fun p => p.1 == key) else none) with
    | some val =>
      have hne : st.assignedByFun.isEmpty = true := by
        split at hfind2
        · assumption
        · cases hfind2
      have hfind2' : st.assigned.find? (fun p => p.1 == key) = some val := by
        simpa [hne] using hfind2
      have heq : (MiniRust.Poly.internInst st key).2 = st := by
        simp [MiniRust.Poly.internInst, hfind1, hne, hfind2']
      rw [heq]; exact h
    | none =>
      have heq : (MiniRust.Poly.internInst st key).2 = { st with
          worklist := st.worklist ++ [(key, ⟨mkName st.nextFnId⟩)]
          assigned := (key, ⟨mkName st.nextFnId⟩) :: st.assigned
          assignedByFun := st.assignedByFun.insert key.funId
            ((key, ⟨mkName st.nextFnId⟩) :: st.assignedByFun.getD key.funId [])
          nextFnId := st.nextFnId + 1 } := by
        simp [MiniRust.Poly.internInst, hfind1, hfind2]
      rw [heq] at hass ⊢
      exact hf _ st rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hass h

private theorem PromCacheKeysCoh.markGlobalUsed (st : MonoState) (gid : Nat)
    (h : PromCacheKeysCoh st) : PromCacheKeysCoh (markGlobalUsed st gid) := by
  unfold MiniRust.Poly.markGlobalUsed; split
  · exact h
  · exact { h with }

private theorem PromCacheKeysCoh.ensureStaticInitLock (st : MonoState)
    (h : PromCacheKeysCoh st) : PromCacheKeysCoh (ensureStaticInitLock st).2 := by
  unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split
  · exact h
  · exact { h with }

private theorem PromCacheKeysCoh.internBuiltinCopyClone? (isCloneFrom : Bool) (rSelf : ResolvedTy)
    (st : MonoState) (h : PromCacheKeysCoh st) :
    PromCacheKeysCoh (internBuiltinCopyClone? isCloneFrom rSelf st).2 := by
  unfold MiniRust.Poly.internBuiltinCopyClone?; dsimp only
  cases hfind : st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some _ => exact h
  | none =>
    have hnotBeq : ∀ p ∈ st.builtinCopyClones,
        (isCloneFrom == p.1.1 && rSelf.beqExact p.1.2) = false := by
      intro p hp
      have hnone := List.find?_eq_none.mp hfind p hp
      by_cases h1 : (isCloneFrom == p.1.1) = true
      · by_cases h2 : rSelf.beqExact p.1.2 = true
        · have h1' : (p.1.1 == isCloneFrom) = true := BEq.symm h1
          have h2' : p.1.2.beqExact rSelf = true := resolvedTy_beqExact_symm h2
          simp [h1', h2'] at hnone
        · simp [h2]
      · simp [h1]
    exact { h with builtinCopyClones_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, h.builtinCopyClones_beq_pw⟩ }

private theorem PromCacheKeysCoh.internStaticGlobalGetter? (gid : Nat) (ty : Ty) (st : MonoState)
    (h : PromCacheKeysCoh st) :
    PromCacheKeysCoh (internStaticGlobalGetter? gid ty st).2 := by
  unfold MiniRust.Poly.internStaticGlobalGetter?; dsimp only
  cases hfind : st.staticGlobalGetters.find? (fun p => p.1 == (gid, ty)) with
  | some _ => exact h
  | none =>
    have hnotMem : (gid, ty) ∉ st.staticGlobalGetters.map Prod.fst := by
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
      dsimp only at hkeq; rw [hkeq] at hkm
      exact absurd (beq_self_eq_true (gid, ty)) (List.find?_eq_none.mp hfind _ hkm)
    have hmg := h.markGlobalUsed st gid
    have hnd : (gid, ty) ∉ (MiniRust.Poly.markGlobalUsed st gid).staticGlobalGetters.map Prod.fst := by
      have heq : (MiniRust.Poly.markGlobalUsed st gid).staticGlobalGetters = st.staticGlobalGetters := by
        unfold MiniRust.Poly.markGlobalUsed; split <;> rfl
      rw [heq]; exact hnotMem
    exact { hmg with staticGetters_nodup := List.nodup_cons.mpr ⟨hnd, hmg.staticGetters_nodup⟩ }

private theorem PromCacheKeysCoh.internSuperVTableGetter? (superVtName : VTableName)
    (superTraitId : Nat) (st : MonoState) (h : PromCacheKeysCoh st) :
    PromCacheKeysCoh (internSuperVTableGetter? superVtName superTraitId st).2 := by
  unfold MiniRust.Poly.internSuperVTableGetter?; dsimp only
  cases hfind : st.superGetters.find? (fun p => p.1 == (superVtName, superTraitId)) with
  | some _ => exact h
  | none =>
    have hnotMem : (superVtName, superTraitId) ∉ st.superGetters.map Prod.fst := by
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
      dsimp only at hkeq; rw [hkeq] at hkm
      exact absurd (beq_self_eq_true (superVtName, superTraitId)) (List.find?_eq_none.mp hfind _ hkm)
    exact { h with superGetters_nodup := List.nodup_cons.mpr ⟨hnotMem, h.superGetters_nodup⟩ }

private theorem PromCacheKeysCoh.cons_staticInitData {st : MonoState} {gid : Nat}
    {bn fn : GlobalName} {nextId : Nat} {proms : List (GlobalName × Global)}
    (h : PromCacheKeysCoh st)
    (hfind : st.staticInitData.find? (fun p => p.1 == gid) = none) :
    PromCacheKeysCoh { st with
      nextPromotedGlobalId := nextId
      staticInitData := (gid, bn, fn) :: st.staticInitData
      promotedGlobals := proms } := by
  have hnotMem : gid ∉ st.staticInitData.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨k, _⟩, hkm, hkeq⟩
    dsimp only at hkeq; rw [hkeq] at hkm
    exact absurd (beq_self_eq_true gid) (List.find?_eq_none.mp hfind _ hkm)
  exact { h with staticInitData_nodup := List.nodup_cons.mpr ⟨hnotMem, h.staticInitData_nodup⟩ }

private theorem PromCacheKeysCoh.cons_staticInitAddrs {st : MonoState} {gid : Nat}
    {inStaticInit : Bool} {fnName : FnName} {nextId : Nat} {funs : SpecMap FnName Function}
    (h : PromCacheKeysCoh st)
    (hfind : st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) = none) :
    PromCacheKeysCoh { st with
      nextFnId := nextId
      staticInitAddrs := ((gid, inStaticInit), fnName) :: st.staticInitAddrs
      functions := funs } := by
  have hnotMem : (gid, inStaticInit) ∉ st.staticInitAddrs.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨k, _⟩, hkm, hkeq⟩
    dsimp only at hkeq; rw [hkeq] at hkm
    exact absurd (beq_self_eq_true (gid, inStaticInit)) (List.find?_eq_none.mp hfind _ hkm)
  exact { h with staticInitAddrs_nodup := List.nodup_cons.mpr ⟨hnotMem, h.staticInitAddrs_nodup⟩ }

private theorem PromCacheKeysCoh.cons_vtableAssigned {st : MonoState} {k}
    {vtName : VTableName} {nextVt : Nat}
    (h : PromCacheKeysCoh st)
    (hfind : st.vtableAssigned.find? (fun p => p.1 == k) = none) :
    PromCacheKeysCoh { st with
      vtableAssigned := (k, vtName) :: st.vtableAssigned
      nextVTableId := nextVt } := by
  have hnotBeq : ∀ p ∈ st.vtableAssigned, (k == p.1) = false := by
    intro p hp
    cases hbeq : (k == p.1) with
    | false => rfl
    | true => exact absurd (BEq.symm hbeq) (List.find?_eq_none.mp hfind p hp)
  exact { h with vtAssigned_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, h.vtAssigned_beq_pw⟩ }

private theorem PromCacheKeysCoh.cons_synthVTables {st : MonoState} {k : Nat × MonoEnv}
    {vtName : VTableName} {nextVt : Nat}
    (h : PromCacheKeysCoh st)
    (hfind : st.synthVTables.find? (fun p => p.1 == k) = none) :
    PromCacheKeysCoh { st with
      synthVTables := (k, vtName) :: st.synthVTables
      nextVTableId := nextVt } := by
  have hnotBeq : ∀ p ∈ st.synthVTables, (k == p.1) = false := by
    intro p hp
    cases hbeq : (k == p.1) with
    | false => rfl
    | true =>
      have hnone := List.find?_eq_none.mp hfind p hp
      change (p.1.1 == k.1 && p.1.2 == k.2) = true → False at hnone
      change (k.1 == p.1.1 && k.2 == p.1.2) = true at hbeq
      rw [Bool.and_eq_true] at hbeq
      exact absurd (Bool.and_eq_true _ _ |>.mpr ⟨BEq.symm hbeq.1, BEq.symm hbeq.2⟩) hnone
  exact { h with synthVt_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, h.synthVt_beq_pw⟩ }

private theorem PromCacheKeysCoh.cons_builtinSizedVTables {st : MonoState}
    {traitId : Nat} {pi : PointeeInfo} {selfDestructRef? : Option ResolvedTraitRef}
    {vtName : VTableName} {nextVt : Nat}
    (h : PromCacheKeysCoh st)
    (hfind : st.builtinSizedVTables.find? (fun p => p.1.1 == traitId && p.1.2.1 == pi && optTrBeqExact p.1.2.2 selfDestructRef?) = none) :
    PromCacheKeysCoh { st with
      builtinSizedVTables := ((traitId, pi, selfDestructRef?), vtName) :: st.builtinSizedVTables
      nextVTableId := nextVt } := by
  have hnotBeq : ∀ p ∈ st.builtinSizedVTables,
      (traitId == p.1.1 && pi == p.1.2.1 && optTrBeqExact selfDestructRef? p.1.2.2) = false := by
    intro p hp
    have hnone := List.find?_eq_none.mp hfind p hp
    cases h1 : (traitId == p.1.1)
    · rfl
    · cases h2 : (pi == p.1.2.1)
      · rfl
      · cases h3 : optTrBeqExact selfDestructRef? p.1.2.2
        · rfl
        · exfalso
          have h1' : (p.1.1 == traitId) = true := BEq.symm h1
          have h2' : (p.1.2.1 == pi) = true := BEq.symm h2
          have h3' : optTrBeqExact p.1.2.2 selfDestructRef? = true := optTrBeqExact_symm h3
          simp only [h1', h2', h3', Bool.and_self] at hnone
          exact absurd True.intro hnone
  exact { h with builtinVt_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq, h.builtinVt_beq_pw⟩ }

private theorem PromCacheKeysCoh.set_vtables {st : MonoState} {vts : SpecMap VTableName VTable}
    (h : PromCacheKeysCoh st) : PromCacheKeysCoh { st with vtables := vts } :=
  { h with }

private theorem markGlobalUsed_step (st : MonoState) (gid : Nat) :
    PromStateStep st (markGlobalUsed st gid) :=
  PromStateStep.of_sameCacheFields (markGlobalUsed_rawSub st gid)
    (by unfold markGlobalUsed; split <;> rfl)
    (by unfold markGlobalUsed; split <;> rfl)
    (by unfold markGlobalUsed; split <;> rfl)
    (PromCacheKeysCoh.markGlobalUsed st gid)

private theorem internInst_step (st : MonoState) (k : MonoKey) :
    PromStateStep st (internInst st k).2 :=
  PromStateStep.of_sameCacheFields (internInst_rawSub st k)
    (internInst_preserves_constAndProm st k).1
    (internInst_preserves_constAndProm st k).2.1
    (by unfold internInst; dsimp only; split <;> first | rfl | (split <;> rfl))
    (PromCacheKeysCoh.internInst st k)

private theorem internBuiltinCopyClone?_step (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState) :
    PromStateStep st (internBuiltinCopyClone? isCloneFrom rSelf st).2 :=
  PromStateStep.of_sameCacheFields (internBuiltinCopyClone?_rawSub isCloneFrom rSelf st)
    (by unfold internBuiltinCopyClone?; dsimp only; split <;> rfl)
    (by unfold internBuiltinCopyClone?; dsimp only; split <;> rfl)
    (by unfold internBuiltinCopyClone?; dsimp only; split <;> rfl)
    (PromCacheKeysCoh.internBuiltinCopyClone? isCloneFrom rSelf st)

private theorem internStaticGlobalGetter?_step (gid : Nat) (ty : Ty) (st : MonoState) :
    PromStateStep st (internStaticGlobalGetter? gid ty st).2 :=
  PromStateStep.of_sameCacheFields (internStaticGlobalGetter?_rawSub gid ty st)
    (by unfold internStaticGlobalGetter?; dsimp only; split <;> first | rfl | exact (markGlobalUsed_step st gid).2.1)
    (by unfold internStaticGlobalGetter?; dsimp only; split <;> first | rfl | (unfold markGlobalUsed; split <;> rfl))
    (by unfold internStaticGlobalGetter?; dsimp only; split <;> first | rfl | (unfold markGlobalUsed; split <;> rfl))
    (PromCacheKeysCoh.internStaticGlobalGetter? gid ty st)

private theorem internSuperVTableGetter?_step (superVtName : VTableName)
    (superTraitId : Nat) (st : MonoState) :
    PromStateStep st (internSuperVTableGetter? superVtName superTraitId st).2 :=
  PromStateStep.of_sameCacheFields (internSuperVTableGetter?_rawSub superVtName superTraitId st)
    (by unfold internSuperVTableGetter?; dsimp only; split <;> rfl)
    (by unfold internSuperVTableGetter?; dsimp only; split <;> rfl)
    (by unfold internSuperVTableGetter?; dsimp only; split <;> rfl)
    (PromCacheKeysCoh.internSuperVTableGetter? superVtName superTraitId st)

private theorem internDropShimForDestruct?_step (T : Type) [Target T]
    (bundle : PolyBundle) (traitId : Nat) (rSelf : ResolvedTy) (destructRef : ResolvedTraitRef)
    (st st' : MonoState) (fnName : FnName)
    (h : internDropShimForDestruct? T bundle traitId rSelf destructRef st = .ok (fnName, st')) :
    PromStateStep st st' := by
  have hraw := internDropShimForDestruct?_rawSub T bundle traitId rSelf destructRef st st' fnName h
  unfold internDropShimForDestruct? at h; dsimp only at h
  cases hfind : st.dropShims.find? (fun p => p.1.1 == traitId && p.1.2.1 == rSelf.ty && p.1.2.2.beqExact destructRef) with
  | some val =>
    simp only [hfind, pure, Except.pure] at h
    cases h; exact PromStateStep.refl st
  | none =>
    rw [hfind] at h; dsimp only at h
    have hnotBeq : ∀ (s : MonoState), s.dropShims = st.dropShims →
        ∀ p ∈ s.dropShims, (traitId == p.1.1 && rSelf.ty == p.1.2.1 && destructRef.beqExact p.1.2.2) = false := by
      intro s hsEq p hp
      rw [hsEq] at hp
      have hnone := List.find?_eq_none.mp hfind p hp
      by_cases h1 : (traitId == p.1.1) = true
      · by_cases h2 : (rSelf.ty == p.1.2.1) = true
        · by_cases h3 : destructRef.beqExact p.1.2.2 = true
          · have h1' : (p.1.1 == traitId) = true := BEq.symm h1
            have h2' : (p.1.2.1 == rSelf.ty) = true := BEq.symm h2
            have h3' : p.1.2.2.beqExact destructRef = true := resolvedTraitRef_beqExact_symm destructRef p.1.2.2 h3
            simp [h1', h2', h3'] at hnone
          · simp [h3]
        · simp [h2]
      · simp [h1]
    cases destructRef with
    | NoopDestruct =>
      dsimp only at h; cases h
      exact PromStateStep.of_sameCacheFields hraw rfl rfl rfl
        (fun hcoh => { hcoh with dropShims_beq_pw := List.pairwise_cons.mpr ⟨hnotBeq st rfl, hcoh.dropShims_beq_pw⟩ })
    | UnknownDestruct | UnsupportedDynAssocBound _ => cases h
    | Impl destructImplId dTys dConsts dTrs =>
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      cases h
      have hdsEq : ∀ k, (internInst st k).2.dropShims = st.dropShims := fun k => by
        unfold MiniRust.Poly.internInst; dsimp only; split <;> first | rfl | (split <;> rfl)
      refine PromStateStep.of_sameCacheFields hraw (internInst_preserves_constAndProm st _).1
        (internInst_preserves_constAndProm st _).2.1
        (by unfold MiniRust.Poly.internInst; dsimp only; split <;> first | rfl | (split <;> rfl))
        (fun hcoh => ?_)
      refine { PromCacheKeysCoh.internInst st _ hcoh with dropShims_beq_pw := ?_ }
      rw [hdsEq]
      exact List.pairwise_cons.mpr ⟨hnotBeq _ rfl, hcoh.dropShims_beq_pw⟩
    | Builtin _ _ _ | Dyn _ _ _ _ _ _ => cases h

private theorem ensureStaticInitLock_step (st : MonoState) :
    PromStateStep st (ensureStaticInitLock st).2 := by
  refine ⟨ensureStaticInitLock_rawSub st, ?_, PromCacheKeysCoh.ensureStaticInitLock st,
    fun _ _ hinv hfit => CachePromGapInv.ensureStaticInitLock hinv hfit⟩
  unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split <;> rfl

local macro "close_static_init_buf_step" s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact ⟨PromStateStep.refl ($s0), rfl⟩
  all_goals (
    cases hBuf
    refine ⟨⟨?_, rfl, (fun hcoh => PromCacheKeysCoh.cons_staticInitData hcoh (by assumption)),
      fun _ _ hinv hfit => CachePromGapInv.cons_staticInitData hinv ?_ (by dsimp only; omega) hfit rfl rfl rfl⟩, rfl⟩
    · exact {
        MonoState.RawSub.refl ($s0) with
        nextProm_le := by dsimp only; omega
        staticInitData_ext := ⟨[_], rfl⟩
        promoted_ext := ⟨[_, _], rfl⟩
        promoted_new := fun q hq => by
          dsimp only at hq; simp only [List.mem_cons] at hq
          rcases hq with h0 | h0 | hq
          · exact Or.inr ⟨($s0).nextPromotedGlobalId, Nat.le_refl _, by dsimp only; omega, congrArg Prod.fst h0⟩
          · exact Or.inr ⟨($s0).nextPromotedGlobalId + 1, Nat.le_succ _, by dsimp only; omega, congrArg Prod.fst h0⟩
          · exact Or.inl hq
      }
    · exact {
        MonoState.RawSub.refl ($s0) with
        nextProm_le := by dsimp only; omega
        staticInitData_ext := ⟨[_], rfl⟩
        promoted_ext := ⟨[_, _], rfl⟩
        promoted_new := fun q hq => by
          dsimp only at hq; simp only [List.mem_cons] at hq
          rcases hq with h0 | h0 | hq
          · exact Or.inr ⟨($s0).nextPromotedGlobalId, Nat.le_refl _, by dsimp only; omega, congrArg Prod.fst h0⟩
          · exact Or.inr ⟨($s0).nextPromotedGlobalId + 1, Nat.le_succ _, by dsimp only; omega, congrArg Prod.fst h0⟩
          · exact Or.inl hq
      })))

local macro "close_static_init_entry_step" s0:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure] at hEntry
  split at hEntry <;> try (cases hEntry; done)
  rename_i resBuf hBuf
  cases hEntry
  have h1 : PromStateStep ($s0) resBuf.2.2.2.2.2.2 ∧
      resBuf.2.2.2.2.2.2.staticInitAddrs = ($s0).staticInitAddrs := by
    revert hBuf; close_static_init_buf_step $s0
  exact ⟨PromStateStep.trans h1.1 (internInst_step resBuf.2.2.2.2.2.2 _),
    (by unfold MiniRust.Poly.internInst; dsimp only; split <;> first | rfl | (split <;> rfl) :
      (internInst resBuf.2.2.2.2.2.2 _).2.staticInitAddrs = resBuf.2.2.2.2.2.2.staticInitAddrs).trans h1.2⟩))

private theorem internStaticInitAddr?_step (T : Type) [Target T] (bundle : PolyBundle)
    (gid : Nat) (inStaticInit : Bool) (st st' : MonoState) (fnName : FnName)
    (h : internStaticInitAddr? T bundle gid inStaticInit st = .ok (fnName, st')) :
    PromStateStep st st' := by
  have hraw := internStaticInitAddr?_rawSub T bundle gid inStaticInit st st' fnName h
  unfold internStaticInitAddr? at h
  cases hfind : st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) with
  | some p =>
    simp only [hfind, pure, Except.pure] at h
    cases h; exact PromStateStep.refl st
  | none =>
    simp only [hfind] at h
    by_cases hIn : inStaticInit = true
    · simp (config := { zeta := false }) only [hIn, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i resBuf hBuf
      cases h
      have hbuf : PromStateStep st resBuf.2.2.2.2.2.2 ∧
          resBuf.2.2.2.2.2.2.staticInitAddrs = st.staticInitAddrs := by
        revert hBuf; close_static_init_buf_step st
      have hfind1 : resBuf.2.2.2.2.2.2.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) = none := by
        rw [hbuf.2]; exact hfind
      have hfindT : resBuf.2.2.2.2.2.2.staticInitAddrs.find? (fun p => p.1 == (gid, true)) = none := by
        simpa [hIn] using hfind1
      have htailRaw : ∀ (fn : Function), MonoState.RawSub resBuf.2.2.2.2.2.2 { resBuf.2.2.2.2.2.2 with
          nextFnId := resBuf.2.2.2.2.2.2.nextFnId + 1
          staticInitAddrs := ((gid, true), ⟨mkName resBuf.2.2.2.2.2.2.nextFnId⟩) :: resBuf.2.2.2.2.2.2.staticInitAddrs
          functions := (resBuf.2.2.2.2.2.2.functions.insert ⟨mkName resBuf.2.2.2.2.2.2.nextFnId⟩ fn).2 } :=
        fun _ => { MonoState.RawSub.refl _ with nextFn_le := Nat.le_succ _, staticInitAddrs_ext := ⟨[_], rfl⟩ }
      exact PromStateStep.trans hbuf.1
        (PromStateStep.of_sameCacheFields (htailRaw _) rfl rfl rfl
          (fun hcoh => PromCacheKeysCoh.cons_staticInitAddrs hcoh hfindT))
    · simp (config := { zeta := false }) only [hIn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i resEntries hforEntries
      split at h <;> try (cases h; done)
      cases h
      have hlock := ensureStaticInitLock_step st
      have hlockAddr : (ensureStaticInitLock st).2.staticInitAddrs = st.staticInitAddrs := by
        unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split <;> rfl
      have hfor : PromStateStep (ensureStaticInitLock st).2 resEntries.1 ∧
          resEntries.1.staticInitAddrs = (ensureStaticInitLock st).2.staticInitAddrs :=
        forIn_except_mono _ (fun (a b : MonoState × List StaticInitEntry) =>
            PromStateStep a.1 b.1 ∧ b.1.staticInitAddrs = a.1.staticInitAddrs)
          (fun _ => ⟨PromStateStep.refl _, rfl⟩)
          (fun _ _ _ h1 h2 => ⟨PromStateStep.trans h1.1 h2.1, h2.2.trans h1.2⟩) _
          (fun _ p step hstep => by
            try dsimp only at hstep
            split at hstep <;> try (cases hstep; done)
            rename_i resEntry hEntry
            cases hstep
            exact ⟨_, rfl, by revert hEntry; close_static_init_entry_step p.1⟩)
          hforEntries
      have hInF : inStaticInit = false := Bool.eq_false_iff.mpr hIn
      have hfindF : resEntries.1.staticInitAddrs.find? (fun p => p.1 == (gid, false)) = none := by
        rw [hfor.2, hlockAddr]; simpa [hInF] using hfind
      have htailRaw : ∀ (fn : Function), MonoState.RawSub resEntries.1 { resEntries.1 with
          nextFnId := resEntries.1.nextFnId + 1
          staticInitAddrs := ((gid, false), ⟨mkName resEntries.1.nextFnId⟩) :: resEntries.1.staticInitAddrs
          functions := (resEntries.1.functions.insert ⟨mkName resEntries.1.nextFnId⟩ fn).2 } :=
        fun _ => { MonoState.RawSub.refl _ with nextFn_le := Nat.le_succ _, staticInitAddrs_ext := ⟨[_], rfl⟩ }
      exact PromStateStep.trans hlock (PromStateStep.trans hfor.1
        (PromStateStep.of_sameCacheFields (htailRaw _) rfl rfl rfl
          (fun hcoh => PromCacheKeysCoh.cons_staticInitAddrs hcoh hfindF)))

private theorem internVTableMethodShim?_step (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv) (methodFun : PolyFunRef)
    (st st' : MonoState) (fnName : FnName)
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun st = .ok (fnName, st')) :
    PromStateStep st st' := by
  have hraw := internVTableMethodShim?_rawSub T bundle td methodId vtEnv methodFun st st' fnName h
  unfold internVTableMethodShim? at h; dsimp only at h
  split at h <;> try (cases h; done)
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  obtain ⟨rc, _, h⟩ := except_bind_ok h
  cases rc with
  | mono concreteKey =>
    dsimp only at h
    obtain ⟨pf, _, h⟩ := except_bind_ok h
    obtain ⟨argTys, _, h⟩ := except_bind_ok h
    obtain ⟨ret0, _, h⟩ := except_bind_ok h
    obtain ⟨ret1, _, h⟩ := except_bind_ok h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    obtain ⟨w, _, h⟩ := except_bind_ok h
    have hinst := internInst_step st concreteKey
    have hinst_upd : ∀ (cacheKey : Nat × FnName × Ty × CallingConvention × Bool) fn,
        (internInst st concreteKey).2.vtableMethodShims.find? (fun p => p.1 == cacheKey) = none →
        PromStateStep st { (internInst st concreteKey).2 with
          functions := ((internInst st concreteKey).2.functions.insert ⟨mkName (internInst st concreteKey).2.nextFnId⟩ fn).2
          nextFnId := (internInst st concreteKey).2.nextFnId + 1
          vtableMethodShims := (cacheKey, ⟨mkName (internInst st concreteKey).2.nextFnId⟩) ::
            (internInst st concreteKey).2.vtableMethodShims } := by
      intro cacheKey fn hfind
      have hnotMem : cacheKey ∉ (internInst st concreteKey).2.vtableMethodShims.map Prod.fst := by
        intro hm
        rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
        dsimp only at hkeq; rw [hkeq] at hkm
        exact absurd (beq_self_eq_true cacheKey) (List.find?_eq_none.mp hfind _ hkm)
      have htailRaw : MonoState.RawSub (internInst st concreteKey).2 { (internInst st concreteKey).2 with
          functions := ((internInst st concreteKey).2.functions.insert ⟨mkName (internInst st concreteKey).2.nextFnId⟩ fn).2
          nextFnId := (internInst st concreteKey).2.nextFnId + 1
          vtableMethodShims := (cacheKey, ⟨mkName (internInst st concreteKey).2.nextFnId⟩) ::
            (internInst st concreteKey).2.vtableMethodShims } :=
        { MonoState.RawSub.refl _ with nextFn_le := Nat.le_succ _, vtableMethodShims_ext := ⟨[_], rfl⟩ }
      exact PromStateStep.trans hinst (PromStateStep.of_sameCacheFields htailRaw rfl rfl rfl
        (fun hcoh => { hcoh with vtableMethodShims_nodup := List.nodup_cons.mpr ⟨hnotMem, hcoh.vtableMethodShims_nodup⟩ }))
    cases w with
    | Ref rk selfId =>
      dsimp only at h
      cases hgt : getPolyTy? bundle selfId with
      | error _ => simp only [hgt] at h; cases h
      | ok pt =>
        simp only [hgt] at h
        replace h := except_ok_tyvar00_elim h
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        cases hfind : (internInst st concreteKey).2.vtableMethodShims.find? (fun p => p.1 == _) with
        | some _ => rw [hfind] at h; cases h; exact hinst
        | none =>
          rw [hfind] at h
          rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
          exact hinst_upd _ _ hfind
    | Box selfId _ =>
      dsimp only at h
      cases hgt : getPolyTy? bundle selfId with
      | error _ => simp only [hgt] at h; cases h
      | ok pt =>
        simp only [hgt] at h
        replace h := except_ok_tyvar00_elim h
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        cases hfind : (internInst st concreteKey).2.vtableMethodShims.find? (fun p => p.1 == _) with
        | some _ => rw [hfind] at h; cases h; exact hinst
        | none =>
          rw [hfind] at h
          rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
          exact hinst_upd _ _ hfind
    | RawPtr selfId =>
      dsimp only at h
      cases hgt : getPolyTy? bundle selfId with
      | error _ => simp only [hgt] at h; cases h
      | ok pt =>
        simp only [hgt] at h
        replace h := except_ok_tyvar00_elim h
        split at h <;> try (cases h; done)
        cases hfind : (internInst st concreteKey).2.vtableMethodShims.find? (fun p => p.1 == _) with
        | some _ => rw [hfind] at h; cases h; exact hinst
        | none =>
          rw [hfind] at h
          rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
          exact hinst_upd _ _ hfind
    | TypeVar a b =>
      cases a with
      | zero =>
        cases b with
        | zero =>
          simp only at h
          split at h <;> try (cases h; done)
          cases hfind : (internInst st concreteKey).2.vtableMethodShims.find? (fun p => p.1 == _) with
          | some _ => rw [hfind] at h; cases h; exact hinst
          | none =>
            rw [hfind] at h
            rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
            exact hinst_upd _ _ hfind
        | succ _ => cases h
      | succ _ => cases h
    | _ => dsimp only at h; cases h
  | _ => cases h

local macro "dyn_tramp_tail_step" st:term : tactic => `(tactic| (
  intro h
  split at h <;> try (cases h; done)
  split at h
  all_goals
    try dsimp only at h
    try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
      MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    obtain ⟨argTys, _, h⟩ := except_bind_ok h
    obtain ⟨retTy, _, h⟩ := except_bind_ok h
    split at h <;> try (cases h; done)
    have hnotMem : ∀ (k0 : Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty),
        ($st).dynTrampolines.find? (fun p => p.1 == k0) = none →
        k0 ∉ ($st).dynTrampolines.map Prod.fst := by
      intro k0 hfind hm
      rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkm, hkeq⟩
      dsimp only at hkeq; rw [hkeq] at hkm
      exact absurd (beq_self_eq_true k0) (List.find?_eq_none.mp hfind _ hkm)
    split at h
    · try dsimp only at h
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at h
      cases hfind : ($st).dynTrampolines.find? (fun p => p.1 == _)
      · rw [hfind] at h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        split at h
        · have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
          dsimp only at hst; rw [hst]
          exact PromStateStep.of_sameCacheFields
            { MonoState.RawSub.refl ($st) with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ }
            rfl rfl rfl (fun hcoh => { hcoh with dynTramp_nodup := List.nodup_cons.mpr ⟨hnotMem _ hfind, hcoh.dynTramp_nodup⟩ })
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          all_goals
            (split at h <;> try (cases h; done)
             have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
             dsimp only at hst; rw [hst]
             exact PromStateStep.of_sameCacheFields
               { MonoState.RawSub.refl ($st) with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ }
               rfl rfl rfl (fun hcoh => { hcoh with dynTramp_nodup := List.nodup_cons.mpr ⟨hnotMem _ hfind, hcoh.dynTramp_nodup⟩ }))
      · rw [hfind] at h
        have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
        dsimp only at hst; rw [hst]; exact PromStateStep.refl ($st)
    · split at h <;> try (cases h; done)
      try dsimp only at h
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at h
      cases hfind : ($st).dynTrampolines.find? (fun p => p.1 == _)
      · rw [hfind] at h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        split at h
        · have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
          dsimp only at hst; rw [hst]
          exact PromStateStep.of_sameCacheFields
            { MonoState.RawSub.refl ($st) with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ }
            rfl rfl rfl (fun hcoh => { hcoh with dynTramp_nodup := List.nodup_cons.mpr ⟨hnotMem _ hfind, hcoh.dynTramp_nodup⟩ })
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          all_goals
            (split at h <;> try (cases h; done)
             have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
             dsimp only at hst; rw [hst]
             exact PromStateStep.of_sameCacheFields
               { MonoState.RawSub.refl ($st) with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ }
               rfl rfl rfl (fun hcoh => { hcoh with dynTramp_nodup := List.nodup_cons.mpr ⟨hnotMem _ hfind, hcoh.dynTramp_nodup⟩ }))
      · rw [hfind] at h
        have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
        dsimp only at hst; rw [hst]; exact PromStateStep.refl ($st)))

private theorem internDynDispatchTrampoline?_destruct_step (T : Type) [Target T]
    (bundle : PolyBundle) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
    (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
    (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat) (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey) (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (td : PolyTraitDecl)
    (htd : findTraitDecl? bundle tid = .ok td)
    (hcond : (td.langItem == some "Destruct" && methodId == 0) = true)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    PromStateStep st st' := by
  unfold internDynDispatchTrampoline? at h
  rw [htd] at h
  obtain ⟨td', htd', h⟩ := except_bind_ok h
  cases htd'
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ _ jp at h
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat)), jp x = .ok (fnName, rawRecvTy?, st') →
      PromStateStep st st' := by
    intro x hx; dsimp only [jp] at hx; revert hx; dyn_tramp_tail_step st
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, ↓reduceIte] at h
  cases h0 : dynTys[0]? with
  | none => simp (config := { zeta := false }) only [h0] at h; cases h
  | some dyn0 =>
    simp (config := { zeta := false }) only [h0] at h
    cases h1 : dyn0.pointee.layout <;>
      simp (config := { zeta := false }) only [h1] at h <;> try (cases h; done)
    rename_i tn
    cases h2 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
    | none => simp (config := { zeta := false }) only [h2] at h; cases h
    | some vtd =>
      simp (config := { zeta := false }) only [h2] at h
      cases h3 : vtd.dropSlot? with
      | none => simp (config := { zeta := false }) only [h3] at h; cases h
      | some dSlot =>
        simp (config := { zeta := false }) only [h3] at h
        cases h4 : vtd.vtableMethodSlots with
        | some slots =>
          simp (config := { zeta := false }) only [h4] at h
          by_cases h5 : (!slots.contains dSlot) = true
          · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
          · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
            exact hjp _ h
        | none =>
          simp (config := { zeta := false }) only [h4] at h
          by_cases h5 : (!(List.range vtd.methods.length).contains dSlot) = true
          · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
          · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
            exact hjp _ h

private theorem internDynDispatchTrampoline?_method_step (T : Type) [Target T]
    (bundle : PolyBundle) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
    (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
    (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat) (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey) (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (td : PolyTraitDecl)
    (htd : findTraitDecl? bundle tid = .ok td)
    (hcond : ¬(td.langItem == some "Destruct" && methodId == 0) = true)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    PromStateStep st st' := by
  unfold internDynDispatchTrampoline? at h
  rw [htd] at h
  obtain ⟨td', htd', h⟩ := except_bind_ok h
  cases htd'
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ _ jp at h
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat)), jp x = .ok (fnName, rawRecvTy?, st') →
      PromStateStep st st' := by
    intro x hx; dsimp only [jp] at hx; revert hx; dyn_tramp_tail_step st
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, Bool.false_eq_true, ↓reduceIte] at h
  cases h0 : td.vtableMethodMap.find? (fun p => p.1 == methodId) with
  | none => simp (config := { zeta := false }) only [h0] at h; cases h
  | some p =>
    simp (config := { zeta := false }) only [h0] at h
    cases h1 : dynTys[0]? with
    | none =>
      simp (config := { zeta := false }) only [h1] at h
      exact hjp _ h
    | some dyn0 =>
      simp (config := { zeta := false }) only [h1] at h
      cases h2 : dyn0.pointee.layout <;>
        simp (config := { zeta := false }) only [h2] at h <;>
        try exact hjp _ h
      rename_i tn
      by_cases h3 : (tn == ({ raw := mkName tid } : TraitName) && dynSuperPath.isEmpty) = true
      · simp (config := { zeta := false }) only [h3, ↓reduceIte] at h
        exact hjp _ h
      · simp (config := { zeta := false }) only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
        | none => simp (config := { zeta := false }) only [h4] at h; cases h
        | some vtd =>
          simp (config := { zeta := false }) only [h4] at h
          cases h5 : (if (!dynSuperPath.isEmpty) = true then
              resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid
            else
              findSuperTraitSlotPath? bundle vtd.id tid) with
          | none => simp (config := { zeta := false }) only [h5] at h; cases h
          | some spath =>
            simp (config := { zeta := false }) only [h5] at h
            exact hjp _ h

private theorem internDynDispatchTrampoline?_step (T : Type) [Target T]
    (bundle : PolyBundle) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
    (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
    (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat) (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey) (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    PromStateStep st st' := by
  have htd_ex : ∃ td, findTraitDecl? bundle tid = .ok td := by
    unfold internDynDispatchTrampoline? at h
    exact let ⟨td, htd, _⟩ := except_bind_ok h; ⟨td, htd⟩
  obtain ⟨td, htd⟩ := htd_ex
  by_cases hcond : (td.langItem == some "Destruct" && methodId == 0) = true
  · exact internDynDispatchTrampoline?_destruct_step T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st' fnName rawRecvTy? td htd hcond h
  · exact internDynDispatchTrampoline?_method_step T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st' fnName rawRecvTy? td htd hcond h

private theorem internBuiltinSizedVTable?_step (T : Type) [Target T]
    (bundle : PolyBundle) (traitId : Nat) (rSelf : ResolvedTy)
    (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName)
    (h : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st = .ok (vtName, st')) :
    PromStateStep st st' := by
  unfold internBuiltinSizedVTable? at h; dsimp only at h
  split at h
  · cases h; exact PromStateStep.refl st
  · rename_i _ hfind
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    cases hlay : rSelf.pointee.layout <;> rw [hlay] at h <;> try (cases h; done)
    dsimp only at h
    cases hcells : rSelf.pointee.unsafe_cells <;> rw [hcells] at h <;> try (cases h; done)
    dsimp only at h
    cases htd : findTraitDecl? bundle traitId <;> rw [htd] at h <;> try (cases h; done)
    dsimp only at h
    split at h <;> try (cases h; done)
    rename_i res hfor
    cases h
    have hcurStep : PromStateStep st { st with
        builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st.nextVTableId⟩) :: st.builtinSizedVTables
        nextVTableId := st.nextVTableId + 1 } :=
      PromStateStep.of_sameCacheFields
        { MonoState.RawSub.refl st with nextVt_le := Nat.le_succ _, builtin_ext := ⟨[_], rfl⟩ }
        rfl rfl rfl (fun hcoh => PromCacheKeysCoh.cons_builtinSizedVTables hcoh hfind)
    have hloop : PromStateStep _ res.1 :=
      forIn_except_mono _ (fun (a b : MonoState × SpecMap TraitMethodName FnName) => PromStateStep a.1 b.1)
        (fun _ => PromStateStep.refl _) (fun _ _ _ h1 h2 => PromStateStep.trans h1 h2) _
        (fun _ p step hstep => by
          split at hstep
          · cases selfDestructRef? with
            | none => cases hstep
            | some dRef =>
              dsimp only at hstep
              split at hstep <;> try (cases hstep; done)
              cases hstep
              exact ⟨_, rfl, internDropShimForDestruct?_step T bundle traitId rSelf dRef _ _ _ ‹_›⟩
          · cases hstep)
        hfor
    exact PromStateStep.trans hcurStep (PromStateStep.trans hloop
      (PromStateStep.of_sameCacheFields { MonoState.RawSub.refl res.1 with } rfl rfl rfl PromCacheKeysCoh.set_vtables))

private theorem resolveCallee?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (callee : PolyCallee) (st st' : MonoState) (fnName : FnName)
    (h : resolveCallee? T bundle env callee st = .ok (fnName, st')) :
    PromStateStep st st' := by
  unfold resolveCallee? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  split at h
  · have hst := (Prod.mk.inj (Except.ok.inj h)).2
    rw [← hst]; exact internInst_step st _
  · split at h <;> try (cases h; done)
    rename_i r _
    split at h <;> cases h
    exact internDynDispatchTrampoline?_step T bundle _ _ _ _ _ _ _ _ _ _ _ _ _ st r.2.2 r.1 r.2.1 ‹_›
  · have hst := (Prod.mk.inj (Except.ok.inj h)).2
    rw [← hst]; exact internBuiltinCopyClone?_step _ _ st
  · have hst := (Prod.mk.inj (Except.ok.inj h)).2
    rw [← hst]; exact internStaticGlobalGetter?_step _ _ st
  · exact internStaticInitAddr?_step T bundle _ false st st' fnName h
  · cases h

mutual
  private theorem internVTable?_step (T : Type) [Target T] (bundle : PolyBundle)
      (globalId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (h : internVTable? T bundle globalId vtEnv st fuel = .ok (vtName, st')) :
      PromStateStep st st' := by
    cases fuel with
    | zero => unfold internVTable? at h; cases h
    | succ fuel' =>
      rcases internVTable?_cases h with ⟨rfl, _⟩ |
        ⟨vtd, rSelf, sz, al, cells, sdr?, res1, res2, _, _, _, _, hfind, hfor1, hfor2, _, rfl⟩
      · exact PromStateStep.refl _
      · dsimp only
        have hcur : PromStateStep st { st with
            vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st.nextVTableId⟩) :: st.vtableAssigned
            nextVTableId := st.nextVTableId + 1 } :=
          PromStateStep.of_sameCacheFields
            { MonoState.RawSub.refl st with nextVt_le := Nat.le_succ _, vt_ext := ⟨[_], rfl⟩ }
            rfl rfl rfl (fun hcoh => PromCacheKeysCoh.cons_vtableAssigned hcoh hfind)
        have h1 : PromStateStep _ res1.1 :=
          forIn_except_mono _ (fun (a b : MonoState × SpecMap TraitMethodName FnName) => PromStateStep a.1 b.1)
            (fun _ => PromStateStep.refl _) (fun _ _ _ h1 h2 => PromStateStep.trans h1 h2) _
            (fun item p _ hstep => by
              try dsimp only at hstep
              obtain ⟨r, hr, hstep⟩ := except_bind_ok hstep
              cases hstep
              exact ⟨_, rfl, resolveCallee?_step T bundle vtEnv (.Fun item.2) p.1 r.2 r.1 hr⟩)
            hfor1
        have h2 : PromStateStep res1.1 res2.1 :=
          forIn_except_mono _ (fun (a b : MonoState × SpecMap TraitMethodName FnName) => PromStateStep a.1 b.1)
            (fun _ => PromStateStep.refl _) (fun _ _ _ h1 h2 => PromStateStep.trans h1 h2) _
            (fun ss p _ hstep => by
              try dsimp only at hstep
              split at hstep
              · obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
                obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
                obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
                obtain ⟨r, hr, hstep⟩ := except_bind_ok hstep
                cases hstep
                exact ⟨_, rfl, PromStateStep.trans
                  (internVTable?_step T bundle _ _ p.1 r.2 r.1 fuel' hr)
                  (internSuperVTableGetter?_step r.1 ss.superTraitId r.2)⟩
              · obtain ⟨rt, _, hstep⟩ := except_bind_ok hstep
                cases rt with
                | Impl sImplId sImplTys sImplConsts sImplTrs =>
                  dsimp only at hstep
                  obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
                  split at hstep
                  · obtain ⟨r, hr, hstep⟩ := except_bind_ok hstep
                    cases hstep
                    exact ⟨_, rfl, PromStateStep.trans
                      (internVTable?_step T bundle _ _ p.1 r.2 r.1 fuel' hr)
                      (internSuperVTableGetter?_step r.1 ss.superTraitId r.2)⟩
                  · obtain ⟨r, hr, hstep⟩ := except_bind_ok hstep
                    cases hstep
                    exact ⟨_, rfl, PromStateStep.trans
                      (internSynthesizedVTable?_step T bundle _ _ p.1 r.2 r.1 fuel' hr)
                      (internSuperVTableGetter?_step r.1 ss.superTraitId r.2)⟩
                | Builtin sTid _ _ =>
                  dsimp only at hstep
                  obtain ⟨r, hr, hstep⟩ := except_bind_ok hstep
                  cases hstep
                  exact ⟨_, rfl, PromStateStep.trans
                    (internBuiltinSizedVTable?_step T bundle _ _ _ p.1 r.2 r.1 hr)
                    (internSuperVTableGetter?_step r.1 ss.superTraitId r.2)⟩
                | _ =>
                  simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hstep
                  cases hstep)
            hfor2
        exact PromStateStep.trans hcur (PromStateStep.trans h1 (PromStateStep.trans h2
          (PromStateStep.of_sameCacheFields { MonoState.RawSub.refl res2.1 with } rfl rfl rfl PromCacheKeysCoh.set_vtables)))

  private theorem internSynthesizedVTable?_step (T : Type) [Target T]
      (bundle : PolyBundle) (implId : Nat) (vtEnv : MonoEnv) (st st' : MonoState)
      (vtName : VTableName) (fuel : Nat)
      (h : internSynthesizedVTable? T bundle implId vtEnv st fuel = .ok (vtName, st')) :
      PromStateStep st st' := by
    cases fuel with
    | zero => unfold internSynthesizedVTable? at h; cases h
    | succ fuel' =>
      rcases internSynthesizedVTable?_cases h with ⟨rfl, _⟩ |
        ⟨timpl, td, selfPolyTy, rSelf, sz, al, cells, sdr?, res, _, _, _, _, _, _, hfind, hfor, _, rfl⟩
      · exact PromStateStep.refl _
      · dsimp only
        have hcur : PromStateStep st { st with
            synthVTables := ((implId, vtEnv), ⟨mkName st.nextVTableId⟩) :: st.synthVTables
            nextVTableId := st.nextVTableId + 1 } :=
          PromStateStep.of_sameCacheFields
            { MonoState.RawSub.refl st with nextVt_le := Nat.le_succ _, synth_ext := ⟨[_], rfl⟩ }
            rfl rfl rfl (fun hcoh => PromCacheKeysCoh.cons_synthVTables hcoh hfind)
        have hloop := forIn_except_mono _ (fun (a b : MonoState × SpecMap TraitMethodName FnName) => PromStateStep a.1 b.1)
          (fun _ => PromStateStep.refl _) (fun _ _ _ h1 h2 => PromStateStep.trans h1 h2) _
          (fun slotIdx p _ hstep => by
            try dsimp only at hstep
            split at hstep
            · split at hstep <;> try (cases hstep; done)
              obtain ⟨v, hv, hstep⟩ := except_bind_ok hstep
              cases hstep
              exact ⟨_, rfl, internVTableMethodShim?_step T bundle _ _ vtEnv _ p.1 _ _ hv⟩
            · split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨v, hv, hstep⟩ := except_bind_ok hstep
                cases hstep
                exact ⟨_, rfl, internVTableMethodShim?_step T bundle _ _ vtEnv _ p.1 _ _ hv⟩
              · split at hstep
                · cases sdr? with
                  | none => cases hstep
                  | some dRef =>
                    dsimp only at hstep
                    obtain ⟨v, hv, hstep⟩ := except_bind_ok hstep
                    cases hstep
                    exact ⟨_, rfl, internDropShimForDestruct?_step T bundle _ _ _ p.1 _ _ hv⟩
                · split at hstep <;> try (cases hstep; done)
                  split at hstep <;> try (cases hstep; done)
                  obtain ⟨rt, _, hstep⟩ := except_bind_ok hstep
                  cases rt with
                  | Impl sImplId sImplTys sImplConsts sImplTrs =>
                    dsimp only at hstep
                    obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
                    split at hstep
                    · obtain ⟨v, hv, hstep⟩ := except_bind_ok hstep
                      cases hstep
                      exact ⟨_, rfl, PromStateStep.trans
                        (internVTable?_step T bundle _ _ p.1 v.2 v.1 fuel' hv)
                        (internSuperVTableGetter?_step v.1 _ v.2)⟩
                    · obtain ⟨v, hv, hstep⟩ := except_bind_ok hstep
                      cases hstep
                      exact ⟨_, rfl, PromStateStep.trans
                        (internSynthesizedVTable?_step T bundle _ _ p.1 v.2 v.1 fuel' hv)
                        (internSuperVTableGetter?_step v.1 _ v.2)⟩
                  | Builtin sTid _ _ =>
                    dsimp only at hstep
                    obtain ⟨v, hv, hstep⟩ := except_bind_ok hstep
                    cases hstep
                    exact ⟨_, rfl, PromStateStep.trans
                      (internBuiltinSizedVTable?_step T bundle _ _ _ p.1 v.2 v.1 hv)
                      (internSuperVTableGetter?_step v.1 _ v.2)⟩
                  | _ =>
                    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hstep
                    cases hstep)
          hfor
        exact PromStateStep.trans hcur (PromStateStep.trans hloop
          (PromStateStep.of_sameCacheFields { MonoState.RawSub.refl res.1 with } rfl rfl rfl PromCacheKeysCoh.set_vtables))
end

private theorem lowerConst?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (c : PolyConst) (expectedTy : Ty) (st st' : MonoState) (ve : ValueExpr)
    (h : lowerConst? T bundle env c expectedTy st = .ok (ve, st')) :
    PromStateStep st st' := by
  cases c with
  | Bool _ | PtrNoProvenance _ => unfold lowerConst? at h; cases h; exact PromStateStep.refl st
  | TypeId _ | Unsupported _ => unfold lowerConst? at h; cases h
  | Int _ _ => unfold lowerConst? at h; dsimp only at h; split at h <;> (cases h; exact PromStateStep.refl st)
  | Var _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> (cases h; exact PromStateStep.refl st)
  | SizeOf _ | AlignOf _ | OffsetOf _ _ _ =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    cases h; exact PromStateStep.refl st
  | FnPtr _ _ _ _ | TraitFnPtr _ _ _ _ _ =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _
    cases h; exact resolveCallee?_step T bundle env _ st r.2 r.1 ‹_›
  | GlobalRef declId _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h
    · split at h
      · cases h
      · split at h <;> cases h; exact markGlobalUsed_step st declId
    · split at h <;> cases h; exact markGlobalUsed_step st declId
  | VTablePtr globalId _ _ _ _ =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact internVTable?_step T bundle globalId _ st r.2 r.1 _ ‹_›
  | TraitVTablePtr trId _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    split at h
    · split at h <;> try (cases h; done)
      split at h
      · split at h <;> try (cases h; done)
        rename_i r _; cases h; exact internVTable?_step T bundle _ _ st r.2 r.1 _ ‹_›
      · split at h <;> try (cases h; done)
        rename_i r _; cases h; exact internSynthesizedVTable?_step T bundle _ _ st r.2 r.1 _ ‹_›
    · cases h
    · cases h
  | TraitConst trId cid =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    split at h
    · split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · split at h
        · split at h <;> (cases h; exact PromStateStep.refl st)
        · cases h
      · split at h
        · cases h
        · cases h; exact markGlobalUsed_step st _
    · cases h
    · cases h

mutual
  private theorem lowerPlaceCore?_step (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (p : PolyPlaceExpr) (st st' : MonoState) (pe : PlaceExpr)
      (tree : PointeeOnlyTree) (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {}) (allowPointeeOnly : Bool := false)
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (h : lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals allowPointeeOnly localTrees = .ok (pe, tree, st')) :
      PromStateStep st st' := by
    cases p with
    | Local _ =>
      unfold lowerPlaceCore? at h; dsimp only at h
      split at h <;> (cases h; exact PromStateStep.refl st)
    | Global declId _ _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · cases h; exact markGlobalUsed_step st declId
      · split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        rename_i r _; cases h
        exact PromStateStep.trans
          (lowerConst?_step T bundle { tyArgs := [], constArgs := [], traitArgs := [] } _ _ st r.2 r.1 ‹_›)
          (markGlobalUsed_step r.2 declId)
    | Deref operand _ =>
      unfold lowerPlaceCore? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _; split at h <;> try (cases h; done)
      cases h; exact lowerValue?_step T bundle env operand st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Field root _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r _; split at h <;> try (cases h; done)
      all_goals (split at h <;> try (cases h; done))
      all_goals (cases h; exact lowerPlaceCore?_step T bundle env root st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees ‹_›)
    | Index root index =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r1 _; split at h <;> try (cases h; done)
      rename_i r2 _; split at h <;> try (cases h; done)
      all_goals (try (split at h <;> try (cases h; done)))
      all_goals
        (cases h
         exact PromStateStep.trans
           (lowerPlaceCore?_step T bundle env root st r1.2.2 r1.1 r1.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees ‹_›)
           (lowerValue?_step T bundle env index r1.2.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›))
    | Downcast root _ _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r _; split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      all_goals (try (split at h <;> try (cases h; done)))
      all_goals (cases h; exact lowerPlaceCore?_step T bundle env root st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees ‹_›)
  termination_by structural p

  private theorem lowerValueList?_step (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (vs : List PolyValueExpr) (st st' : MonoState) (ves : List ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (h : lowerValueList? T bundle env vs st promotedSubs noRetagLocals localTrees = .ok (ves, st')) :
      PromStateStep st st' := by
    cases vs with
    | nil => unfold lowerValueList? at h; cases h; exact PromStateStep.refl st
    | cons v rest =>
      unfold lowerValueList? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r1 _; split at h <;> try (cases h; done)
      rename_i r2 _; cases h
      exact PromStateStep.trans
        (lowerValue?_step T bundle env v st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
        (lowerValueList?_step T bundle env rest r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
  termination_by structural vs

  private theorem lowerValue?_step (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (v : PolyValueExpr) (st st' : MonoState) (ve : ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (h : lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees = .ok (ve, st')) :
      PromStateStep st st' := by
    cases v with
    | Constant c pty =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i mTy _
      split at h
      · split at h <;> cases h; exact PromStateStep.refl st
      · split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> cases h; exact PromStateStep.refl st
      · cases h; exact PromStateStep.refl st
      · cases h; exact PromStateStep.refl st
      · exact lowerConst?_step T bundle env c mTy st st' ve h
    | Tuple elems _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i r _; cases h
      exact lowerValueList?_step T bundle env elems st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Repeat val _ _ =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · cases h
      · split at h <;> try (cases h; done)
        rename_i r _; cases h
        exact lowerValue?_step T bundle env val st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Union _ expr _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i r _; cases h
      exact lowerValue?_step T bundle env expr st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Variant _ _ data _ =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      cases data with
      | Tuple elems _ =>
        dsimp only at h
        split at h <;> try (cases h; done)
        rename_i r1 _
        have hsub := lowerValueList?_step T bundle env elems st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›
        have hst : st' = r1.2 := (congrArg Prod.snd (Except.ok.inj h)).symm
        rw [hst]; exact hsub
      | _ =>
        try dsimp only at h
        split at h <;> try (cases h; done)
        rename_i r1 _
        have hsub := lowerValue?_step T bundle env _ st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›
        have hst : st' = r1.2 := (congrArg Prod.snd (Except.ok.inj h)).symm
        rw [hst]; exact hsub
    | GetDiscriminant place _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h
      · split at h <;> try (cases h; done)
        split at h <;> (cases h; exact lowerPlaceCore?_step T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›)
      · split at h <;> (cases h; exact lowerPlaceCore?_step T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›)
    | Load place =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _; cases h
      exact lowerPlaceCore?_step T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›
    | AddrOf target _ =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> (cases h; exact lowerPlaceCore?_step T bundle env target st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals true localTrees ‹_›)
    | UnOp _ operand =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _; split at h <;> try (cases h; done)
      cases h; exact lowerValue?_step T bundle env operand st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | BinOp _ left right =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r1 _; split at h <;> try (cases h; done)
      rename_i r2 _; split at h <;> try (cases h; done)
      cases h
      exact PromStateStep.trans
        (lowerValue?_step T bundle env left st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
        (lowerValue?_step T bundle env right r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
    | SizeOf _ | AlignOf _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      cases h; exact PromStateStep.refl st
  termination_by structural v
end

private theorem lowerPlace?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (p : PolyPlaceExpr) (st st' : MonoState) (pe : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees = .ok (pe, st')) :
    PromStateStep st st' := by
  unfold lowerPlace? at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try (cases h; done)
  rename_i r _; cases h
  exact lowerPlaceCore?_step T bundle env p st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›

private theorem lowerStmt?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (stmt : PolyStatement) (st st' : MonoState) (ms : Statement)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerStmt? T bundle env stmt st promotedSubs noRetagLocals localTrees = .ok (ms, st')) :
    PromStateStep st st' := by
  cases stmt with
  | Assign dest src =>
    unfold lowerStmt? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _; split at h <;> try (cases h; done)
    rename_i r2 _; cases h
    exact PromStateStep.trans
      (lowerPlace?_step T bundle env dest st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
      (lowerValue?_step T bundle env src r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
  | PlaceMention p | Validate p _ | Deinit p =>
    unfold lowerStmt? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact lowerPlace?_step T bundle env p st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  | SetDiscriminant dest _ _ =>
    unfold lowerStmt? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; split at h <;> try (cases h; done)
    cases h; exact lowerPlace?_step T bundle env dest st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  | StorageLive _ | StorageDead _ =>
    unfold lowerStmt? at h; cases h; exact PromStateStep.refl st

private theorem lowerArg?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (arg : PolyArgumentExpr) (st st' : MonoState) (ma : ArgumentExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerArg? T bundle env arg st promotedSubs noRetagLocals localTrees = .ok (ma, st')) :
    PromStateStep st st' := by
  cases arg with
  | ByValue v =>
    unfold lowerArg? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact lowerValue?_step T bundle env v st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  | InPlace p =>
    unfold lowerArg? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact lowerPlace?_step T bundle env p st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›

private theorem lowerArgsAndRet?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
    (st st' : MonoState) (mArgs : List ArgumentExpr) (mRet : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localTrees = .ok (mArgs, mRet, st')) :
    PromStateStep st st' := by
  unfold lowerArgsAndRet? at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try (cases h; done)
  rename_i res hfor
  split at h <;> try (cases h; done)
  rename_i r _
  have h1 : PromStateStep st res.1 :=
    forIn_except_mono _ (fun (a b : MonoState × List ArgumentExpr) => PromStateStep a.1 b.1)
      (fun _ => PromStateStep.refl _) (fun _ _ _ h1 h2 => PromStateStep.trans h1 h2) _
      (fun a p _ hstep => by
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        rename_i r0 _; cases hstep
        exact ⟨_, rfl, lowerArg?_step T bundle env a p.1 r0.2 r0.1 promotedSubs noRetagLocals localTrees ‹_›⟩)
      hfor
  have h2 := lowerPlace?_step T bundle env ret res.1 r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  cases h; exact PromStateStep.trans h1 h2

private theorem lowerResolvedCall?_step (T : Type) [Target T] (bundle : PolyBundle)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt unwindOpt : Option BbName) (st st' : MonoState) (mt : Terminator)
    (inStaticInit : Bool := false) (calleeCyclicArgs : List Nat := [])
    (cyclicGids : List Nat := []) (cyclicGraph? : Option StaticDepGraph := none)
    (h : lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet nextOpt unwindOpt st
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st')) :
    PromStateStep st st' := by
  cases resolvedCallee with
  | noopDestruct =>
    unfold lowerResolvedCall? at h
    dsimp only at h
    split at h <;> (cases h; exact PromStateStep.refl st)
  | mono key =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h; exact internInst_step st _
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    unfold lowerResolvedCall? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    have hsub := internDynDispatchTrampoline?_step T bundle _ _ _ _ _ _ _ _ _ _ _ _ _
      st r1.2.2 r1.1 r1.2.1 ‹_›
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h; exact hsub
    · split at h
      · cases h; exact hsub
      · cases h
  | builtinCopyClone isCloneFrom rSelf =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h; exact internBuiltinCopyClone?_step _ _ st
  | staticGlobalGetter gid gTy =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h; exact internStaticGlobalGetter?_step _ _ st
  | staticInitAddr gid =>
    unfold lowerResolvedCall? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact internStaticInitAddr?_step T bundle _ inStaticInit st r.2 r.1 ‹_›

private theorem lowerTerm?_step (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (term : PolyTerminator) (st st' : MonoState) (mt : Terminator)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (inStaticInit : Bool := false)
    (noRetagLocals : Std.HashSet Nat := {})
    (cyclicGids : List Nat := [])
    {cyclicGraph?}
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerTerm? T bundle env term st promotedSubs inStaticInit noRetagLocals cyclicGids cyclicGraph? localTrees = .ok (mt, st')) :
    PromStateStep st st' := by
  cases term with
  | Goto _ | Return | Unreachable | StopUnwind _ | ResumeUnwind =>
    unfold lowerTerm? at h; cases h; exact PromStateStep.refl st
  | Drop _ _ _ _ _ _ _ _ =>
    unfold lowerTerm? at h
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    cases h
  | Switch val _ _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _; try dsimp only at h
    split at h <;> try (cases h; done)
    cases h; exact lowerValue?_step T bundle env val st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›
  | Intrinsic _ args ret _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _; split at h <;> try (cases h; done)
    rename_i r2 _; cases h
    exact PromStateStep.trans
      (lowerValueList?_step T bundle env args st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
      (lowerPlace?_step T bundle env ret r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
  | Call callee _ args ret _ _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    split at h
    · split at h <;> (cases h; exact PromStateStep.refl st)
    · try dsimp only at h
      split at h <;> try (cases h; done)
      rename_i r _
      exact PromStateStep.trans
        (lowerArgsAndRet?_step T bundle env args ret st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals localTrees ‹_›)
        (lowerResolvedCall?_step T bundle _ _ _ _ _ _ r.2.2 st' mt inStaticInit _ cyclicGids cyclicGraph? h)
  | CallIndirect fnVal _ args ret _ _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _; split at h <;> try (cases h; done)
    rename_i r2 _
    have hsub := PromStateStep.trans
      (lowerValue?_step T bundle env fnVal st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
      (lowerArgsAndRet?_step T bundle env args ret r1.2 r2.2.2 r2.1 r2.2.1 promotedSubs noRetagLocals localTrees ‹_›)
    cases h; exact hsub
  | StartUnwind payload _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact lowerValue?_step T bundle env payload st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›

private theorem prom_subs_loop_step {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {pf : PolyFunction} {cur0 : MonoState}
    {resProm : MonoState × List (Nat × GlobalName × Ty)}
    (hfor : forIn pf.promotedLocals (cur0, ([] : List (Nat × GlobalName × Ty)))
      (fun (p : Nat × PolyTyId) (__s : MonoState × List (Nat × GlobalName × Ty)) => do
        let rPt ← resolvePoly? T bundle env p.2
        match rPt.ty.layout? T with
        | some (.Sized sz al) =>
          let bufId := __s.1.nextPromotedGlobalId
          let bufName : GlobalName := ⟨mkName bufId⟩
          let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          pure (ForInStep.yield ({ __s.1 with
            nextPromotedGlobalId := bufId + 1
            promotedGlobals := (bufName, bufGlobal) :: __s.1.promotedGlobals },
            (p.1, bufName, rPt.ty) :: __s.2))
        | _ => throw s!"promoted local #{p.1} in `{pf.name}` is not sized: {repr rPt.ty}") = .ok resProm) :
    PromStateStep cur0 resProm.1 ∧ resProm.1.staticInitData = cur0.staticInitData := by
  exact forIn_except_mono _ (fun (a b : MonoState × List (Nat × GlobalName × Ty)) =>
      PromStateStep a.1 b.1 ∧ b.1.staticInitData = a.1.staticInitData)
    (fun _ => ⟨PromStateStep.refl _, rfl⟩)
    (fun _ _ _ h1 h2 => ⟨PromStateStep.trans h1.1 h2.1, h2.2.trans h1.2⟩) _
    (fun _ a b hs => by
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at hs
      split at hs <;> try (cases hs; done)
      split at hs <;> try (cases hs; done)
      cases hs
      refine ⟨_, rfl, PromStateStep.of_sameCacheFields ?_ rfl rfl rfl (fun hcoh => { hcoh with }), rfl⟩
      exact {
        MonoState.RawSub.refl a.1 with
        nextProm_le := Nat.le_succ _
        promoted_ext := ⟨[_], rfl⟩
        promoted_new := fun q hq => by
          dsimp only at hq; simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inr ⟨a.1.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
          · exact Or.inl hq
      })
    hfor

private theorem prom_disc_places_loop {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {localTrees : List (Nat × PointeeOnlyTree)}
    {stFinal : MonoState} (hembFinal : MonoTables.Embedded stFinal prog tbl)
    (stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement)))
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    (dps : List PolyPlaceExpr) (sCur finalSt : MonoState) (accStmts finalStmts : List Statement)
    (hcohCur : PromCacheKeysCoh sCur)
    (hrawEnd : MonoState.RawSub finalSt stFinal)
    (hfor : forIn dps (sCur, accStmts) stepDp = .ok (finalSt, finalStmts)) :
    ∃ suf, finalStmts = accStmts ++ suf ∧
      PromDiscPlacesRel T bundle prog tbl env promotedSubs localTrees sCur dps suf finalSt ∧
      PromStateStep sCur finalSt ∧
      PromCacheKeysCoh finalSt := by
  induction dps generalizing sCur accStmts with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
    rcases hfor with ⟨rfl, rfl⟩
    exact ⟨[], (List.append_nil _).symm, PromDiscPlacesRel.nil sCur hcohCur, PromStateStep.refl sCur, hcohCur⟩
  | cons dp rest ih =>
    rw [List.forIn_cons] at hfor
    obtain ⟨st', hst, hfor⟩ := except_bind_ok hfor
    obtain ⟨mDp, stD, rfl, hlp⟩ := hstepDp dp (sCur, accStmts) st' hst
    dsimp only at hfor
    have hstep1 := lowerPlace?_step T bundle env dp sCur stD mDp promotedSubs {} localTrees hlp
    have hrestRaw : MonoState.RawSub stD finalSt :=
      forIn_except_mono rest (fun a b => MonoState.RawSub a.1 b.1)
        (fun a => MonoState.RawSub.refl a.1) (fun _ _ _ => MonoState.RawSub.trans)
        stepDp (fun x a b h => by
          obtain ⟨m', s', rfl, hl'⟩ := hstepDp x a b h
          exact ⟨(s', a.2 ++ [.PlaceMention m']), rfl,
            (lowerPlace?_step T bundle env x a.1 s' m' promotedSubs {} localTrees hl').1⟩) hfor
    have hcoh1 : PromCacheKeysCoh stD := hstep1.2.2.1 hcohCur
    have hemb1 : PromRawEmbedded stD prog tbl :=
      PromRawEmbedded.of_embedded (MonoState.RawSub.trans hrestRaw hrawEnd) hembFinal
    rcases ih stD (accStmts ++ [.PlaceMention mDp]) hcoh1 hfor with ⟨suf, hEq, hrel, hrestStep, hcohEnd⟩
    exact ⟨.PlaceMention mDp :: suf, by rw [hEq, List.append_assoc, List.singleton_append],
      PromDiscPlacesRel.cons hlp hemb1 hcohCur hcoh1 hrel,
      PromStateStep.trans hstep1 hrestStep, hcohEnd⟩

private theorem prom_disc_places_loop_raw {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {promotedSubs : List (Nat × GlobalName × Ty)}
    {localTrees : List (Nat × PointeeOnlyTree)}
    (stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement)))
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    (dps : List PolyPlaceExpr) (sCur finalSt : MonoState) (accStmts finalStmts : List Statement)
    (hfor : forIn dps (sCur, accStmts) stepDp = .ok (finalSt, finalStmts)) :
    PromStateStep sCur finalSt :=
  forIn_except_mono dps (fun a b => PromStateStep a.1 b.1)
    (fun a => PromStateStep.refl a.1) (fun _ _ _ => PromStateStep.trans)
    stepDp (fun dp q st h => by
      obtain ⟨mDp, stD, rfl, hlp⟩ := hstepDp dp q st h
      exact ⟨_, rfl, lowerPlace?_step T bundle env dp q.1 stD mDp promotedSubs {} localTrees hlp⟩) hfor

private theorem prom_stmts_loop {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {curLocals : SpecMap LocalName Ty}
    {promotedSubs : List (Nat × GlobalName × Ty)} {localTrees : List (Nat × PointeeOnlyTree)}
    {stFinal : MonoState} (_hembFinal : MonoTables.Embedded stFinal prog tbl)
    (step : PolyStatement → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement)))
    (hstep : ∀ s q st', step s q = .ok st' →
      ∃ q', st' = .yield q' ∧ PromStateStep q.1 q'.1 ∧
        ∃ suf, q'.2 = q.2 ++ suf ∧
          (PromCacheKeysCoh q.1 → MonoState.RawSub q'.1 stFinal →
            PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees q.1 [s] suf q'.1))
    (ps : List PolyStatement) (sCur finalSt : MonoState) (accStmts finalStmts : List Statement)
    (hcohCur : PromCacheKeysCoh sCur)
    (hrawEnd : MonoState.RawSub finalSt stFinal)
    (hfor : forIn ps (sCur, accStmts) step = .ok (finalSt, finalStmts)) :
    ∃ suf, finalStmts = accStmts ++ suf ∧
      PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees sCur ps suf finalSt ∧
      PromCacheKeysCoh finalSt := by
  induction ps generalizing sCur accStmts with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
    rcases hfor with ⟨rfl, rfl⟩
    exact ⟨[], (List.append_nil _).symm, PromStmtListRel.nil sCur hcohCur, hcohCur⟩
  | cons s rest ih =>
    rw [List.forIn_cons] at hfor
    obtain ⟨st', hst, hfor⟩ := except_bind_ok hfor
    rcases hstep s (sCur, accStmts) st' hst with ⟨q', rfl, hstep1, suf1, hq2, hrel1⟩
    dsimp only at hfor
    have hrestRaw : MonoState.RawSub q'.1 finalSt :=
      forIn_except_mono rest (fun a b => MonoState.RawSub a.1 b.1)
        (fun a => MonoState.RawSub.refl a.1) (fun _ _ _ => MonoState.RawSub.trans)
        step (fun x a b h => by
          rcases hstep x a b h with ⟨y, rfl, hsub, _⟩; exact ⟨y, rfl, hsub.1⟩) hfor
    have hcoh1 : PromCacheKeysCoh q'.1 := hstep1.2.2.1 hcohCur
    have hrelOne := hrel1 hcohCur (MonoState.RawSub.trans hrestRaw hrawEnd)
    rcases ih q'.1 q'.2 hcoh1 hfor with ⟨suf2, hEq2, hrel2, hcohEnd⟩
    have hjoin : ∀ (a b : List Statement) (s0 s1 s2 : MonoState),
        PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees s0 [s] a s1 →
        PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees s1 rest b s2 →
        PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees s0 (s :: rest) (a ++ b) s2 := by
      intro a b s0 s1 s2 h1 h2
      cases h1 with
      | skip hsk hnil =>
        cases hnil
        exact PromStmtListRel.skip hsk h2
      | emit hkeep hnotNonEnum hdpsSum hdps hls hemb1 hc0 hc1 hnil =>
        cases hnil
        rw [List.append_assoc, List.cons_append]
        exact PromStmtListRel.emit hkeep hnotNonEnum hdpsSum hdps hls hemb1 hc0 hc1 h2
      | emitEnumDiscCast hpt hdpsSum hdps hdest hpe hne hplace hemb1 hemb2 hc0 hc1 hc2 hnil =>
        cases hnil
        rw [List.append_assoc, List.cons_append]
        exact PromStmtListRel.emitEnumDiscCast hpt hdpsSum hdps hdest hpe hne hplace hemb1 hemb2 hc0 hc1 hc2 h2
      | emitNonEnumDisc hpt hne hdpsSum hdps hdest hmval hemb1 hc0 hc1 hnil =>
        cases hnil
        rw [List.append_assoc, List.cons_append]
        exact PromStmtListRel.emitNonEnumDisc hpt hne hdpsSum hdps hdest hmval hemb1 hc0 hc1 h2
    exact ⟨suf1 ++ suf2, by rw [hEq2, hq2, List.append_assoc],
      hjoin suf1 suf2 sCur q'.1 finalSt hrelOne hrel2, hcohEnd⟩

private theorem prom_blk_body_wf {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {blocks : List (Nat × PolyBasicBlock)}
    {loc0 locFinal : SpecMap LocalName Ty} {cur0 curFinal : MonoState}
    {nl0 nlFinal nb0 nbFinal : Nat} {blks0 blksFinal : SpecMap BbName BasicBlock}
    {stFinal : MonoState}
    (step : Nat × PolyBasicBlock →
      SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock →
      Except String (ForInStep (SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock)))
    (hcoh0 : PromCacheKeysCoh cur0)
    (hsort0 : (blks0.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt))
    (hrawAfter : MonoState.RawSub curFinal stFinal)
    (_hemb : MonoTables.Embedded stFinal prog tbl)
    (hstep : ∀ x p st, step x p = .ok st →
      ∃ p', st = .yield p' ∧
        PromStateStep p.2.1 p'.2.1 ∧
        (PromCacheKeysCoh p.2.1 → MonoState.RawSub p'.2.1 stFinal →
          PromBlockInst T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
            x.1 x.2 p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p'.1 p'.2.2.1 p'.2.2.2.1 p'.2.2.2.2 ∧
          PromCacheKeysCoh p'.2.1) ∧
        ((p.2.2.2.2.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt) →
          (p'.2.2.2.2.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt)))
    (hforOuter : forIn blocks (loc0, cur0, nl0, nb0, blks0) step =
      .ok (locFinal, curFinal, nlFinal, nbFinal, blksFinal)) :
    PromStateStep cur0 curFinal ∧
    PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf blocks
      loc0 nl0 nb0 blks0 locFinal nlFinal nbFinal blksFinal ∧
    (blksFinal.entries.map Prod.fst).Nodup := by
  have hblocksStep : PromStateStep cur0 curFinal :=
    forIn_except_mono blocks (fun a b => PromStateStep a.2.1 b.2.1)
      (fun a => PromStateStep.refl a.2.1) (fun _ _ _ => PromStateStep.trans)
      step (fun x p st hst => by
        obtain ⟨p', rfl, hp, _⟩ := hstep x p st hst
        exact ⟨p', rfl, hp⟩) hforOuter
  have hwf : ∀ (xs : List (Nat × PolyBasicBlock))
      (locA : SpecMap LocalName Ty) (curA : MonoState) (nlA nbA : Nat)
      (blksA : SpecMap BbName BasicBlock),
      PromCacheKeysCoh curA →
      forIn xs (locA, curA, nlA, nbA, blksA) step = .ok (locFinal, curFinal, nlFinal, nbFinal, blksFinal) →
      PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf xs
        locA nlA nbA blksA locFinal nlFinal nbFinal blksFinal := by
    intro xs
    induction xs with
    | nil =>
      intro locA curA nlA nbA blksA _ hy
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hy
      rcases hy with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact PromBlocksWf.nil locA nlA nbA blksA
    | cons x rest ih =>
      intro locA curA nlA nbA blksA hcohA hy
      rw [List.forIn_cons] at hy
      obtain ⟨st', hst, hy⟩ := except_bind_ok hy
      obtain ⟨p', rfl, _, hblkFn, _⟩ := hstep x (locA, curA, nlA, nbA, blksA) st' hst
      dsimp only at hy
      have hrestRaw : MonoState.RawSub p'.2.1 curFinal :=
        forIn_except_mono rest (fun a b => MonoState.RawSub a.2.1 b.2.1)
          (fun a => MonoState.RawSub.refl a.2.1) (fun _ _ _ => MonoState.RawSub.trans)
          step (fun y q s hy' => by
            obtain ⟨q', rfl, hp', _⟩ := hstep y q s hy'
            exact ⟨q', rfl, hp'.1⟩) hy
      have ⟨hinst, hcoh'⟩ := hblkFn hcohA (MonoState.RawSub.trans hrestRaw hrawAfter)
      exact PromBlocksWf.cons hinst (ih p'.1 p'.2.1 p'.2.2.1 p'.2.2.2.1 p'.2.2.2.2 hcoh' hy)
  have hentNd : (blksFinal.entries.map Prod.fst).Nodup := by
    refine specMap_sorted_nodup blksFinal ?_
    exact forIn_except_mono blocks
      (fun a b => (a.2.2.2.2.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt) →
        (b.2.2.2.2.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt))
      (fun _ hs => hs) (fun _ _ _ h1 h2 hs => h2 (h1 hs)) _
      (fun x p st hst => by
        obtain ⟨p', rfl, _, _, hsort⟩ := hstep x p st hst
        exact ⟨p', rfl, hsort⟩)
      hforOuter hsort0
  exact ⟨hblocksStep, hwf blocks loc0 cur0 nl0 nb0 blks0 hcoh0 hforOuter, hentNd⟩

private theorem foldl_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem foldl_max_fst_ge {α : Type} (xs : List (Nat × α)) (a : Nat) :
    a ≤ xs.foldl (fun m p => max m p.1) a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left a x.1) (ih (max a x.1))

private theorem promTermStep_nl_nb_mono {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {term : PolyTerminator} {blkKind : BbKind}
    {loc0 loc1 : SpecMap LocalName Ty} {nl0 nl1 nb0 nb1 : Nat}
    {blks0 blks1 : SpecMap BbName BasicBlock} {s0 s1 : MonoState}
    {termStmts : List Statement} {mTerm : Terminator}
    (h : PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
      term blkKind loc0 nl0 nb0 blks0 s0 termStmts mTerm loc1 nl1 nb1 blks1 s1) :
    nl0 ≤ nl1 ∧ nb0 ≤ nb1 ∧
    (∀ k < nl0, nl1 < UInt32.size → loc1.get ⟨mkName k⟩ = loc0.get ⟨mkName k⟩) := by
  cases h with
  | dropNoop => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  | dropCallNoStage _ _ _ _ _ _ _ _ _ hUw _ _ _ =>
    refine ⟨Nat.le_succ _, ?_, fun k hk hlt => ?_⟩
    · rcases hUw with ⟨_, _, hnb, _⟩ | ⟨_, _, _, hnb, _⟩ <;> omega
    · have hne : (⟨mkName nl0⟩ : LocalName) ≠ ⟨mkName k⟩ := fun h =>
        Nat.ne_of_lt hk (mkName_inj (Nat.lt_trans hk (Nat.lt_trans (Nat.lt_succ_self _) hlt))
          (Nat.lt_trans (Nat.lt_succ_self _) hlt) (congrArg LocalName.raw h.symm))
      rw [specMap_get_insert_ne _ hne]
  | dropCallStage _ _ _ _ _ _ _ _ _ _ _ _ hUw _ _ _ =>
    refine ⟨by omega, ?_, fun k hk hlt => ?_⟩
    · rcases hUw with ⟨_, _, hnb, _⟩ | ⟨_, _, _, hnb, _⟩ <;> omega
    · have hne1 : (⟨mkName (nl0 + 1)⟩ : LocalName) ≠ ⟨mkName k⟩ := fun h =>
        (by omega : k ≠ nl0 + 1) (mkName_inj (Nat.lt_trans hk (by omega)) (by omega : nl0 + 1 < UInt32.size) (congrArg LocalName.raw h.symm))
      have hne0 : (⟨mkName nl0⟩ : LocalName) ≠ ⟨mkName k⟩ := fun h =>
        (by omega : k ≠ nl0) (mkName_inj (Nat.lt_trans hk (by omega)) (by omega : nl0 < UInt32.size) (congrArg LocalName.raw h.symm))
      rw [specMap_get_insert_ne _ hne1, specMap_get_insert_ne _ hne0]
  | callElideSome => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  | callElideNone => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  | other => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem promBlocksWf_nl_nb_ret {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {blocks : List (Nat × PolyBasicBlock)}
    {loc0 loc1 : SpecMap LocalName Ty} {nl0 nl1 nb0 nb1 : Nat}
    {blks0 blks1 : SpecMap BbName BasicBlock}
    (h : PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
      blocks loc0 nl0 nb0 blks0 loc1 nl1 nb1 blks1) :
    nl0 ≤ nl1 ∧ nb0 ≤ nb1 ∧
    (∀ k < nl0, nl1 < UInt32.size → loc1.get ⟨mkName k⟩ = loc0.get ⟨mkName k⟩) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  | cons hb _ ih =>
    rcases hb.block_ok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hterm, _⟩
    obtain ⟨hnl1, hnb1, hloc1⟩ := promTermStep_nl_nb_mono hterm
    obtain ⟨hnl2, hnb2, hloc2⟩ := ih
    refine ⟨Nat.le_trans hnl1 hnl2, Nat.le_trans hnb1 hnb2, fun k hk hlt => ?_⟩
    rw [hloc2 k (Nat.lt_of_lt_of_le hk hnl1) hlt, hloc1 k hk (Nat.lt_of_le_of_lt hnl2 hlt)]

private theorem prom_stmt_emit_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {curLocals : SpecMap LocalName Ty}
    {promotedSubs : List (Nat × GlobalName × Ty)} {localTrees : List (Nat × PointeeOnlyTree)}
    {stFinal : MonoState} (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {s : PolyStatement} {q resDp : MonoState × List Statement}
    {dps : List PolyPlaceExpr} {ms : Statement} {st1 : MonoState}
    (hkeep : match (generalizing := false) s with
      | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc) = false
      | .Validate (.Local lid) false =>
        ∀ lty, curLocals.get ⟨mkName lid⟩ = some lty → tyNeedsValidate lty = true
      | _ => True)
    (hnotNonEnum : match (generalizing := false) s with
      | .Assign dest (.GetDiscriminant _ (some ptId)) =>
        ∃ mPt mDest stDest, resolvePolyTy? T bundle env ptId = .ok mPt ∧
          lowerPlace? T bundle env dest resDp.1 promotedSubs {} localTrees = .ok (mDest, stDest) ∧
          match mPt with
          | .Enum _ enumDiscTy _ _ _ =>
            match specPlaceExprTy? curLocals mDest with
            | some (.Int destIt) => (destIt != enumDiscTy) = false
            | _ => True
          | _ => False
      | _ => True)
    (hdps : specCollectStmtNonEnumDiscPlaces? T bundle env s = .ok dps)
    (hforDp : forIn dps (q.1, q.2) stepDp = .ok resDp)
    (hls : lowerStmt? T bundle env s resDp.1 promotedSubs {} localTrees = .ok (ms, st1)) :
    ∃ q', ForInStep.yield (st1, resDp.2 ++ [ms]) = ForInStep.yield q' ∧
      PromStateStep q.1 q'.1 ∧
      ∃ suf, q'.2 = q.2 ++ suf ∧
        (PromCacheKeysCoh q.1 → MonoState.RawSub q'.1 stFinal →
          PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees q.1 [s] suf q'.1) := by
  have heq : ∃ dpSuf, resDp.2 = q.2 ++ dpSuf := by
    clear hdps
    induction dps generalizing q with
    | nil =>
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hforDp
      rw [← hforDp]; exact ⟨[], (List.append_nil _).symm⟩
    | cons d ds ih =>
      rw [List.forIn_cons] at hforDp
      obtain ⟨st', hst', hforDp⟩ := except_bind_ok hforDp
      obtain ⟨mDp, stD, rfl, _⟩ := hstepDp d (q.1, q.2) st' hst'
      dsimp only at hforDp
      obtain ⟨tl, htl⟩ := ih (q := (stD, q.2 ++ [.PlaceMention mDp])) hforDp
      exact ⟨.PlaceMention mDp :: tl, by rw [htl, List.append_assoc, List.singleton_append]⟩
  obtain ⟨dpSuf, hdpSuf⟩ := heq
  have hdpRaw : PromStateStep q.1 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps q.1 resDp.1 q.2 resDp.2 hforDp
  have hstStep : PromStateStep resDp.1 st1 :=
    lowerStmt?_step T bundle env s resDp.1 st1 ms promotedSubs {} localTrees hls
  have htot : PromStateStep q.1 st1 := PromStateStep.trans hdpRaw hstStep
  refine ⟨(st1, resDp.2 ++ [ms]), rfl, htot, dpSuf ++ [ms],
    by rw [hdpSuf, List.append_assoc], fun hcoh0 hrawEnd => ?_⟩
  have hforRes := prom_disc_places_loop hembFinal stepDp hstepDp dps q.1 resDp.1 q.2 resDp.2
    hcoh0 (MonoState.RawSub.trans hstStep.1 hrawEnd) hforDp
  rcases hforRes with ⟨dpSuf', hdpSuf', hrelDp, _, hcohMid⟩
  have hdpEq : dpSuf = dpSuf' := List.append_cancel_left (hdpSuf.symm.trans hdpSuf')
  subst hdpEq
  have hcoh1 : PromCacheKeysCoh st1 := hstStep.2.2.1 hcohMid
  have hemb1 : PromRawEmbedded st1 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  rw [← List.append_nil (dpSuf ++ [ms])]
  rw [List.append_assoc, List.singleton_append]
  exact PromStmtListRel.emit hkeep hnotNonEnum hdps hrelDp hls hemb1 hcohMid hcoh1 (PromStmtListRel.nil st1 hcoh1)

private abbrev PromKeepCond (promotedSubs : List (Nat × GlobalName × Ty))
    (curLocals : SpecMap LocalName Ty) (s : PolyStatement) : Prop :=
  match s with
  | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc) = false
  | .Validate (.Local lid) false =>
    ∀ lty, curLocals.get ⟨mkName lid⟩ = some lty → tyNeedsValidate lty = true
  | _ => True

private theorem prom_keep_cond (promotedSubs : List (Nat × GlobalName × Ty))
    (curLocals : SpecMap LocalName Ty) (s : PolyStatement) (ment : PolyPlaceExpr → Bool)
    (hkeep : (!match s with
      | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc)
      | .Validate p fnEntry =>
        !(∅ : Std.HashSet Nat).isEmpty && ment p ||
        (!fnEntry && match p with
          | .Local lid => match curLocals.get ⟨mkName lid⟩ with
            | some lty => !tyNeedsValidate lty
            | none => false
          | _ => false)
      | _ => false) = true) :
    PromKeepCond promotedSubs curLocals s := by
  cases s with
  | StorageLive _ | StorageDead _ => simpa [PromKeepCond] using hkeep
  | Validate p' fnEntry =>
    cases fnEntry with
    | true => cases p' <;> trivial
    | false =>
      cases p' with
      | Local lid =>
        intro lty hloc
        have hempty : (({} : Std.HashSet Nat).isEmpty) = true := rfl
        simp only [hempty, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false,
          Bool.true_and, hloc] at hkeep
        simpa [PromKeepCond] using hkeep
      | _ => trivial
  | _ => trivial

private theorem prom_stmt_enum_cast_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {curLocals : SpecMap LocalName Ty}
    {promotedSubs : List (Nat × GlobalName × Ty)} {localTrees : List (Nat × PointeeOnlyTree)}
    {stFinal : MonoState} (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {dest place : PolyPlaceExpr} {ptId : PolyTyId}
    {variants : SpecMap Int Variant} {enumDiscTy : IntType}
    {discr : Discriminator} {sz : Size} {al : Align} {destIt : IntType}
    {q resDp : MonoState × List Statement} {dps : List PolyPlaceExpr}
    {mDest mPlace : PlaceExpr} {st1 st2 : MonoState}
    (hpt : resolvePolyTy? T bundle env ptId = .ok (.Enum variants enumDiscTy discr sz al))
    (hdps : specCollectStmtNonEnumDiscPlaces? T bundle env (.Assign dest (.GetDiscriminant place (some ptId))) = .ok dps)
    (hforDp : forIn dps (q.1, q.2) stepDp = .ok resDp)
    (hdest : lowerPlace? T bundle env dest resDp.1 promotedSubs {} localTrees = .ok (mDest, st1))
    (hpe : specPlaceExprTy? curLocals mDest = some (.Int destIt))
    (hne : (destIt != enumDiscTy) = true)
    (hplace : lowerPlace? T bundle env place st1 promotedSubs {} localTrees = .ok (mPlace, st2)) :
    ∃ q', ForInStep.yield (st2, resDp.2 ++ [.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace))]) = ForInStep.yield q' ∧
      PromStateStep q.1 q'.1 ∧
      ∃ suf, q'.2 = q.2 ++ suf ∧
        (PromCacheKeysCoh q.1 → MonoState.RawSub q'.1 stFinal →
          PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees
            q.1 [.Assign dest (.GetDiscriminant place (some ptId))] suf q'.1) := by
  have heq : ∃ dpSuf, resDp.2 = q.2 ++ dpSuf := by
    clear hdps
    induction dps generalizing q with
    | nil =>
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hforDp
      rw [← hforDp]; exact ⟨[], (List.append_nil _).symm⟩
    | cons d ds ih =>
      rw [List.forIn_cons] at hforDp
      obtain ⟨st', hst', hforDp⟩ := except_bind_ok hforDp
      obtain ⟨mDp, stD, rfl, _⟩ := hstepDp d (q.1, q.2) st' hst'
      dsimp only at hforDp
      obtain ⟨tl, htl⟩ := ih (q := (stD, q.2 ++ [.PlaceMention mDp])) hforDp
      exact ⟨.PlaceMention mDp :: tl, by rw [htl, List.append_assoc, List.singleton_append]⟩
  obtain ⟨dpSuf, hdpSuf⟩ := heq
  have hdpRaw : PromStateStep q.1 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps q.1 resDp.1 q.2 resDp.2 hforDp
  have hdestStep : PromStateStep resDp.1 st1 :=
    lowerPlace?_step T bundle env dest resDp.1 st1 mDest promotedSubs {} localTrees hdest
  have hplaceStep : PromStateStep st1 st2 :=
    lowerPlace?_step T bundle env place st1 st2 mPlace promotedSubs {} localTrees hplace
  have htot : PromStateStep q.1 st2 := PromStateStep.trans hdpRaw (PromStateStep.trans hdestStep hplaceStep)
  refine ⟨(st2, resDp.2 ++ [.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace))]), rfl, htot,
    dpSuf ++ [.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace))],
    by rw [hdpSuf, List.append_assoc], fun hcoh0 hrawEnd => ?_⟩
  have hforRes := prom_disc_places_loop hembFinal stepDp hstepDp dps q.1 resDp.1 q.2 resDp.2
    hcoh0 (MonoState.RawSub.trans (MonoState.RawSub.trans hdestStep.1 hplaceStep.1) hrawEnd) hforDp
  rcases hforRes with ⟨dpSuf', hdpSuf', hrelDp, _, hcohMid⟩
  have hdpEq : dpSuf = dpSuf' := List.append_cancel_left (hdpSuf.symm.trans hdpSuf')
  subst hdpEq
  have hcoh1 : PromCacheKeysCoh st1 := hdestStep.2.2.1 hcohMid
  have hcoh2 : PromCacheKeysCoh st2 := hplaceStep.2.2.1 hcoh1
  have hemb1 : PromRawEmbedded st1 prog tbl :=
    PromRawEmbedded.of_embedded (MonoState.RawSub.trans hplaceStep.1 hrawEnd) hembFinal
  have hemb2 : PromRawEmbedded st2 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  exact PromStmtListRel.emitEnumDiscCast hpt hdps hrelDp hdest hpe hne hplace hemb1 hemb2 hcohMid hcoh1 hcoh2
    (PromStmtListRel.nil st2 hcoh2)

private theorem prom_stmt_nonenum_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {curLocals : SpecMap LocalName Ty}
    {promotedSubs : List (Nat × GlobalName × Ty)} {localTrees : List (Nat × PointeeOnlyTree)}
    {stFinal : MonoState} (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {dest place : PolyPlaceExpr} {ptId : PolyTyId} {mPt : Ty}
    {q resDp : MonoState × List Statement} {dps : List PolyPlaceExpr}
    {mDest : PlaceExpr} {mVal : ValueExpr} {st1 : MonoState}
    (hpt : resolvePolyTy? T bundle env ptId = .ok mPt)
    (hne : match (generalizing := false) mPt with | .Enum .. => False | _ => True)
    (hdps : specCollectStmtNonEnumDiscPlaces? T bundle env (.Assign dest (.GetDiscriminant place (some ptId))) = .ok dps)
    (hforDp : forIn dps (q.1, q.2) stepDp = .ok resDp)
    (hdest : lowerPlace? T bundle env dest resDp.1 promotedSubs {} localTrees = .ok (mDest, st1))
    (hmval : mVal = (if specPlaceExprTy? curLocals mDest == some unitTy then .Tuple [] unitTy
                     else .Constant (.Int 0) (.Int (match specPlaceExprTy? curLocals mDest with
                       | some (.Int it) => it
                       | _ => u8IntTy)))) :
    ∃ q', ForInStep.yield (st1, resDp.2 ++ [.Assign mDest mVal]) = ForInStep.yield q' ∧
      PromStateStep q.1 q'.1 ∧
      ∃ suf, q'.2 = q.2 ++ suf ∧
        (PromCacheKeysCoh q.1 → MonoState.RawSub q'.1 stFinal →
          PromStmtListRel T bundle prog tbl env curLocals promotedSubs localTrees
            q.1 [.Assign dest (.GetDiscriminant place (some ptId))] suf q'.1) := by
  have heq : ∃ dpSuf, resDp.2 = q.2 ++ dpSuf := by
    clear hdps
    induction dps generalizing q with
    | nil =>
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hforDp
      rw [← hforDp]; exact ⟨[], (List.append_nil _).symm⟩
    | cons d ds ih =>
      rw [List.forIn_cons] at hforDp
      obtain ⟨st', hst', hforDp⟩ := except_bind_ok hforDp
      obtain ⟨mDp, stD, rfl, _⟩ := hstepDp d (q.1, q.2) st' hst'
      dsimp only at hforDp
      obtain ⟨tl, htl⟩ := ih (q := (stD, q.2 ++ [.PlaceMention mDp])) hforDp
      exact ⟨.PlaceMention mDp :: tl, by rw [htl, List.append_assoc, List.singleton_append]⟩
  obtain ⟨dpSuf, hdpSuf⟩ := heq
  have hdpRaw : PromStateStep q.1 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps q.1 resDp.1 q.2 resDp.2 hforDp
  have hstStep : PromStateStep resDp.1 st1 :=
    lowerPlace?_step T bundle env dest resDp.1 st1 mDest promotedSubs {} localTrees hdest
  have htot : PromStateStep q.1 st1 := PromStateStep.trans hdpRaw hstStep
  refine ⟨(st1, resDp.2 ++ [.Assign mDest mVal]), rfl, htot, dpSuf ++ [.Assign mDest mVal],
    by rw [hdpSuf, List.append_assoc], fun hcoh0 hrawEnd => ?_⟩
  have hforRes := prom_disc_places_loop hembFinal stepDp hstepDp dps q.1 resDp.1 q.2 resDp.2
    hcoh0 (MonoState.RawSub.trans hstStep.1 hrawEnd) hforDp
  rcases hforRes with ⟨dpSuf', hdpSuf', hrelDp, _, hcohMid⟩
  have hdpEq : dpSuf = dpSuf' := List.append_cancel_left (hdpSuf.symm.trans hdpSuf')
  subst hdpEq
  have hcoh1 : PromCacheKeysCoh st1 := hstStep.2.2.1 hcohMid
  have hemb1 : PromRawEmbedded st1 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  exact PromStmtListRel.emitNonEnumDisc hpt hne hdps hrelDp hdest hmval hemb1 hcohMid hcoh1
    (PromStmtListRel.nil st1 hcoh1)

private theorem prom_drop_noop_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {place : PolyPlaceExpr} {ty : PolyTyId} {callee : PolyCallee}
    {nextBlock : Nat} {unwindBlock : Option Nat} {packAlign? : Option Nat}
    {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
    {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
    {blks0 : SpecMap BbName BasicBlock} {s0 : MonoState} {stmtPrefix : List Statement}
    {resolvedCallee : ResolvedCallee} {dps : List PolyPlaceExpr} {resDp : MonoState × List Statement}
    {mPlace : PlaceExpr} {tree : PointeeOnlyTree} {s2 : MonoState}
    (hrc : resolveCalleeFull? T bundle env callee = .ok resolvedCallee)
    (hnd : dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok false)
    (hdps : specCollectPlaceNonEnumDiscPlaces? T bundle env place = .ok dps)
    (hforDp : forIn dps (s0, stmtPrefix) stepDp = .ok resDp)
    (hlpc : lowerPlaceCore? T bundle env place resDp.1 promotedSubs {} true localTrees = .ok (mPlace, tree, s2)) :
    PromStateStep s0 s2 ∧
    (PromCacheKeysCoh s0 → MonoState.RawSub s2 stFinal →
      ∃ termStmts,
        resDp.2 ++ (.PlaceMention mPlace :: (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩) = stmtPrefix ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads) blkKind
          loc0 nl0 nb0 blks0 s0 termStmts (.Goto ⟨mkName nextBlock⟩) loc0 nl0 nb0 blks0 s2 ∧
        PromRawEmbedded s2 prog tbl ∧
        PromCacheKeysCoh s2) := by
  have hdpRaw : PromStateStep s0 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2 hforDp
  have hpcStep : PromStateStep resDp.1 s2 :=
    lowerPlaceCore?_step T bundle env place resDp.1 s2 mPlace tree promotedSubs {} true localTrees hlpc
  refine ⟨PromStateStep.trans hdpRaw hpcStep, fun hcoh0 hrawEnd => ?_⟩
  rcases prom_disc_places_loop hembFinal stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2
      hcoh0 (MonoState.RawSub.trans hpcStep.1 hrawEnd) hforDp with
    ⟨dpSuf, hdpEq, hrelDp, _, hcohMid⟩
  have hcoh2 : PromCacheKeysCoh s2 := hpcStep.2.2.1 hcohMid
  have hemb2 : PromRawEmbedded s2 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  refine ⟨dpSuf ++ (.PlaceMention mPlace :: _), by rw [hdpEq, List.append_assoc],
    PromTermStep.dropNoop hrc hnd hdps hrelDp hlpc hemb2 hcoh2, hemb2, hcoh2⟩

private theorem prom_drop_call_nostage_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {place : PolyPlaceExpr} {ty : PolyTyId} {callee : PolyCallee}
    {nextBlock : Nat} {unwindBlock : Option Nat} {packAlign? : Option Nat}
    {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
    {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
    {blks0 blks1 : SpecMap BbName BasicBlock} {s0 : MonoState} {stmtPrefix : List Statement}
    {resolvedCallee : ResolvedCallee} {dps : List PolyPlaceExpr} {resDp : MonoState × List Statement}
    {mk : PointerMetaKind} {mPlace : PlaceExpr} {tree : PointeeOnlyTree}
    {s2 s3 : MonoState} {nb1 : Nat} {uwBb? : Option BbName} {mTerm : Terminator}
    (hrc : resolveCalleeFull? T bundle env callee = .ok resolvedCallee)
    (hnd : dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok true)
    (hns : packAlign? = none ∨ ∃ packN r sz al, packAlign? = some packN ∧
      resolvePoly? T bundle env ty true = .ok r ∧
      r.pointee.layout = .Sized sz al ∧ (al.bytes.toNat > packN) = false)
    (hdps : specCollectPlaceNonEnumDiscPlaces? T bundle env place = .ok dps)
    (hforDp : forIn dps (s0, stmtPrefix) stepDp = .ok resDp)
    (hmk : resolveMetaKind? T bundle env ty = .ok mk)
    (hlpc : lowerPlaceCore? T bundle env place resDp.1 promotedSubs {} true localTrees = .ok (mPlace, tree, s2))
    (huw : let retLoc : LocalName := ⟨mkName nl0⟩
      let afterBb : BbName := ⟨mkName nb0⟩
      let placeDeadStmts := (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩
      let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
      let blksAfter := (blks0.insert afterBb { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind }).2
      ((unwindBlock = none ∧ uwBb? = none ∧ nb1 = nb0 + 1 ∧ blks1 = blksAfter) ∨
       (∃ u, unwindBlock = some u ∧ uwBb? = some ⟨mkName (nb0 + 1)⟩ ∧ nb1 = nb0 + 2 ∧
         blks1 = (blksAfter.insert ⟨mkName (nb0 + 1)⟩ { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwKindOf u blkKind }).2)))
    (hlrc : lowerResolvedCall? T bundle resolvedCallee .Rust
      [.ByValue (.AddrOf mPlace (.Raw mk))] (.Local ⟨mkName nl0⟩)
      (some ⟨mkName nb0⟩) uwBb? s2 effInStaticInit [] [] none = .ok (mTerm, s3)) :
    PromStateStep s0 s3 ∧
    (PromCacheKeysCoh s0 → MonoState.RawSub s3 stFinal →
      ∃ termStmts,
        resDp.2 ++ [.StorageLive ⟨mkName nl0⟩] = stmtPrefix ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads) blkKind
          loc0 nl0 nb0 blks0 s0 termStmts mTerm
          (loc0.insert ⟨mkName nl0⟩ unitTy).2 (nl0 + 1) nb1 blks1 s3 ∧
        PromRawEmbedded s3 prog tbl ∧
        PromCacheKeysCoh s3) ∧
    ((blks0.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt) →
      (blks1.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt)) := by
  have hdpRaw : PromStateStep s0 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2 hforDp
  have hpcStep : PromStateStep resDp.1 s2 :=
    lowerPlaceCore?_step T bundle env place resDp.1 s2 mPlace tree promotedSubs {} true localTrees hlpc
  have hlrcStep : PromStateStep s2 s3 :=
    lowerResolvedCall?_step T bundle resolvedCallee .Rust _ _ _ _ s2 s3 mTerm effInStaticInit [] [] none hlrc
  refine ⟨PromStateStep.trans hdpRaw (PromStateStep.trans hpcStep hlrcStep), fun hcoh0 hrawEnd => ?_, ?_⟩
  · rcases prom_disc_places_loop hembFinal stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2
        hcoh0 (MonoState.RawSub.trans (PromStateStep.trans hpcStep hlrcStep).1 hrawEnd) hforDp with
      ⟨dpSuf, hdpEq, hrelDp, _, hcohMid⟩
    have hcoh2 : PromCacheKeysCoh s2 := hpcStep.2.2.1 hcohMid
    have hcoh3 : PromCacheKeysCoh s3 := hlrcStep.2.2.1 hcoh2
    have hemb2 : PromRawEmbedded s2 prog tbl :=
      PromRawEmbedded.of_embedded (MonoState.RawSub.trans hlrcStep.1 hrawEnd) hembFinal
    have hemb3 : PromRawEmbedded s3 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
    refine ⟨dpSuf ++ [.StorageLive ⟨mkName nl0⟩], by rw [hdpEq, List.append_assoc],
      PromTermStep.dropCallNoStage hrc hnd hns hdps hrelDp hmk hlpc hemb2 hcoh2 huw hlrc hemb3 hcoh3,
      hemb3, hcoh3⟩
  · intro hsort
    rcases huw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _ hsort
    · exact specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _
        (specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _ hsort)

private theorem prom_drop_call_stage_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {place : PolyPlaceExpr} {ty : PolyTyId} {callee : PolyCallee}
    {nextBlock : Nat} {unwindBlock : Option Nat} {packN : Nat}
    {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
    {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
    {blks0 blks1 : SpecMap BbName BasicBlock} {s0 : MonoState} {stmtPrefix : List Statement}
    {resolvedCallee : ResolvedCallee} {r : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    {mTy : Ty} {sz' : Specr.Size} {al' : Specr.Align}
    {dps : List PolyPlaceExpr} {resDp : MonoState × List Statement}
    {stageLoadExpr : ValueExpr} {s2 s3 : MonoState}
    {nb1 : Nat} {uwBb? : Option BbName} {mTerm : Terminator}
    (hrc : resolveCalleeFull? T bundle env callee = .ok resolvedCallee)
    (hnd : dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok true)
    (hr : resolvePoly? T bundle env ty true = .ok r)
    (hlay : r.pointee.layout = .Sized sz al)
    (halt : (al.bytes.toNat > packN) = true)
    (hmty : resolvePolyTy? T bundle env ty = .ok mTy)
    (hmlay : mTy.layout? T = some (.Sized sz' al'))
    (hdps : specCollectPlaceNonEnumDiscPlaces? T bundle env
      (match packedSub? with | some (base, _, _) => base | none => place) = .ok dps)
    (hforDp : forIn dps (s0, stmtPrefix) stepDp = .ok resDp)
    (hstage : (∃ base fromIdx count mBase, packedSub? = some (base, fromIdx, count) ∧
        lowerPlace? T bundle env base resDp.1 promotedSubs {} localTrees = .ok (mBase, s2) ∧
        stageLoadExpr = ValueExpr.Tuple ((List.range count).map fun i =>
          ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) (.Int (IntType.usizeTy T))))) mTy) ∨
      (∃ mPlace, packedSub? = none ∧
        lowerPlace? T bundle env place resDp.1 promotedSubs {} localTrees = .ok (mPlace, s2) ∧
        stageLoadExpr = ValueExpr.Load mPlace))
    (huw : let retLoc : LocalName := ⟨mkName nl0⟩
      let tmpLoc : LocalName := ⟨mkName (nl0 + 1)⟩
      let afterBb : BbName := ⟨mkName nb0⟩
      let placeDeadStmts := (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩
      let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
      let blksAfter := (blks0.insert afterBb { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind }).2
      ((unwindBlock = none ∧ uwBb? = none ∧ nb1 = nb0 + 1 ∧ blks1 = blksAfter) ∨
       (∃ u, unwindBlock = some u ∧ uwBb? = some ⟨mkName (nb0 + 1)⟩ ∧ nb1 = nb0 + 2 ∧
         blks1 = (blksAfter.insert ⟨mkName (nb0 + 1)⟩ { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwKindOf u blkKind }).2)))
    (hlrc : lowerResolvedCall? T bundle resolvedCallee .Rust
      [.ByValue (.AddrOf (.Local ⟨mkName (nl0 + 1)⟩)
        (.Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)))]
      (.Local ⟨mkName nl0⟩)
      (some ⟨mkName nb0⟩) uwBb? s2 effInStaticInit [] [] none = .ok (mTerm, s3)) :
    PromStateStep s0 s3 ∧
    (PromCacheKeysCoh s0 → MonoState.RawSub s3 stFinal →
      ∃ termStmts,
        resDp.2 ++ [.StorageLive ⟨mkName (nl0 + 1)⟩, .Assign (.Local ⟨mkName (nl0 + 1)⟩) stageLoadExpr] ++
          (if tyNeedsValidate mTy then [.Validate (.Local ⟨mkName (nl0 + 1)⟩) false] else []) ++
          [.StorageLive ⟨mkName nl0⟩] = stmtPrefix ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          (.Drop place ty callee nextBlock unwindBlock (some packN) packedSub? placeDeads) blkKind
          loc0 nl0 nb0 blks0 s0 termStmts mTerm
          ((loc0.insert ⟨mkName nl0⟩ unitTy).2.insert ⟨mkName (nl0 + 1)⟩ mTy).2 (nl0 + 2) nb1 blks1 s3 ∧
        PromRawEmbedded s3 prog tbl ∧
        PromCacheKeysCoh s3) ∧
    ((blks0.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt) →
      (blks1.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt)) := by
  have hdpRaw : PromStateStep s0 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2 hforDp
  have hpStep : PromStateStep resDp.1 s2 := by
    rcases hstage with ⟨base, _, _, mBase, _, hlp, _⟩ | ⟨mPlace, _, hlp, _⟩
    · exact lowerPlace?_step T bundle env base resDp.1 s2 mBase promotedSubs {} localTrees hlp
    · exact lowerPlace?_step T bundle env place resDp.1 s2 mPlace promotedSubs {} localTrees hlp
  have hlrcStep : PromStateStep s2 s3 :=
    lowerResolvedCall?_step T bundle resolvedCallee .Rust _ _ _ _ s2 s3 mTerm effInStaticInit [] [] none hlrc
  refine ⟨PromStateStep.trans hdpRaw (PromStateStep.trans hpStep hlrcStep), fun hcoh0 hrawEnd => ?_, ?_⟩
  · rcases prom_disc_places_loop hembFinal stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2
        hcoh0 (MonoState.RawSub.trans (PromStateStep.trans hpStep hlrcStep).1 hrawEnd) hforDp with
      ⟨dpSuf, hdpEq, hrelDp, _, hcohMid⟩
    have hcoh2 : PromCacheKeysCoh s2 := hpStep.2.2.1 hcohMid
    have hcoh3 : PromCacheKeysCoh s3 := hlrcStep.2.2.1 hcoh2
    have hemb2 : PromRawEmbedded s2 prog tbl :=
      PromRawEmbedded.of_embedded (MonoState.RawSub.trans hlrcStep.1 hrawEnd) hembFinal
    have hemb3 : PromRawEmbedded s3 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
    refine ⟨dpSuf ++ [.StorageLive ⟨mkName (nl0 + 1)⟩, .Assign (.Local ⟨mkName (nl0 + 1)⟩) stageLoadExpr] ++
        (if tyNeedsValidate mTy then [.Validate (.Local ⟨mkName (nl0 + 1)⟩) false] else []) ++
        [.StorageLive ⟨mkName nl0⟩], by simp only [hdpEq, List.append_assoc],
      PromTermStep.dropCallStage hrc hnd hr hlay halt hmty hmlay hdps hrelDp hstage hemb2 hcoh2 huw hlrc hemb3 hcoh3,
      hemb3, hcoh3⟩
  · intro hsort
    rcases huw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _ hsort
    · exact specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _
        (specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _ hsort)

private theorem prom_call_elide_some_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {stepRetDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepRetDp : ∀ dp q st, stepRetDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {callee : PolyCallee} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {ret : PolyPlaceExpr} {nextOpt unwindOpt : Option Nat}
    {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
    {blks0 : SpecMap BbName BasicBlock} {s0 : MonoState} {stmtPrefix : List Statement}
    {p : PolyPlaceExpr}
    {dps retDps : List PolyPlaceExpr} {resDp resRetDp : MonoState × List Statement}
    {mP mRet : PlaceExpr} {tree : PointeeOnlyTree} {s2 s4 : MonoState}
    {retAssignStmts : List Statement}
    (hrc : resolveCalleeFull? T bundle env callee = .ok .noopDestruct)
    (hargs : ∃ pt, args = [.ByValue (.AddrOf p pt)])
    (hdps : specCollectPlaceNonEnumDiscPlaces? T bundle env p = .ok dps)
    (hforDp : forIn dps (s0, stmtPrefix) stepDp = .ok resDp)
    (hlpc : lowerPlaceCore? T bundle env p resDp.1 promotedSubs {} true localTrees = .ok (mP, tree, s2))
    (hretDps : specCollectPlaceNonEnumDiscPlaces? T bundle env ret = .ok retDps)
    (hforRetDp : forIn retDps (s2, resDp.2 ++ [.PlaceMention mP]) stepRetDp = .ok resRetDp)
    (hlpRet : lowerPlace? T bundle env ret resRetDp.1 promotedSubs {} localTrees = .ok (mRet, s4))
    (hretAssign : retAssignStmts = (if specPlaceExprTy? loc0 mRet == some unitTy then [.Assign mRet (.Tuple [] unitTy)] else [])) :
    PromStateStep s0 s4 ∧
    (PromCacheKeysCoh s0 → MonoState.RawSub s4 stFinal →
      ∃ termStmts,
        resRetDp.2 ++ retAssignStmts = stmtPrefix ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          (.Call callee cc args ret nextOpt unwindOpt) blkKind
          loc0 nl0 nb0 blks0 s0 termStmts
          (match (generalizing := false) nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
          loc0 nl0 nb0 blks0 s4 ∧
        PromRawEmbedded s4 prog tbl ∧
        PromCacheKeysCoh s4) := by
  have hdpRaw : PromStateStep s0 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2 hforDp
  have hpcStep : PromStateStep resDp.1 s2 :=
    lowerPlaceCore?_step T bundle env p resDp.1 s2 mP tree promotedSubs {} true localTrees hlpc
  have hretDpRaw : PromStateStep s2 resRetDp.1 :=
    prom_disc_places_loop_raw stepRetDp hstepRetDp retDps s2 resRetDp.1 (resDp.2 ++ [.PlaceMention mP]) resRetDp.2 hforRetDp
  have hretStep : PromStateStep resRetDp.1 s4 :=
    lowerPlace?_step T bundle env ret resRetDp.1 s4 mRet promotedSubs {} localTrees hlpRet
  have htail24 : PromStateStep s2 s4 := PromStateStep.trans hretDpRaw hretStep
  refine ⟨PromStateStep.trans hdpRaw (PromStateStep.trans hpcStep htail24), fun hcoh0 hrawEnd => ?_⟩
  rcases prom_disc_places_loop hembFinal stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2
      hcoh0 (MonoState.RawSub.trans hpcStep.1 (MonoState.RawSub.trans htail24.1 hrawEnd)) hforDp with
    ⟨dpSuf, hdpEq, hrelDp, _, hcohMid⟩
  have hcoh2 : PromCacheKeysCoh s2 := hpcStep.2.2.1 hcohMid
  have hemb2 : PromRawEmbedded s2 prog tbl :=
    PromRawEmbedded.of_embedded (MonoState.RawSub.trans htail24.1 hrawEnd) hembFinal
  rcases prom_disc_places_loop hembFinal stepRetDp hstepRetDp retDps s2 resRetDp.1
      (resDp.2 ++ [.PlaceMention mP]) resRetDp.2 hcoh2
      (MonoState.RawSub.trans hretStep.1 hrawEnd) hforRetDp with
    ⟨retDpSuf, hretDpEq, hrelRetDp, _, hcoh3⟩
  have hcoh4 : PromCacheKeysCoh s4 := hretStep.2.2.1 hcoh3
  have hemb4 : PromRawEmbedded s4 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  refine ⟨dpSuf ++ [.PlaceMention mP] ++ retDpSuf ++ retAssignStmts,
    by simp only [hretDpEq, hdpEq, List.append_assoc],
    PromTermStep.callElideSome hrc hargs hdps hrelDp hlpc hemb2 hcoh2 hretDps hrelRetDp hlpRet hretAssign hemb4 hcoh4,
    hemb4, hcoh4⟩

private theorem prom_call_elide_none_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepRetDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepRetDp : ∀ dp q st, stepRetDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {callee : PolyCallee} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {ret : PolyPlaceExpr} {nextOpt unwindOpt : Option Nat}
    {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
    {blks0 : SpecMap BbName BasicBlock} {s0 : MonoState} {stmtPrefix : List Statement}
    {retDps : List PolyPlaceExpr} {resRetDp : MonoState × List Statement}
    {mRet : PlaceExpr} {s2 : MonoState} {retAssignStmts : List Statement}
    (hrc : resolveCalleeFull? T bundle env callee = .ok .noopDestruct)
    (hnoAddr : ¬∃ p pt, args = [.ByValue (.AddrOf p pt)])
    (hretDps : specCollectPlaceNonEnumDiscPlaces? T bundle env ret = .ok retDps)
    (hforRetDp : forIn retDps (s0, stmtPrefix) stepRetDp = .ok resRetDp)
    (hlpRet : lowerPlace? T bundle env ret resRetDp.1 promotedSubs {} localTrees = .ok (mRet, s2))
    (hretAssign : retAssignStmts = (if specPlaceExprTy? loc0 mRet == some unitTy then [.Assign mRet (.Tuple [] unitTy)] else [])) :
    PromStateStep s0 s2 ∧
    (PromCacheKeysCoh s0 → MonoState.RawSub s2 stFinal →
      ∃ termStmts,
        resRetDp.2 ++ retAssignStmts = stmtPrefix ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          (.Call callee cc args ret nextOpt unwindOpt) blkKind
          loc0 nl0 nb0 blks0 s0 termStmts
          (match (generalizing := false) nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
          loc0 nl0 nb0 blks0 s2 ∧
        PromRawEmbedded s2 prog tbl ∧
        PromCacheKeysCoh s2) := by
  have hretDpRaw : PromStateStep s0 resRetDp.1 :=
    prom_disc_places_loop_raw stepRetDp hstepRetDp retDps s0 resRetDp.1 stmtPrefix resRetDp.2 hforRetDp
  have hretStep : PromStateStep resRetDp.1 s2 :=
    lowerPlace?_step T bundle env ret resRetDp.1 s2 mRet promotedSubs {} localTrees hlpRet
  refine ⟨PromStateStep.trans hretDpRaw hretStep, fun hcoh0 hrawEnd => ?_⟩
  rcases prom_disc_places_loop hembFinal stepRetDp hstepRetDp retDps s0 resRetDp.1 stmtPrefix resRetDp.2
      hcoh0 (MonoState.RawSub.trans hretStep.1 hrawEnd) hforRetDp with
    ⟨retDpSuf, hretDpEq, hrelRetDp, _, hcoh1⟩
  have hcoh2 : PromCacheKeysCoh s2 := hretStep.2.2.1 hcoh1
  have hemb2 : PromRawEmbedded s2 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  refine ⟨retDpSuf ++ retAssignStmts, by simp only [hretDpEq, List.append_assoc],
    PromTermStep.callElideNone hrc hnoAddr hretDps hrelRetDp hlpRet hretAssign hemb2 hcoh2,
    hemb2, hcoh2⟩

private theorem prom_term_other_step {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hembFinal : MonoTables.Embedded stFinal prog tbl)
    {stepDp : PolyPlaceExpr → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement))}
    (hstepDp : ∀ dp q st, stepDp dp q = .ok st →
      ∃ mDp stD, st = .yield (stD, q.2 ++ [.PlaceMention mDp]) ∧
        lowerPlace? T bundle env dp q.1 promotedSubs {} localTrees = .ok (mDp, stD))
    {term : PolyTerminator} {blkKind : BbKind} {loc0 : SpecMap LocalName Ty} {nl0 nb0 : Nat}
    {blks0 : SpecMap BbName BasicBlock} {s0 : MonoState} {stmtPrefix : List Statement}
    {dps : List PolyPlaceExpr} {resDp : MonoState × List Statement}
    {mTerm : Terminator} {s2 : MonoState}
    (hdps : specCollectTermNonEnumDiscPlaces? T bundle env term = .ok dps)
    (hnotElide : match (generalizing := false) term with
      | .Drop .. => False
      | .Call callee _ _ _ _ _ =>
        ∃ rc, resolveCalleeFull? T bundle env callee = .ok rc ∧
          rc ≠ .noopDestruct
      | _ => True)
    (hforDp : forIn dps (s0, stmtPrefix) stepDp = .ok resDp)
    (hlt : lowerTerm? T bundle env term resDp.1 promotedSubs effInStaticInit {} [] none localTrees = .ok (mTerm, s2)) :
    PromStateStep s0 s2 ∧
    (PromCacheKeysCoh s0 → MonoState.RawSub s2 stFinal →
      ∃ termStmts,
        resDp.2 = stmtPrefix ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          term blkKind loc0 nl0 nb0 blks0 s0 termStmts mTerm loc0 nl0 nb0 blks0 s2 ∧
        PromRawEmbedded s2 prog tbl ∧
        PromCacheKeysCoh s2) := by
  have hdpRaw : PromStateStep s0 resDp.1 :=
    prom_disc_places_loop_raw stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2 hforDp
  have hltStep : PromStateStep resDp.1 s2 :=
    lowerTerm?_step T bundle env term resDp.1 s2 mTerm promotedSubs effInStaticInit {} [] (cyclicGraph? := none) localTrees hlt
  refine ⟨PromStateStep.trans hdpRaw hltStep, fun hcoh0 hrawEnd => ?_⟩
  rcases prom_disc_places_loop hembFinal stepDp hstepDp dps s0 resDp.1 stmtPrefix resDp.2
      hcoh0 (MonoState.RawSub.trans hltStep.1 hrawEnd) hforDp with
    ⟨dpSuf, hdpEq, hrelDp, _, hcohMid⟩
  have hcoh2 : PromCacheKeysCoh s2 := hltStep.2.2.1 hcohMid
  have hemb2 : PromRawEmbedded s2 prog tbl := PromRawEmbedded.of_embedded hrawEnd hembFinal
  refine ⟨dpSuf, hdpEq, PromTermStep.other hnotElide hdps hrelDp hlt hemb2 hcoh2, hemb2, hcoh2⟩

local macro "solve_dp_step" : tactic => `(tactic| (
  intro dp q st hdp
  obtain ⟨⟨mDp, stD⟩, hlp, hdp'⟩ := except_bind_ok hdp
  have hdp'' := except_pure_ok_eq hdp'
  cases hdp''
  exact ⟨mDp, stD, rfl, hlp⟩))

private theorem prom_finish_blk_inst {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {stFinal : MonoState}
    (hemb : MonoTables.Embedded stFinal prog tbl)
    {bid : Nat} {pbb : PolyBasicBlock}
    {loc0 loc1 : SpecMap LocalName Ty} {cur0 : MonoState} {nl0 nl1 nb0 nb1 : Nat}
    {blks0 blksMid : SpecMap BbName BasicBlock}
    {resIn : MonoState × List Statement} {sOut : MonoState}
    {mStmts : List Statement} {mTerm : Terminator} {term' : PolyTerminator}
    (hterm : pbb.terminator = term')
    (hIn : PromStateStep cur0 resIn.1)
    (hstmtsFn : ∀ {stSuf : MonoState}, PromCacheKeysCoh cur0 → MonoState.RawSub resIn.1 stSuf →
      MonoState.RawSub stSuf stFinal →
      PromStmtListRel T bundle prog tbl env loc0 promotedSubs localTrees cur0 pbb.statements resIn.2 resIn.1 ∧
      PromCacheKeysCoh resIn.1)
    (hT : PromStateStep resIn.1 sOut)
    (hTFn : PromCacheKeysCoh resIn.1 → MonoState.RawSub sOut stFinal →
      ∃ termStmts, mStmts = resIn.2 ++ termStmts ∧
        PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          term' pbb.kind loc0 nl0 nb0 blks0 resIn.1 termStmts mTerm loc1 nl1 nb1 blksMid sOut ∧
        PromRawEmbedded sOut prog tbl ∧
        PromCacheKeysCoh sOut)
    (hSortFn : (blks0.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt) →
      (blksMid.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt)) :
    ∃ p', ForInStep.yield (loc1, sOut, nl1, nb1,
        (blksMid.insert ⟨mkName bid⟩ { statements := mStmts, terminator := mTerm, kind := pbb.kind }).2) =
          ForInStep.yield p' ∧
      PromStateStep cur0 p'.2.1 ∧
      (PromCacheKeysCoh cur0 → MonoState.RawSub p'.2.1 stFinal →
        PromBlockInst T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
          bid pbb loc0 nl0 nb0 blks0 p'.1 p'.2.2.1 p'.2.2.2.1 p'.2.2.2.2 ∧
        PromCacheKeysCoh p'.2.1) ∧
      ((blks0.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt) →
        (p'.2.2.2.2.entries.map Prod.fst).Pairwise (fun k1 k2 => compare k1 k2 = .lt)) := by
  refine ⟨_, rfl, PromStateStep.trans hIn hT, fun hcoh0 hrawEnd => ?_,
    fun hsort => specMap_insert_lt_pairwise bbName_compare_lt_trans _ _ _ (hSortFn hsort)⟩
  obtain ⟨hstmts, hcoh1⟩ := hstmtsFn hcoh0 hT.1 hrawEnd
  obtain ⟨termStmts, hEqStmts, hTermStep, hembOut, hcohOut⟩ := hTFn hcoh1 hrawEnd
  rw [← hterm] at hTermStep
  exact ⟨⟨cur0, resIn.1, sOut, resIn.2, termStmts, mTerm, blksMid,
    PromRawEmbedded.of_embedded (MonoState.RawSub.trans (PromStateStep.trans hIn hT).1 hrawEnd) hemb,
    hcoh0, hstmts,
    PromRawEmbedded.of_embedded (MonoState.RawSub.trans hT.1 hrawEnd) hemb, hcoh1,
    hTermStep, hembOut, hcohOut, by rw [hEqStmts]⟩, hcohOut⟩

local macro "solve_prom_drop_nostage" T:term "," uwKindOf:term "," hemb:term "," uwB:ident "," hterm:ident "," hIn:ident "," hstmtsFn:ident "," hrc:ident "," hnd:ident "," hns:ident "," hstNoStage:ident : tactic => `(tactic| (
  obtain ⟨dps, hdpsRaw, hstNoStage1⟩ := except_bind_ok $hstNoStage
  have hdpsSpec := spec_collect_place_term hdpsRaw
  obtain ⟨resDp, hforDp, hstNoStage2⟩ := except_bind_ok hstNoStage1
  obtain ⟨mk, hmk, hstNoStage3⟩ := except_bind_ok hstNoStage2
  obtain ⟨⟨mPlace, tree, s2⟩, hlpc, hstNoStage4⟩ := except_bind_ok hstNoStage3
  try dsimp only at hstNoStage4
  cases huwB : $uwB with
  | none =>
    rw [huwB] at hstNoStage4; try dsimp only at hstNoStage4
    subst huwB
    obtain ⟨uwRes, huwEq, hstNoStage4'⟩ := except_bind_ok hstNoStage4
    have hUwEq := except_pure_ok_eq huwEq; subst hUwEq; try dsimp only at hstNoStage4'
    obtain ⟨⟨mTerm, s3⟩, hlrc, hstNoStage5⟩ := except_bind_ok hstNoStage4'
    obtain ⟨mTerm', hmTermEq, hstNoStage6⟩ := except_bind_ok hstNoStage5
    have hmEq := except_pure_ok_eq hmTermEq; subst hmEq; try dsimp only at hstNoStage6
    have hst' := except_pure_ok_eq hstNoStage6; cases hst'
    have hEmpty : (!({} : Std.HashSet Nat).isEmpty) = false := rfl
    simp only [hEmpty, Bool.false_and, Bool.false_eq_true, ite_false] at hlrc
    obtain ⟨hT, hTFn, hSortFn⟩ := prom_drop_call_nostage_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step)
      $hrc $hnd $hns hdpsSpec hforDp hmk hlpc (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hlrc
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT hTFn hSortFn
  | some u =>
    rw [huwB] at hstNoStage4; try dsimp only at hstNoStage4
    subst huwB
    obtain ⟨uwRes, huwEq, hstNoStage4'⟩ := except_bind_ok hstNoStage4
    have hUwEq := except_pure_ok_eq huwEq; subst hUwEq; try dsimp only at hstNoStage4'
    obtain ⟨⟨mTerm, s3⟩, hlrc, hstNoStage5⟩ := except_bind_ok hstNoStage4'
    obtain ⟨mTerm', hmTermEq, hstNoStage6⟩ := except_bind_ok hstNoStage5
    have hmEq := except_pure_ok_eq hmTermEq; subst hmEq; try dsimp only at hstNoStage6
    have hst' := except_pure_ok_eq hstNoStage6; cases hst'
    have hEmpty : (!({} : Std.HashSet Nat).isEmpty) = false := rfl
    simp only [hEmpty, Bool.false_and, Bool.false_eq_true, ite_false] at hlrc
    obtain ⟨hT, hTFn, hSortFn⟩ := prom_drop_call_nostage_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step)
      $hrc $hnd $hns hdpsSpec hforDp hmk hlpc (Or.inr ⟨u, rfl, rfl, rfl, rfl⟩) hlrc
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT hTFn hSortFn))

local macro "solve_prom_drop_stage" T:term "," uwKindOf:term "," hemb:term "," uwB:ident "," packedSub:ident "," placeId:ident "," pId:ident "," hterm:ident "," hIn:ident "," hstmtsFn:ident "," hrc:ident "," hnd:ident "," hr:ident "," hlay:ident "," halt:ident "," hstStage:ident : tactic => `(tactic| (
  obtain ⟨mTy, hmty, hstStage1⟩ := except_bind_ok $hstStage
  cases hml : mTy.layout? $T with
  | none => rw [hml] at hstStage1; (conv at hstStage1 => lhs; whnf); cases hstStage1
  | some lay =>
    cases lay with
    | Slice _ _ | TraitObject _ | Tuple _ _ =>
      rw [hml] at hstStage1; (conv at hstStage1 => lhs; whnf); cases hstStage1
    | Sized sz' al' =>
      rw [hml] at hstStage1; try dsimp only at hstStage1
      cases hpsub : $packedSub with
      | some psub3 =>
        subst hpsub
        rcases psub3 with ⟨base, fromIdx, count⟩
        try dsimp only at hstStage1
        obtain ⟨dps, hdpsRaw, hstStage2⟩ := except_bind_ok hstStage1
        have hdpsSpec := spec_collect_place_term hdpsRaw
        obtain ⟨resDp, hforDp, hstStage3⟩ := except_bind_ok hstStage2
        obtain ⟨⟨mBase, s2⟩, hlp, hstStage4⟩ := except_bind_ok hstStage3
        try dsimp only at hstStage4
        obtain ⟨_, hStageEq, hstStage4⟩ := except_bind_ok hstStage4
        have hStageEq' := except_pure_ok_eq hStageEq; subst hStageEq'; try dsimp only at hstStage4
        cases huwB : $uwB with
        | none =>
          rw [huwB] at hstStage4; try dsimp only at hstStage4
          subst huwB
          obtain ⟨uwRes, huwEq, hstStage4'⟩ := except_bind_ok hstStage4
          have hUwEq := except_pure_ok_eq huwEq; subst hUwEq; try dsimp only at hstStage4'
          obtain ⟨uwRes2, huwEq2, hstStage4'⟩ := except_bind_ok hstStage4'
          have hUwEq2 := except_pure_ok_eq huwEq2; subst hUwEq2; try dsimp only at hstStage4'
          obtain ⟨⟨mTerm, s3⟩, hlrc, hstStage5⟩ := except_bind_ok hstStage4'
          obtain ⟨mTerm', hmTermEq, hstStage6⟩ := except_bind_ok hstStage5
          have hmEq := except_pure_ok_eq hmTermEq; subst hmEq; try dsimp only at hstStage6
          have hEmpty : (!({} : Std.HashSet Nat).isEmpty) = false := rfl
          simp only [hEmpty, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false] at hlrc hstStage6
          have hst' := except_pure_ok_eq hstStage6; cases hst'
          obtain ⟨hT, hTFn, hSortFn⟩ := prom_drop_call_stage_step (T := $T) (uwKindOf := $uwKindOf) (place := $placeId) (loc0 := $pId.1) (packedSub? := some (base, fromIdx, count)) $hemb
            (by solve_dp_step)
            $hrc $hnd $hr $hlay $halt hmty hml hdpsSpec hforDp
            (Or.inl ⟨base, fromIdx, count, mBase, rfl, hlp, rfl⟩)
            (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by simp only [hml]; exact hlrc)
          exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT (fun hcoh1 hrawEnd =>
            let ⟨ts, hEq, hts, he, hc⟩ := hTFn hcoh1 hrawEnd
            ⟨ts, by simp only [List.append_assoc] at hEq ⊢; exact hEq, hts, he, hc⟩) hSortFn
        | some u =>
          rw [huwB] at hstStage4; try dsimp only at hstStage4
          subst huwB
          obtain ⟨uwRes, huwEq, hstStage4'⟩ := except_bind_ok hstStage4
          have hUwEq := except_pure_ok_eq huwEq; subst hUwEq; try dsimp only at hstStage4'
          obtain ⟨uwRes2, huwEq2, hstStage4'⟩ := except_bind_ok hstStage4'
          have hUwEq2 := except_pure_ok_eq huwEq2; subst hUwEq2; try dsimp only at hstStage4'
          obtain ⟨⟨mTerm, s3⟩, hlrc, hstStage5⟩ := except_bind_ok hstStage4'
          obtain ⟨mTerm', hmTermEq, hstStage6⟩ := except_bind_ok hstStage5
          have hmEq := except_pure_ok_eq hmTermEq; subst hmEq; try dsimp only at hstStage6
          have hEmpty : (!({} : Std.HashSet Nat).isEmpty) = false := rfl
          simp only [hEmpty, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false] at hlrc hstStage6
          have hst' := except_pure_ok_eq hstStage6; cases hst'
          obtain ⟨hT, hTFn, hSortFn⟩ := prom_drop_call_stage_step (T := $T) (uwKindOf := $uwKindOf) (place := $placeId) (loc0 := $pId.1) (packedSub? := some (base, fromIdx, count)) $hemb
            (by solve_dp_step)
            $hrc $hnd $hr $hlay $halt hmty hml hdpsSpec hforDp
            (Or.inl ⟨base, fromIdx, count, mBase, rfl, hlp, rfl⟩)
            (Or.inr ⟨u, rfl, rfl, rfl, rfl⟩) (by simp only [hml]; exact hlrc)
          exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT (fun hcoh1 hrawEnd =>
            let ⟨ts, hEq, hts, he, hc⟩ := hTFn hcoh1 hrawEnd
            ⟨ts, by simp only [List.append_assoc] at hEq ⊢; exact hEq, hts, he, hc⟩) hSortFn
      | none =>
        subst hpsub
        try dsimp only at hstStage1
        obtain ⟨dps, hdpsRaw, hstStage2⟩ := except_bind_ok hstStage1
        have hdpsSpec := spec_collect_place_term hdpsRaw
        obtain ⟨resDp, hforDp, hstStage3⟩ := except_bind_ok hstStage2
        obtain ⟨⟨mPlace, s2⟩, hlp, hstStage4⟩ := except_bind_ok hstStage3
        try dsimp only at hstStage4
        obtain ⟨_, hStageEq, hstStage4⟩ := except_bind_ok hstStage4
        have hStageEq' := except_pure_ok_eq hStageEq; subst hStageEq'; try dsimp only at hstStage4
        cases huwB : $uwB with
        | none =>
          rw [huwB] at hstStage4; try dsimp only at hstStage4
          subst huwB
          obtain ⟨uwRes, huwEq, hstStage4'⟩ := except_bind_ok hstStage4
          have hUwEq := except_pure_ok_eq huwEq; subst hUwEq; try dsimp only at hstStage4'
          obtain ⟨uwRes2, huwEq2, hstStage4'⟩ := except_bind_ok hstStage4'
          have hUwEq2 := except_pure_ok_eq huwEq2; subst hUwEq2; try dsimp only at hstStage4'
          obtain ⟨⟨mTerm, s3⟩, hlrc, hstStage5⟩ := except_bind_ok hstStage4'
          obtain ⟨mTerm', hmTermEq, hstStage6⟩ := except_bind_ok hstStage5
          have hmEq := except_pure_ok_eq hmTermEq; subst hmEq; try dsimp only at hstStage6
          have hEmpty : (!({} : Std.HashSet Nat).isEmpty) = false := rfl
          simp only [hEmpty, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false] at hlrc hstStage6
          have hst' := except_pure_ok_eq hstStage6; cases hst'
          obtain ⟨hT, hTFn, hSortFn⟩ := prom_drop_call_stage_step (T := $T) (uwKindOf := $uwKindOf) (place := $placeId) (loc0 := $pId.1) (packedSub? := none) $hemb
            (by solve_dp_step)
            $hrc $hnd $hr $hlay $halt hmty hml hdpsSpec hforDp
            (Or.inr ⟨mPlace, rfl, hlp, rfl⟩)
            (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by simp only [hml]; exact hlrc)
          exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT (fun hcoh1 hrawEnd =>
            let ⟨ts, hEq, hts, he, hc⟩ := hTFn hcoh1 hrawEnd
            ⟨ts, by simp only [List.append_assoc] at hEq ⊢; exact hEq, hts, he, hc⟩) hSortFn
        | some u =>
          rw [huwB] at hstStage4; try dsimp only at hstStage4
          subst huwB
          obtain ⟨uwRes, huwEq, hstStage4'⟩ := except_bind_ok hstStage4
          have hUwEq := except_pure_ok_eq huwEq; subst hUwEq; try dsimp only at hstStage4'
          obtain ⟨uwRes2, huwEq2, hstStage4'⟩ := except_bind_ok hstStage4'
          have hUwEq2 := except_pure_ok_eq huwEq2; subst hUwEq2; try dsimp only at hstStage4'
          obtain ⟨⟨mTerm, s3⟩, hlrc, hstStage5⟩ := except_bind_ok hstStage4'
          obtain ⟨mTerm', hmTermEq, hstStage6⟩ := except_bind_ok hstStage5
          have hmEq := except_pure_ok_eq hmTermEq; subst hmEq; try dsimp only at hstStage6
          have hEmpty : (!({} : Std.HashSet Nat).isEmpty) = false := rfl
          simp only [hEmpty, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false] at hlrc hstStage6
          have hst' := except_pure_ok_eq hstStage6; cases hst'
          obtain ⟨hT, hTFn, hSortFn⟩ := prom_drop_call_stage_step (T := $T) (uwKindOf := $uwKindOf) (place := $placeId) (loc0 := $pId.1) (packedSub? := none) $hemb
            (by solve_dp_step)
            $hrc $hnd $hr $hlay $halt hmty hml hdpsSpec hforDp
            (Or.inr ⟨mPlace, rfl, hlp, rfl⟩)
            (Or.inr ⟨u, rfl, rfl, rfl, rfl⟩) (by simp only [hml]; exact hlrc)
          exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT (fun hcoh1 hrawEnd =>
            let ⟨ts, hEq, hts, he, hc⟩ := hTFn hcoh1 hrawEnd
            ⟨ts, by simp only [List.append_assoc] at hEq ⊢; exact hEq, hts, he, hc⟩) hSortFn))

local macro "solve_prom_call_elide_some" T:term "," uwKindOf:term "," hemb:term "," pId:ident "," hterm:ident "," hIn:ident "," hstmtsFn:ident "," hrc:term "," hargs:term "," hst:ident : tactic => `(tactic| (
  obtain ⟨dps, hdpsRaw, hst1⟩ := except_bind_ok $hst
  have hdpsSpec := spec_collect_place_term hdpsRaw
  obtain ⟨resDp, hforDp, hst2⟩ := except_bind_ok hst1
  obtain ⟨⟨mP, tree, s2⟩, hlpc, hst3⟩ := except_bind_ok hst2
  try dsimp only at hst3
  obtain ⟨retDps, hretDpsRaw, hst4⟩ := except_bind_ok hst3
  have hretDpsSpec := spec_collect_place_term hretDpsRaw
  obtain ⟨resRetDp, hforRetDp, hst5⟩ := except_bind_ok hst4
  obtain ⟨⟨mRet, s4⟩, hlpRet, hst6⟩ := except_bind_ok hst5
  try dsimp only at hst6
  simp only [bind, Except.bind, pure, Except.pure] at hst6
  split at hst6
  · rename_i hptCond
    cases hst6
    have hretAssignEq := specPlaceExprTy?_elide_ret_true
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      $pId.1 mRet hptCond
    obtain ⟨hT, hTFn⟩ := prom_call_elide_some_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step) (by solve_dp_step) $hrc $hargs hdpsSpec hforDp hlpc
      hretDpsSpec hforRetDp hlpRet hretAssignEq
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT hTFn (fun h => h)
  · rename_i hptCond
    cases hst6
    have hptCondF : _ = false := Bool.eq_false_iff.mpr hptCond
    have hretAssignEq := specPlaceExprTy?_elide_ret_false
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      $pId.1 mRet hptCondF
    obtain ⟨hT, hTFn⟩ := prom_call_elide_some_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step) (by solve_dp_step) $hrc $hargs hdpsSpec hforDp hlpc
      hretDpsSpec hforRetDp hlpRet hretAssignEq
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT
      (fun hcoh1 hrawEnd =>
        let ⟨ts, hEq, hts, he, hc⟩ := hTFn hcoh1 hrawEnd
        ⟨ts, by rw [List.append_nil] at hEq; exact hEq, hts, he, hc⟩)
      (fun h => h)))

local macro "solve_prom_call_elide_none" T:term "," uwKindOf:term "," hemb:term "," pId:ident "," hterm:ident "," hIn:ident "," hstmtsFn:ident "," hrc:term "," hnoAddr:term "," hst:ident : tactic => `(tactic| (
  obtain ⟨retDps, hretDpsRaw, hst1⟩ := except_bind_ok $hst
  have hretDpsSpec := spec_collect_place_term hretDpsRaw
  obtain ⟨resRetDp, hforRetDp, hst2⟩ := except_bind_ok hst1
  obtain ⟨⟨mRet, s2⟩, hlpRet, hst3⟩ := except_bind_ok hst2
  try dsimp only at hst3
  simp only [bind, Except.bind, pure, Except.pure] at hst3
  split at hst3
  · rename_i hptCond
    cases hst3
    have hretAssignEq := specPlaceExprTy?_elide_ret_true
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      $pId.1 mRet hptCond
    obtain ⟨hT, hTFn⟩ := prom_call_elide_none_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step) $hrc $hnoAddr hretDpsSpec hforRetDp hlpRet hretAssignEq
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT hTFn (fun h => h)
  · rename_i hptCond
    cases hst3
    have hptCondF : _ = false := Bool.eq_false_iff.mpr hptCond
    have hretAssignEq := specPlaceExprTy?_elide_ret_false
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      $pId.1 mRet hptCondF
    obtain ⟨hT, hTFn⟩ := prom_call_elide_none_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step) $hrc $hnoAddr hretDpsSpec hforRetDp hlpRet hretAssignEq
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT
      (fun hcoh1 hrawEnd =>
        let ⟨ts, hEq, hts, he, hc⟩ := hTFn hcoh1 hrawEnd
        ⟨ts, by rw [List.append_nil] at hEq; exact hEq, hts, he, hc⟩)
      (fun h => h)))

local macro "solve_prom_call_fallthrough" T:term "," uwKindOf:term "," hemb:term "," hterm:ident "," hIn:ident "," hstmtsFn:ident "," hnotElideProof:term "," hst:ident : tactic => `(tactic| (
  obtain ⟨dps, hdpsRaw, hst1⟩ := except_bind_ok $hst
  have hdpsSpec := spec_collect_term_term hdpsRaw
  obtain ⟨resDp, hforDp, hst2⟩ := except_bind_ok hst1
  obtain ⟨⟨mTerm, s2⟩, hlt, hst3⟩ := except_bind_ok hst2
  try dsimp only at hst3
  have hst' := except_pure_ok_eq hst3; cases hst'
  obtain ⟨hT, hTFn⟩ := prom_term_other_step (T := $T) (uwKindOf := $uwKindOf) $hemb
    (by solve_dp_step) hdpsSpec $hnotElideProof hforDp hlt
  exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb $hterm $hIn $hstmtsFn hT hTFn (fun h => h)))

local macro "solve_prom_blk_step" T:term "," bundle:term "," prog:term "," tbl:term "," env:term "," psub:term "," ltrees:term "," uwKindOf:term "," stFinal:term "," hemb:term : tactic => `(tactic| (
  intro x p st hst
  rcases x with ⟨bid, blk⟩
  dsimp only at hst
  obtain ⟨resIn, hforIn, hst⟩ := except_bind_ok hst
  have hIn : PromStateStep p.2.1 resIn.1 := by
    refine forIn_except_mono blk.statements (fun a b => PromStateStep a.1 b.1)
      (fun a => PromStateStep.refl a.1) (fun _ _ _ => PromStateStep.trans) _
      (fun s q _ hs => ?_) hforIn
    rcases prom_ite_except_elim hs with ⟨_, hs'⟩ | ⟨_, hs'⟩
    · obtain ⟨dps, _, hs'⟩ := except_bind_ok hs'
      obtain ⟨resDp, hforDp, hs'⟩ := except_bind_ok hs'
      have hdpRaw : PromStateStep q.1 resDp.1 :=
        prom_disc_places_loop_raw _ (by solve_dp_step) dps q.1 resDp.1 q.2 resDp.2 hforDp
      split at hs'
      · obtain ⟨mPt, _, hs'⟩ := except_bind_ok hs'
        split at hs'
        · obtain ⟨⟨mDest, st1⟩, hlp1, hs'⟩ := except_bind_ok hs'
          have hDestStep := PromStateStep.trans hdpRaw
            (lowerPlace?_step $T $bundle $env _ resDp.1 st1 mDest $psub {} $ltrees hlp1)
          try dsimp only at hs'
          split at hs'
          · rcases prom_ite_except_elim hs' with ⟨_, hs'⟩ | ⟨_, hs'⟩
            · obtain ⟨⟨mPlace, st2⟩, hlp2, hs'⟩ := except_bind_ok hs'
              simp only [bind, Except.bind, pure, Except.pure] at hs'
              cases hs'
              exact ⟨_, rfl, PromStateStep.trans hDestStep
                (lowerPlace?_step $T $bundle $env _ st1 st2 mPlace $psub {} $ltrees hlp2)⟩
            · obtain ⟨⟨ms, st2⟩, hls, hs'⟩ := except_bind_ok hs'
              cases hs'
              exact ⟨_, rfl, PromStateStep.trans hdpRaw
                (lowerStmt?_step $T $bundle $env _ resDp.1 st2 ms $psub {} $ltrees hls)⟩
          · obtain ⟨⟨ms, st2⟩, hls, hs'⟩ := except_bind_ok hs'
            cases hs'
            exact ⟨_, rfl, PromStateStep.trans hdpRaw
              (lowerStmt?_step $T $bundle $env _ resDp.1 st2 ms $psub {} $ltrees hls)⟩
        · obtain ⟨⟨mDest, st1⟩, hlp, hs'⟩ := except_bind_ok hs'
          split at hs' <;> ·
            have hs'' := except_pure_ok_eq hs'
            cases hs''
            exact ⟨_, rfl, PromStateStep.trans hdpRaw (lowerPlace?_step $T $bundle $env _ resDp.1 st1 mDest $psub {} $ltrees hlp)⟩
      · obtain ⟨⟨ms, st1⟩, hls, hs'⟩ := except_bind_ok hs'
        cases hs'
        exact ⟨_, rfl, PromStateStep.trans hdpRaw (lowerStmt?_step $T $bundle $env _ resDp.1 st1 ms $psub {} $ltrees hls)⟩
    · have hs'' := except_pure_ok_eq hs'; cases hs''; exact ⟨q, rfl, PromStateStep.refl _⟩
  have hstmtsFn : ∀ {stSuf : MonoState}, PromCacheKeysCoh p.2.1 → MonoState.RawSub resIn.1 stSuf →
      MonoState.RawSub stSuf $stFinal →
      PromStmtListRel $T $bundle $prog $tbl $env p.1 $psub $ltrees p.2.1 blk.statements resIn.2 resIn.1 ∧
      PromCacheKeysCoh resIn.1 := by
    intro stSuf hcoh0 hrawSuf hrawEnd
    have hres := prom_stmts_loop (T := $T) (bundle := $bundle) (prog := $prog) (tbl := $tbl)
      (env := $env) (curLocals := p.1) (promotedSubs := $psub) (localTrees := $ltrees)
      $hemb _ (fun s q _ hs => ?_) blk.statements p.2.1 resIn.1 [] resIn.2
      hcoh0 (MonoState.RawSub.trans hrawSuf hrawEnd) hforIn
    · simpa using hres
    rcases prom_ite_except_elim hs with ⟨hkeep, hs'⟩ | ⟨hnot, hs'⟩
    · have hkeepCond : PromKeepCond $psub p.1 s := prom_keep_cond $psub p.1 s _ hkeep
      obtain ⟨dps, hdpsRaw, hs'⟩ := except_bind_ok hs'
      have hdpsSpec : specCollectStmtNonEnumDiscPlaces? $T $bundle $env s = .ok dps := by
        solve_spec_collect_stmt hdpsRaw
      obtain ⟨resDp, hforDp, hs'⟩ := except_bind_ok hs'
      cases s with
      | Assign dest src =>
        cases src with
        | GetDiscriminant place opt =>
          cases opt with
          | some ptId =>
            dsimp only at hs'
            obtain ⟨mPt, hmPt, hs'⟩ := except_bind_ok hs'
            cases mPt with
            | Enum variants enumDiscTy discr sz al =>
              dsimp only at hs'
              obtain ⟨⟨mDest, stDest⟩, hlpDest, hs'⟩ := except_bind_ok hs'
              try dsimp only at hs'
              split at hs'
              · rename_i destIt hpeDestRaw
                have hpeDest : specPlaceExprTy? p.1 mDest = some (.Int destIt) :=
                  specPlaceExprTy?_of_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
                    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hpeDestRaw
                rcases prom_ite_except_elim hs' with ⟨hNe, hs'⟩ | ⟨hEq, hs'⟩
                · obtain ⟨⟨mPlace, st2⟩, hlpPlace, hs'⟩ := except_bind_ok hs'
                  simp only [bind, Except.bind, pure, Except.pure] at hs'
                  cases hs'
                  exact prom_stmt_enum_cast_step (T := $T) $hemb (by solve_dp_step)
                    hmPt hdpsSpec hforDp hlpDest hpeDest hNe hlpPlace
                · obtain ⟨⟨ms, st1⟩, hls, hs'⟩ := except_bind_ok hs'
                  cases hs'
                  have hEqF : (destIt != enumDiscTy) = false := Bool.eq_false_iff.mpr hEq
                  exact prom_stmt_emit_step (T := $T) $hemb (by solve_dp_step) hkeepCond
                    ⟨_, mDest, stDest, hmPt, hlpDest, by rw [hpeDest]; exact hEqF⟩ hdpsSpec hforDp hls
              · rename_i hpeNotInt
                obtain ⟨⟨ms, st1⟩, hls, hs'⟩ := except_bind_ok hs'
                cases hs'
                have hNotIntSpec := specPlaceExprTy?_not_int
                  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ _ _ => rfl) (fun _ _ _ => rfl) hpeNotInt
                exact prom_stmt_emit_step (T := $T) $hemb (by solve_dp_step) hkeepCond
                  ⟨_, mDest, stDest, hmPt, hlpDest, by
                    cases hsp : specPlaceExprTy? p.1 mDest with
                    | none => trivial
                    | some dty =>
                      cases dty with
                      | Int _ => rw [hsp] at hNotIntSpec; exact False.elim hNotIntSpec
                      | _ => trivial⟩
                  hdpsSpec hforDp hls
            | _ =>
              dsimp only at hs'
              obtain ⟨⟨mDest, st1⟩, hlp, hs'⟩ := except_bind_ok hs'
              try dsimp only at hs'
              split at hs'
              · rename_i hptCond
                have hs'' := except_pure_ok_eq hs'; cases hs''
                have hmValEq := specPlaceExprTy?_nonenum_val_true
                  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ _ _ => rfl) (fun _ _ _ => rfl) p.1 mDest hptCond
                exact prom_stmt_nonenum_step (T := $T) $hemb (by solve_dp_step) hmPt trivial hdpsSpec hforDp hlp hmValEq
              · rename_i hptCond
                have hs'' := except_pure_ok_eq hs'; cases hs''
                have hptCondF : _ = false := Bool.eq_false_iff.mpr hptCond
                have hmValEq := specPlaceExprTy?_nonenum_val_false
                  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ _ _ => rfl) (fun _ _ _ => rfl) p.1 mDest hptCondF
                exact prom_stmt_nonenum_step (T := $T) $hemb (by solve_dp_step) hmPt trivial hdpsSpec hforDp hlp hmValEq
          | none =>
            dsimp only at hs'
            obtain ⟨⟨ms, st1⟩, hls, hs'⟩ := except_bind_ok hs'
            cases hs'
            exact prom_stmt_emit_step (T := $T) $hemb (by solve_dp_step) hkeepCond trivial hdpsSpec hforDp hls
        | _ =>
          dsimp only at hs'
          obtain ⟨⟨ms, st1⟩, hls, hs'⟩ := except_bind_ok hs'
          cases hs'
          exact prom_stmt_emit_step (T := $T) $hemb (by solve_dp_step) hkeepCond trivial hdpsSpec hforDp hls
      | _ =>
        dsimp only at hs'
        obtain ⟨⟨ms, st1⟩, hls, hs'⟩ := except_bind_ok hs'
        cases hs'
        exact prom_stmt_emit_step (T := $T) $hemb (by solve_dp_step) hkeepCond trivial hdpsSpec hforDp hls
    · have hs'' := except_pure_ok_eq hs'
      subst hs''
      refine ⟨q, rfl, PromStateStep.refl _, [], (List.append_nil _).symm, fun hcoh _ => ?_⟩
      refine PromStmtListRel.skip ?_ (PromStmtListRel.nil q.1 hcoh)
      cases s with
      | StorageLive _ => first | (simp at hnot; done) | simpa using hnot
      | StorageDead _ => first | (simp at hnot; done) | simpa using hnot
      | Validate p' fnEntry =>
        cases fnEntry with
        | false =>
          have hempty : (({} : Std.HashSet Nat).isEmpty) = true := rfl
          simp only [hempty, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
            Bool.not_eq_true'] at hnot
          cases p' with
          | Local lid =>
            dsimp only at hnot
            cases hloc : p.1.get ⟨mkName lid⟩ with
            | none => simp [hloc] at hnot
            | some lty => rw [hloc] at hnot; exact ⟨lty, hloc, by simpa using hnot⟩
          | _ => simp at hnot
        | true =>
          exfalso
          have hempty : (({} : Std.HashSet Nat).isEmpty) = true := rfl
          simp [hempty] at hnot
      | _ => simp at hnot
  cases hterm : blk.terminator with
  | Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads =>
    rw [hterm] at hst; dsimp only at hst
    obtain ⟨rc, hrc, hst0⟩ := except_bind_ok hst
    obtain ⟨needsDrop, hnd, hst1⟩ := except_bind_ok hst0
    rcases prom_ite_except_elim hst1 with ⟨hndF, hstNoop⟩ | ⟨hndT, hstDrop⟩
    · have hndFalse : needsDrop = false := by simpa using hndF
      subst hndFalse
      obtain ⟨dps, hdpsRaw, hstNoop1⟩ := except_bind_ok hstNoop
      have hdpsSpec : specCollectPlaceNonEnumDiscPlaces? $T $bundle $env place = .ok dps := by
        solve_spec_collect_place hdpsRaw
      obtain ⟨resDp, hforDp, hstNoop2⟩ := except_bind_ok hstNoop1
      obtain ⟨⟨mPlace, tree, s2⟩, hlpc, hstNoop3⟩ := except_bind_ok hstNoop2
      dsimp only at hstNoop3
      have hst' := except_pure_ok_eq hstNoop3; cases hst'
      obtain ⟨hT, hTFn⟩ := prom_drop_noop_step (T := $T) (uwKindOf := $uwKindOf) $hemb (by solve_dp_step) hrc hnd hdpsSpec hforDp hlpc
      exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb hterm hIn hstmtsFn hT hTFn (fun h => h)
    · have hndTrue : needsDrop = true := by simpa using hndT
      subst hndTrue
      cases hpa' : packAlign? with
      | none =>
        rw [hpa'] at hstDrop; dsimp only at hstDrop
        obtain ⟨needStage, hst_ns, hstAfterNs⟩ := except_bind_ok hstDrop
        have hnsFalse : needStage = false := by cases hst_ns; rfl
        subst hnsFalse
        rw [ite_eq_right_of_eq_false _ _ (by decide)] at hstAfterNs
        have hns : packAlign? = none ∨ ∃ packN r sz al, packAlign? = some packN ∧
            resolvePoly? $T $bundle $env ty true = .ok r ∧
            r.pointee.layout = .Sized sz al ∧ (al.bytes.toNat > packN) = false := Or.inl hpa'
        solve_prom_drop_nostage $T, $uwKindOf, $hemb, unwindBlock, hterm, hIn, hstmtsFn, hrc, hnd, hns, hstAfterNs
      | some packN =>
        rw [hpa'] at hstDrop; dsimp only at hstDrop
        obtain ⟨r, hr, hstDrop1⟩ := except_bind_ok hstDrop
        cases hlay : r.pointee.layout with
        | Sized sz al =>
          rw [hlay] at hstDrop1; dsimp only at hstDrop1
          obtain ⟨needStage, hst_ns, hstAfterNs⟩ := except_bind_ok hstDrop1
          cases hst_ns
          rcases prom_ite_except_elim hstAfterNs with ⟨hstageT, hstStage⟩ | ⟨hstageF, hstNoStage⟩
          · have halt : (al.bytes.toNat > packN) = true := by simpa using hstageT
            subst hpa'
            solve_prom_drop_stage $T, $uwKindOf, $hemb, unwindBlock, packedSub?, place, p, hterm, hIn, hstmtsFn, hrc, hnd, hr, hlay, halt, hstStage
          · have halt : (al.bytes.toNat > packN) = false := by simpa using hstageF
            have hns : packAlign? = none ∨ ∃ packN r sz al, packAlign? = some packN ∧
                resolvePoly? $T $bundle $env ty true = .ok r ∧
                r.pointee.layout = .Sized sz al ∧ (al.bytes.toNat > packN) = false :=
              Or.inr ⟨packN, r, sz, al, hpa', hr, hlay, halt⟩
            solve_prom_drop_nostage $T, $uwKindOf, $hemb, unwindBlock, hterm, hIn, hstmtsFn, hrc, hnd, hns, hstNoStage
        | _ => rw [hlay] at hstDrop1; (conv at hstDrop1 => lhs; whnf); cases hstDrop1
  | Call callee cc args ret nextOpt unwindOpt =>
    rw [hterm] at hst; dsimp only at hst
    obtain ⟨rc, hrc, hst⟩ := except_bind_ok hst
    split at hst
    · split at hst
      · solve_prom_call_elide_some $T, $uwKindOf, $hemb, p, hterm, hIn, hstmtsFn, hrc, (⟨_, rfl⟩), hst
      · rename_i hne
        have hnoAddr : ¬∃ pEl pt, args = [.ByValue (.AddrOf pEl pt)] := fun ⟨pEl, pt, hEq⟩ => hne pEl pt hEq
        solve_prom_call_elide_none $T, $uwKindOf, $hemb, p, hterm, hIn, hstmtsFn, hrc, hnoAddr, hst
    · rename_i hRcNe
      have hRcNeNoop : rc ≠ .noopDestruct := fun hEq => hRcNe hEq
      solve_prom_call_fallthrough $T, $uwKindOf, $hemb, hterm, hIn, hstmtsFn, (⟨rc, hrc, hRcNeNoop⟩), hst
  | Goto _ | Switch _ _ _ | Unreachable | Intrinsic _ _ _ _ | CallIndirect _ _ _ _ _ _ | Return | StartUnwind _ _ | StopUnwind _ | ResumeUnwind =>
    rw [hterm] at hst; dsimp only at hst
    obtain ⟨dps, hdpsRaw, hst⟩ := except_bind_ok hst
    have hdpsSpec := spec_collect_term_term hdpsRaw
    obtain ⟨resDp, hforDp, hst⟩ := except_bind_ok hst
    obtain ⟨⟨mTerm, s2⟩, hlt, hst⟩ := except_bind_ok hst
    dsimp only at hst
    have hst' := except_pure_ok_eq hst; cases hst'
    obtain ⟨hT, hTFn⟩ := prom_term_other_step (T := $T) (uwKindOf := $uwKindOf) $hemb
      (by solve_dp_step) hdpsSpec (by trivial) hforDp hlt
    exact prom_finish_blk_inst (T := $T) (uwKindOf := $uwKindOf) $hemb hterm hIn hstmtsFn hT hTFn (fun h => h)))

private theorem appendPublishAndUnlock_spec (flagsToPublish : List GlobalName) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (nextBbId : Nat) (afterUnlockBb : BbName) :
    let res := appendPublishAndUnlock flagsToPublish lockName flagTmpLoc unitTmpLoc nextBbId afterUnlockBb
    res.1 = ⟨mkName nextBbId⟩ ∧
    res.2.2 = nextBbId + flagsToPublish.length + 1 ∧
    ∀ p ∈ res.2.1, ∃ id, nextBbId ≤ id ∧ id < res.2.2 ∧ p.1 = ⟨mkName id⟩ := by
  unfold appendPublishAndUnlock Id.run
  dsimp only [bind, pure]
  have hloop : ∀ (xs : List GlobalName) (curBbId : Nat) (out : List (BbName × BasicBlock)) (first : Bool),
      let r := forIn (m := Id) xs (curBbId, out, first) (fun fName acc =>
        let bb : BbName := ⟨mkName acc.1⟩
        let nxt : BbName := ⟨mkName (acc.1 + 1)⟩
        let fPtr : ValueExpr := .Constant (.GlobalPointer { name := fName, offset := Size.ZERO }) (.Ptr (.Raw .None))
        let stmts : List Statement := if acc.2.2 then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
        ForInStep.yield (acc.1 + 1, acc.2.1 ++ [(bb, {
          statements := stmts
          terminator := .Intrinsic .AtomicStore
            [fPtr, ValueExpr.Constant (.Int 2) (.Int { signed := .Unsigned, size := ⟨1⟩ })]
            (.Local unitTmpLoc) (some nxt)
          kind := .Regular
        })], false))
      r.1 = curBbId + xs.length ∧
      ∃ suff, r.2.1 = out ++ suff ∧
        ∀ p ∈ suff, ∃ id, curBbId ≤ id ∧ id < curBbId + xs.length ∧ p.1 = ⟨mkName id⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro curBbId out first
      exact ⟨rfl, [], List.append_nil _ |>.symm, fun _ hm => by cases hm⟩
    | cons f rest ih =>
      intro curBbId out first
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      have hrest := ih (curBbId + 1) (out ++ [(⟨mkName curBbId⟩, {
        statements := if first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
        terminator := .Intrinsic .AtomicStore
          [.Constant (.GlobalPointer { name := f, offset := Size.ZERO }) (.Ptr (.Raw .None)),
           ValueExpr.Constant (.Int 2) (.Int { signed := .Unsigned, size := ⟨1⟩ })]
          (.Local unitTmpLoc) (some ⟨mkName (curBbId + 1)⟩)
        kind := .Regular
      })]) false
      rcases hrest with ⟨hcur, suff, hout, hsuff⟩
      let hd : BbName × BasicBlock := (⟨mkName curBbId⟩, {
        statements := if first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
        terminator := .Intrinsic .AtomicStore
          [.Constant (.GlobalPointer { name := f, offset := Size.ZERO }) (.Ptr (.Raw .None)),
           ValueExpr.Constant (.Int 2) (.Int { signed := .Unsigned, size := ⟨1⟩ })]
          (.Local unitTmpLoc) (some ⟨mkName (curBbId + 1)⟩)
        kind := .Regular
      })
      refine ⟨by rw [hcur]; simp only [List.length_cons]; omega, hd :: suff, ?_, fun p hp => ?_⟩
      · rw [hout, List.append_assoc]; rfl
      · rcases List.mem_cons.mp hp with rfl | hm
        · exact ⟨curBbId, Nat.le_refl _, by simp only [List.length_cons]; omega, rfl⟩
        · rcases hsuff p hm with ⟨id, hlo, hhi, hnm⟩
          exact ⟨id, by omega, by simp only [List.length_cons]; omega, hnm⟩
  rcases hloop flagsToPublish nextBbId [] true with ⟨hcur, suff, hout, hsuff⟩
  refine ⟨rfl, by rw [hcur], fun p hp => ?_⟩
  dsimp only at hp hout ⊢
  rw [hout, List.nil_append, List.mem_append] at hp
  rcases hp with hs | hu
  · rcases hsuff p hs with ⟨id, hlo, hhi, hnm⟩
    exact ⟨id, hlo, by rw [hcur]; omega, hnm⟩
  · simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨nextBbId + flagsToPublish.length, Nat.le_add_right .., by rw [hcur]; omega, by simp only [hcur]⟩

private theorem appendStaticInitChain_spec (entries : List StaticInitEntry) (flagTmpLoc : LocalName)
    (nextBbId : Nat) (afterBb : BbName) :
    let res := appendStaticInitChain entries flagTmpLoc nextBbId afterBb
    res.2.2 = nextBbId + 3 * entries.length ∧
    ∀ p ∈ res.2.1, ∃ id, nextBbId ≤ id ∧ id < res.2.2 ∧ p.1 = ⟨mkName id⟩ := by
  cases entries with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons e0 es =>
    unfold appendStaticInitChain Id.run
    dsimp only [bind, pure]
    have hloop : ∀ (xs : List (StaticInitEntry × Nat)) (curBbId : Nat) (out : List (BbName × BasicBlock)),
        let r := forIn (m := Id) xs (curBbId, out) (fun (e, idx) acc =>
          let chkBb : BbName := ⟨mkName acc.1⟩
          let swBb : BbName := ⟨mkName (acc.1 + 1)⟩
          let callBb : BbName := ⟨mkName (acc.1 + 2)⟩
          let cur' := acc.1 + 3
          let contBb : BbName := if idx + 1 < (e0 :: es).length then ⟨mkName cur'⟩ else afterBb
          let flagPtrExpr : ValueExpr :=
            .Constant (.GlobalPointer { name := e.flagName, offset := Size.ZERO }) (.Ptr (.Raw .None))
          let bufPtrExpr : ValueExpr :=
            .Constant (.GlobalPointer { name := e.bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))
          ForInStep.yield (cur', acc.2 ++ [
            (chkBb, {
              statements := []
              terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some swBb)
              kind := .Regular
            }),
            (swBb, {
              statements := []
              terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 callBb).2) contBb
              kind := .Regular
            }),
            (callBb, {
              statements := []
              terminator := .Call (.Constant (.FnPointer e.initFnName) (.Ptr .FnPtr))
                e.initCc [] (.Deref bufPtrExpr e.gTy) (some contBb) none
              kind := .Regular
            })
          ]))
        r.1 = curBbId + 3 * xs.length ∧
        ∃ suff, r.2 = out ++ suff ∧
          ∀ p ∈ suff, ∃ id, curBbId ≤ id ∧ id < curBbId + 3 * xs.length ∧ p.1 = ⟨mkName id⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro curBbId out
        exact ⟨rfl, [], List.append_nil _ |>.symm, fun _ hm => by cases hm⟩
      | cons x rest ih =>
        intro curBbId out
        rw [List.forIn_cons]
        dsimp only [bind, pure]
        have hrest := ih (curBbId + 3) (out ++ [
          (⟨mkName curBbId⟩, {
            statements := []
            terminator := .Intrinsic .AtomicLoad
              [.Constant (.GlobalPointer { name := x.1.flagName, offset := Size.ZERO }) (.Ptr (.Raw .None))]
              (.Local flagTmpLoc) (some ⟨mkName (curBbId + 1)⟩)
            kind := .Regular
          }),
          (⟨mkName (curBbId + 1)⟩, {
            statements := []
            terminator := .Switch (.Load (.Local flagTmpLoc))
              ((SpecMap.empty.insert 0 ⟨mkName (curBbId + 2)⟩).2)
              (if x.2 + 1 < (e0 :: es).length then ⟨mkName (curBbId + 3)⟩ else afterBb)
            kind := .Regular
          }),
          (⟨mkName (curBbId + 2)⟩, {
            statements := []
            terminator := .Call (.Constant (.FnPointer x.1.initFnName) (.Ptr .FnPtr))
              x.1.initCc [] (.Deref (.Constant (.GlobalPointer { name := x.1.bufName, offset := Size.ZERO })
                (.Ptr (.Raw .None))) x.1.gTy)
              (some (if x.2 + 1 < (e0 :: es).length then ⟨mkName (curBbId + 3)⟩ else afterBb)) none
            kind := .Regular
          })
        ])
        rcases hrest with ⟨hcur, suff, hout, hsuff⟩
        let hb1 : BbName × BasicBlock := (⟨mkName curBbId⟩, {
          statements := []
          terminator := .Intrinsic .AtomicLoad
            [.Constant (.GlobalPointer { name := x.1.flagName, offset := Size.ZERO }) (.Ptr (.Raw .None))]
            (.Local flagTmpLoc) (some ⟨mkName (curBbId + 1)⟩)
          kind := .Regular
        })
        let hb2 : BbName × BasicBlock := (⟨mkName (curBbId + 1)⟩, {
          statements := []
          terminator := .Switch (.Load (.Local flagTmpLoc))
            ((SpecMap.empty.insert 0 ⟨mkName (curBbId + 2)⟩).2)
            (if x.2 + 1 < (e0 :: es).length then ⟨mkName (curBbId + 3)⟩ else afterBb)
          kind := .Regular
        })
        let hb3 : BbName × BasicBlock := (⟨mkName (curBbId + 2)⟩, {
          statements := []
          terminator := .Call (.Constant (.FnPointer x.1.initFnName) (.Ptr .FnPtr))
            x.1.initCc [] (.Deref (.Constant (.GlobalPointer { name := x.1.bufName, offset := Size.ZERO })
              (.Ptr (.Raw .None))) x.1.gTy)
            (some (if x.2 + 1 < (e0 :: es).length then ⟨mkName (curBbId + 3)⟩ else afterBb)) none
          kind := .Regular
        })
        refine ⟨by rw [hcur]; simp only [List.length_cons]; omega, hb1 :: hb2 :: hb3 :: suff, ?_, fun p hp => ?_⟩
        · rw [hout, List.append_assoc]; rfl
        · simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | hm
          · exact ⟨curBbId, Nat.le_refl _, by simp only [List.length_cons]; omega, rfl⟩
          · exact ⟨curBbId + 1, by omega, by simp only [List.length_cons]; omega, rfl⟩
          · exact ⟨curBbId + 2, by omega, by simp only [List.length_cons]; omega, rfl⟩
          · rcases hsuff p hm with ⟨id, hlo, hhi, hnm⟩
            exact ⟨id, by omega, by simp only [List.length_cons]; omega, hnm⟩
    rcases hloop ((e0 :: es).zipIdx) nextBbId [] with ⟨hcur, suff, hout, hsuff⟩
    simp only [List.length_zipIdx, List.nil_append] at hcur hout
    refine ⟨hcur, fun p hp => ?_⟩
    rw [hout] at hp
    rcases hsuff p hp with ⟨id, hlo, hhi, hnm⟩
    exact ⟨id, hlo, by rw [hcur]; simp only [List.length_zipIdx] at hhi; exact hhi, hnm⟩

private theorem internInst_all_spec (st : MonoState) (k : MonoKey) :
    MonoState.RawSub st (internInst st k).2 ∧
    (internInst st k).2.constInitCaches = st.constInitCaches ∧
    (internInst st k).2.staticInitLockGlobal? = st.staticInitLockGlobal? ∧
    (∀ d, d ∈ st.staticInitData → d ∈ (internInst st k).2.staticInitData) ∧
    (∀ d, d ∈ (internInst st k).2.staticInitData → d ∈ st.staticInitData) ∧
    (∀ g, g ∈ st.promotedGlobals → g ∈ (internInst st k).2.promotedGlobals) := by
  rcases internInst_preserves_constAndProm st k with ⟨hc, hl, hs, hp⟩
  exact ⟨internInst_rawSub st k, hc, hl, fun d hd => by rw [hs]; exact hd,
    fun d hd => by rw [← hs]; exact hd, fun g hg => by rw [hp]; exact hg⟩

private theorem ins_mem_or (ins : Nat → List Nat → List Nat)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ins x (y :: ys) =
      if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins x ys)
    (x : Nat) (ys : List Nat) : ∀ z ∈ ins x ys, z = x ∨ z ∈ ys := by
  induction ys with
  | nil =>
    rw [hnil]; intro z hz
    simp only [List.mem_singleton] at hz; exact Or.inl hz
  | cons w ws ihw =>
    rw [hcons]; intro z hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr hz'
    · split at hz
      · exact Or.inr hz
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ihw z hz' with rfl | hz''
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hz'')

private theorem foldl_ins_mem (ins : Nat → List Nat → List Nat)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ins x (y :: ys) =
      if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins x ys)
    (xs init : List Nat) :
    ∀ z ∈ xs.foldl (fun acc x => ins x acc) init, z ∈ xs ∨ z ∈ init := by
  induction xs generalizing init with
  | nil => intro z hz; exact Or.inr hz
  | cons x rest ih =>
    intro z hz
    simp only [List.foldl_cons] at hz
    rcases ih (ins x init) z hz with hrest | hacc
    · exact Or.inl (List.mem_cons_of_mem _ hrest)
    · rcases ins_mem_or ins hnil hcons x init z hacc with rfl | hinit
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hinit

private theorem foldl_ins_mem_nil (ins : Nat → List Nat → List Nat)
    (xs : List Nat) (z : Nat)
    (hz : z ∈ xs.foldl (fun acc x => ins x acc) [])
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ins x (y :: ys) =
      if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins x ys) :
    z ∈ xs :=
  (foldl_ins_mem ins hnil hcons xs [] z hz).resolve_right (fun h => by cases h)

local macro "solve_staticInit_step" T:term "," bundle:term : tactic => `(tactic| (
  intro x p st hs
  try dsimp only at hs
  obtain ⟨rE, hE, hs'⟩ := except_bind_ok hs
  have hstEq := except_pure_ok_eq hs'
  subst hstEq
  conv at hE => lhs; whnf
  obtain ⟨rBuf, hBuf, hE⟩ := except_bind_ok hE
  cases hE
  conv at hBuf => lhs; whnf
  try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  cases hglob : ($bundle:term).globals.find? (·.id == x.1) with
  | none => rw [hglob] at hBuf; cases hBuf
  | some g =>
    rw [hglob] at hBuf; try dsimp only at hBuf
    split at hBuf <;> try (cases hBuf; done)
    rename_i hnstat
    have hstat : g.isStatic = true := by
      cases hgs : g.isStatic
      · rw [hgs] at hnstat; exact absurd (by decide) hnstat
      · rfl
    split at hBuf <;> try (cases hBuf; done)
    rename_i hntl
    have htl : g.isThreadLocal = false := by
      cases hgtl : g.isThreadLocal
      · rfl
      · rw [hgtl] at hntl; exact absurd rfl hntl
    cases hinit : g.initFun? with
    | none => rw [hinit] at hBuf; cases hBuf
    | some initFid =>
      rw [hinit] at hBuf; try dsimp only at hBuf
      cases hgty : resolvePolyTy? $T:term $bundle:term { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
      | error _ => rw [hgty] at hBuf; cases hBuf
      | ok gTy =>
        rw [hgty] at hBuf; try dsimp only at hBuf
        cases hlay : gTy.layout? $T:term with
        | none => rw [hlay] at hBuf; cases hBuf
        | some lay =>
          cases lay with
          | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hBuf; cases hBuf
          | Sized sz al =>
            rw [hlay] at hBuf; try dsimp only at hBuf
            cases hpf : findFun? $bundle:term initFid with
            | error _ => rw [hpf] at hBuf; cases hBuf
            | ok initPf =>
              rw [hpf] at hBuf; try dsimp only at hBuf
              split at hBuf <;> try (cases hBuf; done)
              rename_i hEmptyArgs
              have hInitArgsNil : initPf.args = [] := by
                cases hpa : initPf.args with
                | nil => rfl
                | cons _ _ => rw [hpa] at hEmptyArgs; exact absurd rfl hEmptyArgs
              obtain ⟨iTys, hiTys, hBuf⟩ := except_bind_ok hBuf
              obtain ⟨iConsts, hiConsts, hBuf⟩ := except_bind_ok hBuf
              obtain ⟨⟨iTrs, iTrParents⟩, hiTrs, hBuf⟩ := except_bind_ok hBuf
              cases hretLoc : initPf.locals.find? (fun p => p.1 == initPf.ret) with
              | none => rw [hretLoc] at hBuf; cases hBuf
              | some pRet =>
                rcases pRet with ⟨pRet1, initRetPoly⟩
                rw [hretLoc] at hBuf; try dsimp only at hBuf
                have hpredRet := List.find?_some hretLoc
                have hpRet1 : pRet1 = initPf.ret := beq_iff_eq.mp hpredRet
                have hretLoc' : initPf.locals.find? (·.1 == initPf.ret) = some (initPf.ret, initRetPoly) := by
                  rw [hpRet1] at hretLoc; exact hretLoc
                obtain ⟨initRetTy, hresRet, hBuf⟩ := except_bind_ok hBuf
                split at hBuf <;> try (cases hBuf; done)
                rename_i hTyNe
                have hRetTyEq : initRetTy = gTy := by
                  cases hb : (initRetTy == gTy)
                  · simp only [bne, hb, Bool.not_false] at hTyNe; exact absurd trivial hTyNe
                  · exact beq_iff_eq.mp hb
                cases hfind : p.1.staticInitData.find? (fun q => q.1 == x.1) with
                | some p0 =>
                  rcases p0 with ⟨p0_1, p0_21, p0_22⟩
                  rw [hfind] at hBuf; try dsimp only at hBuf; cases hBuf
                  have hpred := List.find?_some hfind
                  have hmem := List.mem_of_find?_eq_some hfind
                  have hp0 : p0_1 = x.1 := of_decide_eq_true hpred
                  subst hp0
                  exact ⟨_, _, rfl, (internInst_all_spec _ _).1, (internInst_all_spec _ _).2.1,
                    (internInst_all_spec _ _).2.2.1,
                    (fun hcoh => (internInst_assignedCoh _ _ hcoh).1),
                    (fun hnd => (congrArg (fun l => (l.map Prod.fst).Nodup)
                      (internInst_preserves_constAndProm _ _).2.2.1).mpr hnd),
                    (internInst_all_spec _ _).2.2.2.1, rfl,
                    g, initFid, { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents },
                    initPf, sz, al, _,
                    (by first | exact hglob | rfl), hstat, htl, (by first | exact hinit | rfl),
                    (by first | exact hpf | rfl), hInitArgsNil,
                    (by first | exact hiTys | rfl), (by first | exact hiConsts | rfl),
                    (by first | exact hiTrs | rfl),
                    ⟨initRetPoly, hretLoc', by rw [← hRetTyEq]; exact hresRet⟩, rfl,
                    (by first | exact hgty | rfl), (by first | exact hlay | rfl),
                    (internInst_all_spec _ _).2.2.2.1 _ hmem,
                    (by
                      intro cg hcg
                      conv at hcg => arg 1; whnf
                      have hm := foldl_ins_mem_nil _ _ cg hcg (fun _ => rfl) (fun _ _ _ => rfl)
                      have hm' := (List.mem_filter.mp hm).1
                      first
                      | exact List.mem_append_right _ (List.mem_of_mem_drop hm')
                      | (rcases List.mem_append.mp hm' with hl | hr
                         · exact List.mem_append_left _ (List.mem_of_mem_drop hl)
                         · exact List.mem_append_right _ hr)),
                    ⟨p.1, MonoState.RawSub.refl _, (fun hcoh => hcoh), rfl, MonoState.RawSub.refl _⟩,
                    fun gid' bn' fn' hm => Or.inl ((internInst_all_spec _ _).2.2.2.2.1 _ hm),
                    Or.inl hmem,
                    fun hdisj _ => hdisj.of_eq (internInst_all_spec _ _).1.nextProm_le
                      (internInst_preserves_constAndProm _ _).2.1
                      (internInst_preserves_constAndProm _ _).2.2.1
                      (internInst_preserves_constAndProm _ _).1⟩
                | none =>
                  rw [hfind] at hBuf; try dsimp only at hBuf; cases hBuf
                  have hbufRaw : MonoState.RawSub p.1 { p.1 with
                      nextPromotedGlobalId := p.1.nextPromotedGlobalId + 1 + 1
                      staticInitData := (x.1, ⟨mkName p.1.nextPromotedGlobalId⟩,
                        ⟨mkName (p.1.nextPromotedGlobalId + 1)⟩) :: p.1.staticInitData
                      promotedGlobals := (⟨mkName p.1.nextPromotedGlobalId⟩,
                          { bytes := List.replicate sz.bytes.toNat none, relocations := [],
                            align := if g.align.bytes > al.bytes then g.align else al }) ::
                        (⟨mkName (p.1.nextPromotedGlobalId + 1)⟩,
                          { bytes := [some 0], relocations := [], align := Align.ONE }) :: p.1.promotedGlobals } :=
                    { MonoState.RawSub.refl _ with
                      nextProm_le := by dsimp only; omega
                      staticInitData_ext := ⟨[_], rfl⟩
                      promoted_ext := ⟨[_, _], rfl⟩
                      promoted_new := fun q hq => by
                        dsimp only at hq; simp only [List.mem_cons] at hq
                        rcases hq with h0 | h0 | hq
                        · exact Or.inr ⟨p.1.nextPromotedGlobalId, Nat.le_refl _, by dsimp only; omega, congrArg Prod.fst h0⟩
                        · exact Or.inr ⟨p.1.nextPromotedGlobalId + 1, Nat.le_succ _, by dsimp only; omega, congrArg Prod.fst h0⟩
                        · exact Or.inl hq }
                  refine ⟨_, _, rfl, MonoState.RawSub.trans hbufRaw (internInst_all_spec _ _).1,
                    (internInst_all_spec _ _).2.1, (internInst_all_spec _ _).2.2.1,
                    (fun hcoh => by
                      refine (internInst_assignedCoh _ _ ?_).1
                      exact ⟨hcoh.1, hcoh.2.1, hcoh.2.2⟩),
                    (fun hnd => (congrArg (fun l => (l.map Prod.fst).Nodup)
                      (internInst_preserves_constAndProm _ _).2.2.1).mpr (by
                        dsimp only
                        rw [List.map_cons, List.nodup_cons]
                        refine ⟨fun hmem => ?_, hnd⟩
                        rcases List.mem_map.mp hmem with ⟨q, hq, hq1⟩
                        exact absurd (beq_iff_eq.mpr hq1) (List.find?_eq_none.mp hfind q hq))),
                    fun d hd => (internInst_all_spec _ _).2.2.2.1 _ (List.mem_cons_of_mem _ hd), rfl,
                    g, initFid, { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents },
                    initPf, sz, al, _,
                    (by first | exact hglob | rfl), hstat, htl, (by first | exact hinit | rfl),
                    (by first | exact hpf | rfl), hInitArgsNil,
                    (by first | exact hiTys | rfl), (by first | exact hiConsts | rfl),
                    (by first | exact hiTrs | rfl),
                    ⟨initRetPoly, hretLoc', by rw [← hRetTyEq]; exact hresRet⟩, rfl,
                    (by first | exact hgty | rfl), (by first | exact hlay | rfl),
                    (internInst_all_spec _ _).2.2.2.1 _ (List.mem_cons_self ..),
                    (by
                      intro cg hcg
                      conv at hcg => arg 1; whnf
                      have hm := foldl_ins_mem_nil _ _ cg hcg (fun _ => rfl) (fun _ _ _ => rfl)
                      have hm' := (List.mem_filter.mp hm).1
                      first
                      | exact List.mem_append_right _ (List.mem_of_mem_drop hm')
                      | (rcases List.mem_append.mp hm' with hl | hr
                         · exact List.mem_append_left _ (List.mem_of_mem_drop hl)
                         · exact List.mem_append_right _ hr)),
                    ⟨_, hbufRaw, (fun hcoh => ⟨hcoh.1, hcoh.2.1, hcoh.2.2⟩), rfl, MonoState.RawSub.refl _⟩, ?_,
                    Or.inr ⟨(internInst_all_spec _ _).2.2.2.2.2 _ (List.mem_cons_self ..),
                      (internInst_all_spec _ _).2.2.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩,
                    fun hdisj hfitCur => hdisj.cons_staticInitData
                      (Nat.le_trans (by dsimp only; omega) (internInst_all_spec _ _).1.nextProm_le)
                      hfitCur
                      (internInst_preserves_constAndProm _ _).2.1
                      (internInst_preserves_constAndProm _ _).2.2.1
                      (internInst_preserves_constAndProm _ _).1⟩
                  · intro gid' bn' fn' hm
                    rcases List.mem_cons.mp ((internInst_all_spec _ _).2.2.2.2.1 _ hm) with hhead | htail
                    · exact Or.inr (by cases hhead; exact ⟨rfl, rfl, rfl⟩)
                    · exact Or.inl htail
))

private theorem rawSub_staticInitData_sub {st1 st2 : MonoState} {prog : Program} {tbl : MonoTables}
    (hraw : MonoState.RawSub st1 st2) (hemb : MonoTables.Embedded st2 prog tbl)
    {gid : Nat} {pair : GlobalName × GlobalName}
    (h : (st1.staticInitData.reverse.find? (fun p => p.1 == gid)).map Prod.snd = some pair) :
    tbl.staticInitData gid = some pair := by
  rcases hraw.staticInitData_ext with ⟨pref, hp⟩
  exact hemb.staticInitData_sub gid pair (by rw [hp]; exact list_find?_reverse_append_left pref _ _ _ h)

private theorem staticInitEntries_loop_wf {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {gids allowedCyclicGids : List Nat} {cur0 stEnd stFinal : MonoState}
    {entries : List StaticInitEntry}
    {stepFn : Nat × Nat → MonoState × List StaticInitEntry →
      Except String (ForInStep (MonoState × List StaticInitEntry))}
    (hrawEnd : MonoState.RawSub stEnd stFinal)
    (hfit : stFinal.nextPromotedGlobalId < UInt32.size)
    (hemb : MonoTables.Embedded stFinal prog tbl)
    (hfor : forIn gids.zipIdx (cur0, ([] : List StaticInitEntry)) stepFn = .ok (stEnd, entries))
    (hstep_wf : ∀ (x : Nat × Nat) (p : MonoState × List StaticInitEntry)
        (st : ForInStep (MonoState × List StaticInitEntry)),
      stepFn x p = .ok st →
      ∃ e curSt', st = .yield (curSt', p.2 ++ [e]) ∧
        MonoState.RawSub p.1 curSt' ∧
        curSt'.constInitCaches = p.1.constInitCaches ∧
        curSt'.staticInitLockGlobal? = p.1.staticInitLockGlobal? ∧
        (AssignedCoh p.1 → AssignedCoh curSt') ∧
        ((p.1.staticInitData.map Prod.fst).Nodup → (curSt'.staticInitData.map Prod.fst).Nodup) ∧
        (∀ d ∈ p.1.staticInitData, d ∈ curSt'.staticInitData) ∧
        e.gid = x.1 ∧
        ∃ (g : PolyGlobalDecl) (initFid : Nat) (initEnv : MonoEnv) (initPf : PolyFunction)
          (sz : Specr.Size) (al : Specr.Align) (cyclicGids : List Nat),
          bundle.globals.find? (·.id == x.1) = some g ∧
          g.isStatic = true ∧ g.isThreadLocal = false ∧ g.initFun? = some initFid ∧
          findFun? bundle initFid = .ok initPf ∧
          initPf.args = [] ∧
          g.initTypeArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true) =
            .ok initEnv.tyArgs ∧
          g.initConstArgs.mapM (resolveConstInt? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) =
            .ok initEnv.constArgs ∧
          resolveTraitRefsWithParents? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.initTraitRefs =
            .ok (initEnv.traitArgs, initEnv.traitArgParents) ∧
          (∃ initRetPoly,
            initPf.locals.find? (·.1 == initPf.ret) = some (initPf.ret, initRetPoly) ∧
            resolvePolyTy? T bundle initEnv initRetPoly = .ok e.gTy) ∧
          e.initCc = initPf.callingConvention ∧
          resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok e.gTy ∧
          e.gTy.layout? T = some (.Sized sz al) ∧
          (x.1, e.bufName, e.flagName) ∈ curSt'.staticInitData ∧
          (∀ cg ∈ cyclicGids, cg ∈ allowedCyclicGids) ∧
          (∃ preSt : MonoState, MonoState.RawSub p.1 preSt ∧ (AssignedCoh p.1 → AssignedCoh preSt) ∧
            (let ik : MonoKey := ⟨initFid, initEnv, true, cyclicGids, []⟩
             e.initFnName = (internInst preSt ik).1 ∧ MonoState.RawSub (internInst preSt ik).2 curSt')) ∧
          (∀ gid' bn' fn', (gid', bn', fn') ∈ curSt'.staticInitData →
            (gid', bn', fn') ∈ p.1.staticInitData ∨
            (gid' = x.1 ∧ bn' = e.bufName ∧ fn' = e.flagName)) ∧
          ((x.1, e.bufName, e.flagName) ∈ p.1.staticInitData ∨
            ((e.bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ curSt'.promotedGlobals ∧
             (e.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ curSt'.promotedGlobals)) ∧
          (CacheIdsDisj p.1 → curSt'.nextPromotedGlobalId < UInt32.size → CacheIdsDisj curSt')) :
    MonoState.RawSub cur0 stEnd ∧
    stEnd.constInitCaches = cur0.constInitCaches ∧
    stEnd.staticInitLockGlobal? = cur0.staticInitLockGlobal? ∧
    (AssignedCoh cur0 → AssignedCoh stEnd) ∧
    entries.map (·.gid) = gids ∧
    (∀ d ∈ cur0.staticInitData, d ∈ stEnd.staticInitData) ∧
    (∀ gid' bn' fn', (gid', bn', fn') ∈ stEnd.staticInitData →
      (gid', bn', fn') ∈ cur0.staticInitData ∨
      (∃ g' gTy' sz' al',
        bundle.globals.find? (·.id == gid') = some g' ∧
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g'.ty = .ok gTy' ∧
        gTy'.layout? T = some (.Sized sz' al') ∧
        (bn', { bytes := List.replicate sz'.bytes.toNat none, relocations := [], align := if g'.align.bytes > al'.bytes then g'.align else al' }) ∈ stEnd.promotedGlobals ∧
        (fn', { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ stEnd.promotedGlobals)) ∧
    (AssignedCoh cur0 → (cur0.staticInitData.map Prod.fst).Nodup →
      (∀ gid bn fn, (gid, bn, fn) ∈ cur0.staticInitData →
        (fn, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ cur0.promotedGlobals ∧
        ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
          resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
          gTy.layout? T = some (.Sized sz al) →
          (bn, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ cur0.promotedGlobals) →
      (stEnd.staticInitData.map Prod.fst).Nodup ∧
      (CacheIdsDisj cur0 → CacheIdsDisj stEnd) ∧
      ∀ e ∈ entries, StaticInitEntryWf T bundle prog tbl cur0 stEnd e allowedCyclicGids) := by
  have hembEnd : PromRawEmbedded stEnd prog tbl :=
    PromRawEmbedded.of_embedded hrawEnd hemb
  have hmapGid : ∀ (xs : List (Nat × Nat)) (a0 : MonoState × List StaticInitEntry),
      forIn xs a0 stepFn = .ok (stEnd, entries) →
      entries.map (·.gid) = a0.2.map (·.gid) ++ xs.map Prod.fst := by
    intro xs
    induction xs with
    | nil =>
      intro a0 hy
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hy
      cases hy; simp
    | cons x rest ih =>
      intro a0 hy
      rw [List.forIn_cons] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨eNew, curSt', rfl, _, _, _, _, _, _, hgidE, _⟩ := hstep_wf x a0 st hst
      dsimp only at hy
      rw [ih _ hy]
      simp [List.map_append, hgidE, List.append_assoc]
  have hmapGids : entries.map (·.gid) = gids := by
    have hzip : ∀ (xs : List Nat) (k : Nat), (xs.zipIdx k).map Prod.fst = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x rest ih => intro k; simp [List.zipIdx_cons, ih (k + 1)]
    have h0 := hmapGid gids.zipIdx (cur0, []) hfor
    simpa [hzip gids 0] using h0
  let Inv : MonoState × List StaticInitEntry → Prop := fun p =>
    MonoState.RawSub cur0 p.1 ∧
    p.1.constInitCaches = cur0.constInitCaches ∧
    p.1.staticInitLockGlobal? = cur0.staticInitLockGlobal? ∧
    (AssignedCoh cur0 → AssignedCoh p.1) ∧
    ((cur0.staticInitData.map Prod.fst).Nodup → (p.1.staticInitData.map Prod.fst).Nodup) ∧
    (∀ d ∈ cur0.staticInitData, d ∈ p.1.staticInitData) ∧
    (∀ gid' bn' fn', (gid', bn', fn') ∈ p.1.staticInitData →
      (gid', bn', fn') ∈ cur0.staticInitData ∨
      (∃ g' gTy' sz' al',
        bundle.globals.find? (·.id == gid') = some g' ∧
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g'.ty = .ok gTy' ∧
        gTy'.layout? T = some (.Sized sz' al') ∧
        (bn', { bytes := List.replicate sz'.bytes.toNat none, relocations := [], align := if g'.align.bytes > al'.bytes then g'.align else al' }) ∈ p.1.promotedGlobals ∧
        (fn', { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ p.1.promotedGlobals)) ∧
    (CacheIdsDisj cur0 → p.1.nextPromotedGlobalId < UInt32.size → CacheIdsDisj p.1) ∧
    ∀ e ∈ p.2, ∃ (g : PolyGlobalDecl) (initFid : Nat) (initEnv : MonoEnv) (initPf : PolyFunction)
        (sz : Specr.Size) (al : Specr.Align) (cyclicGids : List Nat),
      bundle.globals.find? (·.id == e.gid) = some g ∧
      g.isStatic = true ∧ g.isThreadLocal = false ∧ g.initFun? = some initFid ∧
      findFun? bundle initFid = .ok initPf ∧
      initPf.args = [] ∧
      g.initTypeArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true) =
        .ok initEnv.tyArgs ∧
      g.initConstArgs.mapM (resolveConstInt? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) =
        .ok initEnv.constArgs ∧
      resolveTraitRefsWithParents? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.initTraitRefs =
        .ok (initEnv.traitArgs, initEnv.traitArgParents) ∧
      (∃ initRetPoly,
        initPf.locals.find? (·.1 == initPf.ret) = some (initPf.ret, initRetPoly) ∧
        resolvePolyTy? T bundle initEnv initRetPoly = .ok e.gTy) ∧
      e.initCc = initPf.callingConvention ∧
      resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok e.gTy ∧
      e.gTy.layout? T = some (.Sized sz al) ∧
      (e.gid, e.bufName, e.flagName) ∈ p.1.staticInitData ∧
      (∀ cg ∈ cyclicGids, cg ∈ allowedCyclicGids) ∧
      (∃ preSt : MonoState, MonoState.RawSub cur0 preSt ∧ (AssignedCoh cur0 → AssignedCoh preSt) ∧
        (let ik : MonoKey := ⟨initFid, initEnv, true, cyclicGids, []⟩
         e.initFnName = (internInst preSt ik).1 ∧ MonoState.RawSub (internInst preSt ik).2 p.1)) ∧
      ((e.gid, e.bufName, e.flagName) ∈ cur0.staticInitData ∨
        ((e.bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ p.1.promotedGlobals ∧
         (e.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ p.1.promotedGlobals))
  have hinv : Inv (stEnd, entries) := by
    refine list_forIn_except_inv gids.zipIdx (cur0, []) (stEnd, entries) _ Inv
      ⟨MonoState.RawSub.refl _, rfl, rfl, (fun h => h), (fun h => h), (fun _ h => h),
        (fun _ _ _ hm => Or.inl hm), (fun h _ => h), (fun _ hm => by cases hm)⟩
      (fun x _ p hp st hstep => by
        obtain ⟨eNew, curSt', rfl, hrawE, hcE, hlockE, hcohE, hndE, hsidFwd, hgidE,
          g, initFid, initEnv, initPf, sz, al, cg,
          hglob, hstat, htl, hinit, hpf, hargsNil, hiTys, hiConsts, hiTrs, hretPoly,
          hcc, hgty, hlay, hsid, hcgAllowed, ⟨preSt, hpreSub, hpreCoh, heFnEq, hprePost⟩,
          hsidPres, hbufOrHit, hdisjStep⟩ := hstep_wf x p st hstep
        rcases hrawE.promoted_ext with ⟨prefP, hprefP⟩
        refine ⟨MonoState.RawSub.trans hp.1 hrawE, hcE.trans hp.2.1, hlockE.trans hp.2.2.1,
          (fun h0 => hcohE (hp.2.2.2.1 h0)),
          (fun h0 => hndE (hp.2.2.2.2.1 h0)),
          (fun d hd => hsidFwd d (hp.2.2.2.2.2.1 d hd)), (fun gid' bn' fn' hm => ?_),
          (fun h0 hcurFit => hdisjStep (hp.2.2.2.2.2.2.2.1 h0 (Nat.lt_of_le_of_lt hrawE.nextProm_le hcurFit)) hcurFit),
          (fun e he => ?_)⟩
        · rcases hsidPres gid' bn' fn' hm with hprev | ⟨rfl, rfl, rfl⟩
          · rcases hp.2.2.2.2.2.2.1 gid' bn' fn' hprev with h0 | ⟨g', gt', s, a, hg', hgt', hl', hb, hf⟩
            · exact Or.inl h0
            · exact Or.inr ⟨g', gt', s, a, hg', hgt', hl',
                by rw [hprefP]; exact List.mem_append_right prefP hb,
                by rw [hprefP]; exact List.mem_append_right prefP hf⟩
          · rcases hbufOrHit with h0 | ⟨hb, hf⟩
            · rcases hp.2.2.2.2.2.2.1 _ _ _ h0 with h0' | ⟨g', gt', s, a, hg', hgt', hl', hb, hf⟩
              · exact Or.inl h0'
              · exact Or.inr ⟨g', gt', s, a, hg', hgt', hl',
                  by rw [hprefP]; exact List.mem_append_right prefP hb,
                  by rw [hprefP]; exact List.mem_append_right prefP hf⟩
            · exact Or.inr ⟨g, eNew.gTy, sz, al, hglob, hgty, hlay, hb, hf⟩
        · rw [List.mem_append, List.mem_singleton] at he
          rcases he with hprev | rfl
          · rcases hp.2.2.2.2.2.2.2.2 e hprev with
              ⟨g', ifid', ienv', ipf', s', a', cg', hg', hs', ht', hi', hpf', han', hita', hica', hitra', hrp',
                hcc', hgt', hl', hsd', hcg', ⟨ps', hps1', hpsCoh', hefn', hps2'⟩, h0'⟩
            refine ⟨g', ifid', ienv', ipf', s', a', cg', hg', hs', ht', hi', hpf', han', hita', hica', hitra', hrp',
              hcc', hgt', hl', hsidFwd _ hsd', hcg',
              ⟨ps', hps1', hpsCoh', hefn', MonoState.RawSub.trans hps2' hrawE⟩, ?_⟩
            rcases h0' with h0'' | ⟨hb', hf'⟩
            · exact Or.inl h0''
            · exact Or.inr ⟨by rw [hprefP]; exact List.mem_append_right prefP hb',
                by rw [hprefP]; exact List.mem_append_right prefP hf'⟩
          · refine ⟨g, initFid, initEnv, initPf, sz, al, cg, by rw [hgidE]; exact hglob,
              hstat, htl, hinit, hpf, hargsNil, hiTys, hiConsts, hiTrs, hretPoly, hcc, hgty, hlay,
              by rw [hgidE]; exact hsid, hcgAllowed,
              ⟨preSt, MonoState.RawSub.trans hp.1 hpreSub, (fun h0 => hpreCoh (hp.2.2.2.1 h0)), heFnEq, hprePost⟩, ?_⟩
            rcases hbufOrHit with h0 | ⟨hb, hf⟩
            · rcases hp.2.2.2.2.2.2.1 _ _ _ h0 with h0' | ⟨g', gt', s, a, hg', hgt', hl', hb, hf⟩
              · exact Or.inl (by rw [hgidE]; exact h0')
              · rw [hglob] at hg'; cases hg'
                rw [hgty] at hgt'; cases hgt'
                rw [hlay] at hl'; cases hl'
                exact Or.inr ⟨by rw [hprefP]; exact List.mem_append_right prefP hb,
                  by rw [hprefP]; exact List.mem_append_right prefP hf⟩
            · exact Or.inr ⟨hb, hf⟩)
      hfor
  rcases hinv with ⟨hraw, hc, hlock, hcoh, hnd, hfwd, hsid, hdisjInv, hent⟩
  refine ⟨hraw, hc, hlock, hcoh, hmapGids, hfwd, hsid, fun hcoh0 hnd0 hprom0 =>
    ⟨hnd hnd0, fun hd0 => hdisjInv hd0 (Nat.lt_of_le_of_lt hrawEnd.nextProm_le hfit), fun e he => ?_⟩⟩
  rcases hent e he with ⟨g, ifid, ienv, ipf, sz, al, cg, hglob, hstat, htl, hinit, hpf,
    hargsNil, hiTys, hiConsts, hiTrs, hretPoly, hcc, hgty, hlay, hsd, hcgAllowed,
    ⟨ps, hps1, hpsCoh, hefn, hps2⟩, h0⟩
  have htblSid : tbl.staticInitData e.gid = some (e.bufName, e.flagName) :=
    rawSub_staticInitData_sub hrawEnd hemb
      ((list_find?_reverse_map_snd_iff stEnd.staticInitData (hnd hnd0) e.gid (e.bufName, e.flagName)).mpr hsd)
  let ik : MonoKey := ⟨ifid, ienv, true, cg, []⟩
  have htblFn : tbl.fnOfKey ik = some e.initFnName := by
    rw [hefn]
    exact internInst_tbl_fnOfKey ik (hpsCoh hcoh0) (MonoState.RawSub.trans hps2 hrawEnd) hemb
  have hbufFlagMem :
      (e.bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ stEnd.promotedGlobals ∧
      (e.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ stEnd.promotedGlobals := by
    rcases h0 with h0' | ⟨hb, hf⟩
    · rcases hprom0 e.gid e.bufName e.flagName h0' with ⟨hf0, hbf0⟩
      have hb0 := hbf0 g e.gTy sz al hglob hgty hlay
      rcases hraw.promoted_ext with ⟨pref, hpref⟩
      exact ⟨by rw [hpref]; exact List.mem_append_right pref hb0,
        by rw [hpref]; exact List.mem_append_right pref hf0⟩
    · exact ⟨hb, hf⟩
  exact ⟨⟨g, ifid, ienv, ipf, sz, al, cg, hglob, hstat, htl, hinit, hpf,
    hargsNil, hiTys, hiConsts, hiTrs, hretPoly, hcc, hgty, hlay, htblSid, hsd, hcgAllowed,
    ⟨htblFn, ps, hps1, hefn, hps2⟩, hbufFlagMem.1, hbufFlagMem.2,
    hembEnd.promoted_sub e.bufName _ hbufFlagMem.1,
    hembEnd.promoted_sub e.flagName _ hbufFlagMem.2⟩⟩

private theorem internInst_rawSub_and_constAndProm (st : MonoState) (k : MonoKey) :
    MonoState.RawSub st (internInst st k).2 ∧
    ((internInst st k).2.constInitCaches = st.constInitCaches ∧
     (internInst st k).2.staticInitLockGlobal? = st.staticInitLockGlobal? ∧
     (internInst st k).2.staticInitData = st.staticInitData ∧
     (internInst st k).2.promotedGlobals = st.promotedGlobals) :=
  ⟨internInst_rawSub st k, internInst_preserves_constAndProm st k⟩

private theorem nodup_length_le_of_mem {α : Type}
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hxNot, hrestNd⟩
    obtain ⟨l1, l2, hys⟩ := List.append_of_mem (hsub x (List.mem_cons_self ..))
    have hsubRest : ∀ y ∈ rest, y ∈ l1 ++ l2 := by
      intro y hy
      have hyYs := hsub y (List.mem_cons_of_mem _ hy)
      rw [hys, List.mem_append, List.mem_cons] at hyYs
      rcases hyYs with hl1 | rfl | hl2
      · exact List.mem_append_left _ hl1
      · exact absurd hy hxNot
      · exact List.mem_append_right _ hl2
    have hle := ih (l1 ++ l2) hrestNd hsubRest
    have hlenYs : ys.length = (l1 ++ l2).length + 1 := by
      rw [hys, List.length_append, List.length_cons, List.length_append]; omega
    simp only [List.length_cons, hlenYs]
    omega

private theorem cachePromGapInv_subs_disj {lo hi0 : Nat} {st : MonoState}
    {subs : List (Nat × GlobalName × Ty)}
    (hgap : CachePromGapInv lo hi0 st)
    (hfit : st.nextPromotedGlobalId < UInt32.size)
    (hsubs : ∀ gName ∈ subs.map (·.2.1),
      ∃ pid, hi0 ≤ pid ∧ pid < lo ∧ gName = ⟨mkName pid⟩) :
    ∀ gName ∈ subs.map (·.2.1),
      (∀ ln, st.staticInitLockGlobal? = some ln → gName ≠ ln) ∧
      (∀ gid bn fn, (gid, bn, fn) ∈ st.staticInitData → gName ≠ bn ∧ gName ≠ fn) ∧
      (∀ fid env' rbn fn, ((fid, env'), rbn, fn) ∈ st.constInitCaches → gName ≠ rbn ∧ gName ≠ fn) := by
  intro gName hg
  rcases hsubs gName hg with ⟨pid, hpidLo, hpidHi, hpidNm⟩
  have hpidU32 : pid < UInt32.size := Nat.lt_trans (Nat.lt_of_lt_of_le hpidHi hgap.1) hfit
  have hneCache : ∀ g ∈ cacheGlobalNames st, gName ≠ g := by
    intro g hcMem
    rcases hgap.2.2.2 g hcMem with ⟨n, hn, hgnm, hnb⟩
    rw [hpidNm, hgnm]
    exact globalName_mkName_ne hpidU32 (Nat.lt_trans hn hfit) (by omega)
  refine ⟨fun ln hln => hneCache ln ?_, fun gid bn fn hsid => ⟨hneCache bn ?_, hneCache fn ?_⟩,
    fun fid env' rbn fn hcic => ⟨hneCache rbn ?_, hneCache fn ?_⟩⟩
  · simp [cacheGlobalNames, hln]
  · simp [cacheGlobalNames]; exact Or.inr (Or.inl ⟨gid, bn, fn, hsid, Or.inl rfl⟩)
  · simp [cacheGlobalNames]; exact Or.inr (Or.inl ⟨gid, bn, fn, hsid, Or.inr rfl⟩)
  · simp [cacheGlobalNames]; exact Or.inr (Or.inr ⟨fid, env', rbn, fn, hcic, Or.inl rfl⟩)
  · simp [cacheGlobalNames]; exact Or.inr (Or.inr ⟨fid, env', rbn, fn, hcic, Or.inr rfl⟩)

private theorem list_foldl_ins_pairwise (ins : Nat → List Nat → List Nat)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ins x (y :: ys) =
      if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins x ys)
    (xs init : List Nat) (hinit : init.Pairwise (· < ·)) :
    (xs.foldl (fun acc x => ins x acc) init).Pairwise (· < ·) := by
  have hins : ∀ x acc, acc.Pairwise (· < ·) → (ins x acc).Pairwise (· < ·) := by
    intro x acc hacc
    induction acc with
    | nil => rw [hnil]; exact List.pairwise_singleton _ _
    | cons y ys ih =>
      rw [hcons]
      rcases List.pairwise_cons.mp hacc with ⟨hy, hys⟩
      split
      · rename_i hxy
        exact List.pairwise_cons.mpr
          ⟨fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hxy
            · exact Nat.lt_trans hxy (hy z hz'),
           List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      · split
        · exact List.pairwise_cons.mpr ⟨hy, hys⟩
        · rename_i hlt hne
          have hyx : y < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun heq => hne (beq_iff_eq.mpr heq.symm))
          exact List.pairwise_cons.mpr ⟨fun z hz => by
            rcases ins_mem_or ins hnil hcons x ys z hz with rfl | hz'
            · exact hyx
            · exact hy z hz', ih hys⟩
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (hins x init hinit)

private theorem list_foldl_ins_nodup (ins : Nat → List Nat → List Nat)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ins x (y :: ys) =
      if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins x ys)
    (xs : List Nat) :
    (xs.foldl (fun acc x => ins x acc) []).Nodup :=
  (list_foldl_ins_pairwise ins hnil hcons xs [] List.Pairwise.nil).imp (fun hlt => Nat.ne_of_lt hlt)

private theorem foldl_mem_choice {α : Type} (f : α → α → α)
    (hf : ∀ b x, f b x = x ∨ f b x = b) (xs : List α) (a : α) :
    xs.foldl f a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons x rest ih =>
    dsimp only [List.foldl_cons]
    rcases hf a x with heq | heq
    · rw [heq]; exact List.mem_cons_of_mem _ (ih x)
    · rw [heq]
      rcases List.mem_cons.mp (ih a) with hmEq | hm
      · rw [hmEq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

private theorem instantiatePolyFunction?_constOuter_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    (hsop : pf.specialOp? = none)
    (hfind : findFun? bundle pf.id = .ok pf)
    (hEnv : EnvNoCycleStubs env)
    (hDyn : EnvDynKeysNorm env)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hbnd : PromGlobalsBounded (bundleBasePromId bundle) st0)
    (hfit : st1.nextPromotedGlobalId < UInt32.size)
    (hConst : (pf.constInitKind == .ConstOrPromoted && !inStaticInit) = true)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  unfold instantiatePolyFunction? at h
  extract_lets jp1 at h
  simp only [bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  conv at h => lhs; whnf
  rw [hsop] at h
  conv at h => lhs; whnf
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  simp +zetaDelta only [bind, Except.bind, pure, Except.pure] at hforLocals
  have hLocAll : PromPolyLocalsWf T bundle env pf resLocals.1 ∧
      PromPolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
      SameNonWarn st0 resLocals.2.2 := by
    solve_prom_locals hforLocals
  have hlocRaw : MonoState.RawSub st0 resLocals.2.2 := hLocAll.2.2.to_rawSub
  rcases hLocAll.2.2 with ⟨wLoc, hLocStateEq⟩
  have hLocC : resLocals.2.2.constInitCaches = st0.constInitCaches := by rw [hLocStateEq]
  have hLocLock : resLocals.2.2.staticInitLockGlobal? = st0.staticInitLockGlobal? := by rw [hLocStateEq]
  have hLocSid : resLocals.2.2.staticInitData = st0.staticInitData := by rw [hLocStateEq]
  have hLocProm : resLocals.2.2.promotedGlobals = st0.promotedGlobals := by rw [hLocStateEq]
  have hLocNextProm : resLocals.2.2.nextPromotedGlobalId = st0.nextPromotedGlobalId := by rw [hLocStateEq]
  have hLocPromCoh : PromCacheKeysCoh resLocals.2.2 := by
    rw [hLocStateEq]
    exact { PromCacheKeysCoh.of_cachesCoherent hc with }
  have hLocCoh : AssignedCoh resLocals.2.2 := hLocPromCoh.toAssignedCoh
  have hkind : pf.constInitKind = .ConstOrPromoted := by
    cases hk : pf.constInitKind with
    | ConstOrPromoted => rfl
    | None => simp [hk] at hConst; exact absurd hConst.1 (by decide)
    | StaticInit => simp [hk] at hConst; exact absurd hConst.1 (by decide)
  rw [hsop] at h
  conv at h => lhs; whnf
  rw [hConst] at h
  conv at h => lhs; whnf
  have ⟨retTy, hretTy⟩ : ∃ retTy, resLocals.1.get ⟨mkName pf.ret⟩ = some retTy := by
    cases hrt : resLocals.1.get ⟨mkName pf.ret⟩ with
    | none => rw [hrt] at h; (conv at h => lhs; whnf); cases h
    | some rt => exact ⟨rt, rfl⟩
  rw [hretTy] at h
  conv at h => lhs; whnf
  obtain ⟨rc1, hrc1, h⟩ := except_bind_ok h
  obtain ⟨graph, _, h⟩ := except_bind_ok h
  obtain ⟨orderedAll, htopo, h⟩ := except_bind_ok h
  dsimp only [bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  obtain ⟨resPre, hforPre, h⟩ := except_bind_ok h
  obtain ⟨resPost, hforPost, h⟩ := except_bind_ok h
  dsimp +zetaDelta only at h
  cases h
  rcases ensureConstInitCache?_spec pf { funId := pf.id, env, inStaticInit } retTy resLocals.2.2 rc1.2.2.2
      rc1.1 rc1.2.1 rc1.2.2.1 hrc1 with
    ⟨hargsNil, hcMem, hpair1, hlockEq, hlockOrProm, _, hrc1Raw, hrc1Sid, hrc1Ass, hrc1ByFun, sz, al, hlay, hpromOrHit⟩
  have hrc1Coh : AssignedCoh rc1.2.2.2 := by
    rcases hLocCoh with ⟨hs, hco, hpw⟩
    refine ⟨fun fid p hp => ?_, fun p hp => ?_, ?_⟩
    · rw [hrc1ByFun] at hp; rw [hrc1Ass]; exact hs fid p hp
    · rw [hrc1Ass] at hp; rw [hrc1ByFun]; exact hco p hp
    · rw [hrc1Ass]; exact hpw
  generalize hPostGidsEq : (orderedAll.filter _) = postGids at hforPost hforPre
  generalize hPreGidsEq : (orderedAll.filter _) = preGids at hforPre
  obtain ⟨hinstRaw, hinstEq⟩ := internInst_rawSub_and_constAndProm resPost.1 _
  have hPostWf := by
    have htmp := staticInitEntries_loop_wf (T := T) (bundle := bundle)
      (allowedCyclicGids := preGids ++ postGids) hinstRaw hfit hemb hforPost
    exact htmp (by solve_staticInit_step T, bundle)
  have hPreWf := by
    have htmp := staticInitEntries_loop_wf (T := T) (bundle := bundle)
      (allowedCyclicGids := preGids ++ postGids)
      (MonoState.RawSub.trans hPostWf.1 hinstRaw) hfit hemb hforPre
    exact htmp (by solve_staticInit_step T, bundle)
  have hPreCoh : AssignedCoh resPre.1 := hPreWf.2.2.2.1 hrc1Coh
  have hPostCoh : AssignedCoh resPost.1 := hPostWf.2.2.2.1 hPreCoh
  have hndRc1 : (rc1.2.2.2.staticInitData.map Prod.fst).Nodup := by
    rw [hrc1Sid, hLocSid]; exact hc.staticInitData_nodup
  have hsidPromRc1 : ∀ gid bn fn, (gid, bn, fn) ∈ rc1.2.2.2.staticInitData →
      (fn, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ rc1.2.2.2.promotedGlobals ∧
      ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
        gTy.layout? T = some (.Sized sz al) →
        (bn, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ rc1.2.2.2.promotedGlobals := by
    intro gid bn fn hm
    rw [hrc1Sid, hLocSid] at hm
    rcases hc.staticInitData_prom gid bn fn hm with ⟨_, hf0, hbFn⟩
    have hfull0 := MonoState.RawSub.trans hlocRaw hrc1Raw
    rcases hfull0.promoted_ext with ⟨pref0, hpref0⟩
    refine ⟨by rw [hpref0]; exact List.mem_append_right pref0 hf0, fun g gTy sz' al' hg hgty hl => ?_⟩
    exact by rw [hpref0]; exact List.mem_append_right pref0 (hbFn g gTy sz' al' hg hgty hl)
  obtain ⟨hndPre, hdisjPreFn, hPreEntries⟩ := hPreWf.2.2.2.2.2.2.2 hrc1Coh hndRc1 hsidPromRc1
  have hsidPromPre : ∀ gid bn fn, (gid, bn, fn) ∈ resPre.1.staticInitData →
      (fn, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ resPre.1.promotedGlobals ∧
      ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
        gTy.layout? T = some (.Sized sz al) →
        (bn, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ resPre.1.promotedGlobals := by
    intro gid bn fn hm
    rcases hPreWf.2.2.2.2.2.2.1 gid bn fn hm with h0 | ⟨g', gt', s', a', hg', hgt', hl', hb', hf'⟩
    · rcases hsidPromRc1 gid bn fn h0 with ⟨hf0, hbFn⟩
      rcases hPreWf.1.promoted_ext with ⟨pref, hpref⟩
      exact ⟨by rw [hpref]; exact List.mem_append_right pref hf0,
        fun g gTy sz' al' hg hgty hl => by
          rw [hpref]; exact List.mem_append_right pref (hbFn g gTy sz' al' hg hgty hl)⟩
    · refine ⟨hf', fun g gTy sz'' al'' hg hgty hl => ?_⟩
      rw [hg'] at hg; cases hg
      rw [hgt'] at hgty; cases hgty
      rw [hl'] at hl; cases hl
      exact hb'
  obtain ⟨_, hdisjPostFn, hPostEntries⟩ := hPostWf.2.2.2.2.2.2.2 hPreCoh hndPre hsidPromPre
  have hpostRaw : MonoState.RawSub rc1.2.2.2 resPost.1 := MonoState.RawSub.trans hPreWf.1 hPostWf.1
  have hpreRaw : MonoState.RawSub st0 resPost.1 :=
    MonoState.RawSub.trans hlocRaw (MonoState.RawSub.trans hrc1Raw hpostRaw)
  have hlockMemPost : (rc1.2.2.1, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈
      resPost.1.promotedGlobals := by
    rcases hlockOrProm with hlo | hlp
    · rw [hLocLock] at hlo
      have hmem := hc.staticInitLock_prom rc1.2.2.1 hlo
      rcases hpreRaw.promoted_ext with ⟨pref, hpref⟩
      rw [hpref]; exact List.mem_append_right pref hmem
    · rcases hpostRaw.promoted_ext with ⟨pref, hpref⟩
      rw [hpref]; exact List.mem_append_right pref hlp
  have hlockProg : prog.globals.get rc1.2.2.1 =
      some { bytes := [some 0], relocations := [], align := Align.ONE } :=
    hemb.promoted_sub _ _ (by rw [hinstEq.2.2.2]; exact hlockMemPost)
  have horderedNodup : orderedAll.Nodup := by
    conv at htopo => lhs; whnf
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at htopo
    split at htopo <;> try (cases htopo; done)
    split at htopo <;> try (cases htopo; done)
    rename_i resOrd hforOrd
    split at htopo <;> try (cases htopo; done)
    have hordEq := except_pure_ok_eq htopo
    subst hordEq
    have hInvOrd := range_forIn_except_inv _ _ resOrd _
      (fun p => p.2.Nodup ∧ p.1.Nodup ∧ ∀ x ∈ p.2, x ∉ p.1)
      ⟨List.nodup_nil, by
        dsimp only
        conv => arg 1; whnf
        apply list_foldl_ins_nodup
        · intro x; rfl
        · intro x y ys; rfl,
        fun _ hm => by cases hm⟩
      (fun _ _ b hb step hstep => by
        split at hstep
        · cases hstep; exact hb
        · split at hstep <;> try (cases hstep; done)
          cases hstep
          refine ⟨List.nodup_append.mpr ⟨hb.1, ?_, fun x hx1 y hy hEq => ?_⟩,
            hb.2.1.filter _, fun x hx => ?_⟩
          · split
            · exact (hb.2.1.filter _).filter _
            · split
              · exact List.nodup_nil
              · exact List.pairwise_singleton _ _
          · rw [hEq] at hx1
            refine hb.2.2 y hx1 ?_
            split at hy
            · exact (List.mem_filter.mp (List.mem_filter.mp hy).1).1
            · split at hy
              · cases hy
              · rename_i first rest hready
                simp only [List.mem_singleton] at hy
                have hmemR : y ∈ first :: rest := by
                  rw [hy]
                  exact foldl_mem_choice _ (fun _ _ => by split <;> first | exact Or.inl rfl | exact Or.inr rfl) rest first
                rw [← hready, List.mem_filter] at hmemR
                exact hmemR.1
          · rw [List.mem_filter]
            intro hmem
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact hb.2.2 x hx1 hmem.1
            · have hnf := hmem.2
              rw [List.contains_iff_mem.mpr hx2] at hnf
              exact absurd hnf (by decide))
      hforOrd
    exact hInvOrd.1
  have hEntriesNodup : (resPre.2.map (·.gid) ++ resPost.2.map (·.gid)).Nodup := by
    rw [hPreWf.2.2.2.2.1, hPostWf.2.2.2.2.1, ← hPreGidsEq, ← hPostGidsEq]
    refine List.nodup_append.mpr ⟨horderedNodup.filter _, horderedNodup.filter _, fun g1 hg1 g2 hg2 hEq => ?_⟩
    subst hEq
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hg1 hg2
    exact absurd hg2.2 (by rw [hg1.2]; decide)
  have hpub := appendPublishAndUnlock_spec ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
    rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩
  have hpostChain := appendStaticInitChain_spec resPost.2 ⟨mkName (pf.ret + 1)⟩
    (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
      rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.2
    (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
      rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).1
  have hpreChain := appendStaticInitChain_spec resPre.2 ⟨mkName (pf.ret + 1)⟩
    (appendStaticInitChain resPost.2 ⟨mkName (pf.ret + 1)⟩
      (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
        rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.2
      (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
        rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).1).2.2
    ⟨mkName 6⟩
  have hnextId3Eq :
      (appendStaticInitChain resPre.2 ⟨mkName (pf.ret + 1)⟩
        (appendStaticInitChain resPost.2 ⟨mkName (pf.ret + 1)⟩
          (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
            rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.2
          (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
            rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).1).2.2
        ⟨mkName 6⟩).2.2 =
      9 + 4 * (resPre.2.length + resPost.2.length) + 2 := by
    have hpubLen : ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1]).length =
        resPre.2.length + resPost.2.length + 1 := by
      simp only [List.length_append, List.length_map, List.length_singleton]
    dsimp only at hpub hpostChain hpreChain
    rw [hpreChain.1, hpostChain.1, hpub.2.1, hpubLen]
    omega
  have hExtraIds : ∀ p ∈
      (appendStaticInitChain resPre.2 ⟨mkName (pf.ret + 1)⟩
        (appendStaticInitChain resPost.2 ⟨mkName (pf.ret + 1)⟩
          (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
            rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.2
          (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
            rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).1).2.2
        ⟨mkName 6⟩).2.1 ++
      (appendStaticInitChain resPost.2 ⟨mkName (pf.ret + 1)⟩
        (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
          rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.2
        (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
          rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).1).2.1 ++
      (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
        rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.1,
      ∃ id, 9 ≤ id ∧
        id < (appendStaticInitChain resPre.2 ⟨mkName (pf.ret + 1)⟩
          (appendStaticInitChain resPost.2 ⟨mkName (pf.ret + 1)⟩
            (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
              rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).2.2
            (appendPublishAndUnlock ((resPre.2 ++ resPost.2).map (·.flagName) ++ [rc1.2.1])
              rc1.2.2.1 ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩).1).2.2
          ⟨mkName 6⟩).2.2 ∧
        p.1 = ⟨mkName id⟩ := by
    intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (hpre | hpost) | hpubp
    · rcases hpreChain.2 p hpre with ⟨id, hlo, hhi, hnm⟩
      exact ⟨id, by dsimp only at hpub hpostChain hlo; omega, hhi, hnm⟩
    · rcases hpostChain.2 p hpost with ⟨id, hlo, hhi, hnm⟩
      exact ⟨id, by dsimp only at hpub hlo; omega, by dsimp only at hpreChain hhi; omega, hnm⟩
    · rcases hpub.2.2 p hpubp with ⟨id, hlo, hhi, hnm⟩
      exact ⟨id, hlo, by dsimp only at hpostChain hpreChain hhi; omega, hnm⟩
  have hretFind : ∃ id' retPoly,
      pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) ∧
      resolvePolyTy? T bundle env retPoly = .ok retTy := by
    solve_prom_locals_find hforLocals, hretTy
  have hdisjRc1 : CacheIdsDisj rc1.2.2.2 := by
    have hdisjLoc : CacheIdsDisj resLocals.2.2 :=
      (CacheIdsDisj.of_cachesCoherent hc).of_eq (Nat.le_of_eq hLocNextProm.symm) hLocLock hLocSid hLocC
    have hrc1Fit : rc1.2.2.2.nextPromotedGlobalId < UInt32.size :=
      Nat.lt_of_le_of_lt (Nat.le_trans hpostRaw.nextProm_le hinstRaw.nextProm_le) hfit
    rcases hpromOrHit with ⟨_, _, _, hstEq⟩ | ⟨_, hrbNm, hflNm, _, hlockSL, hcicSL, _, _, hnextSL⟩
    · rw [hstEq]
      exact hdisjLoc.ensureStaticInitLock (by rw [← hstEq]; exact hrc1Fit)
    · have hsLFit : (ensureStaticInitLock resLocals.2.2).2.nextPromotedGlobalId < UInt32.size := by omega
      have hsLSid : (ensureStaticInitLock resLocals.2.2).2.staticInitData = resLocals.2.2.staticInitData := by
        unfold MiniRust.Poly.ensureStaticInitLock; dsimp only; split <;> rfl
      exact (hdisjLoc.ensureStaticInitLock hsLFit).cons_constInitCaches
        (by omega) hrc1Fit hlockSL (hrc1Sid.trans hsLSid.symm) (by rw [hcicSL, hrbNm, hflNm])
  have hdisjSt1 := (hdisjPostFn (hdisjPreFn hdisjRc1)).of_eq
    hinstRaw.nextProm_le hinstEq.2.1 hinstEq.2.2.1 hinstEq.1
  have hlockSt1 := (hinstEq.2.1.trans (hPostWf.2.2.1.trans hPreWf.2.2.1)).trans hlockEq
  have hflagRetMemPost :
      (rc1.2.1, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈
        resPost.1.promotedGlobals ∧
      (rc1.1, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈
        resPost.1.promotedGlobals := by
    rcases hpromOrHit with ⟨env', henv', hhit, _⟩ | ⟨_, _, _, _, _, _, hb1, hb2, _⟩
    · rw [hLocC] at hhit
      have hmem0 := List.mem_of_find?_eq_some hhit
      rcases hc.constInitCaches_prom pf.id env' rc1.1 rc1.2.1 hmem0 with ⟨_, _, _, hflag0, hret0⟩
      rcases hretFind with ⟨id', retPoly, hlocFind, hresRet⟩
      have hbuf0 := hret0 env henv' hEnv hDyn pf id' retPoly retTy sz al hfind hlocFind hresRet hlay
      rcases hpreRaw.promoted_ext with ⟨pref, hpref⟩
      exact ⟨by rw [hpref]; exact List.mem_append_right pref hflag0,
        by rw [hpref]; exact List.mem_append_right pref hbuf0⟩
    · rcases hpostRaw.promoted_ext with ⟨pref, hpref⟩
      exact ⟨by rw [hpref]; exact List.mem_append_right pref hb2,
        by rw [hpref]; exact List.mem_append_right pref hb1⟩
  have hLenLe : resPre.2.length + resPost.2.length ≤ bundle.globals.size := by
    have hsubGlob : ∀ gid ∈ resPre.2.map (·.gid) ++ resPost.2.map (·.gid),
        gid ∈ bundle.globals.toList.map (·.id) := by
      intro gid hgid
      have hgid' : gid ∈ (resPre.2 ++ resPost.2).map (·.gid) := by
        simpa [List.map_append] using hgid
      rcases List.mem_map.mp hgid' with ⟨e, he, rfl⟩
      rcases List.mem_append.mp he with hpre | hpost
      · rcases (hPreEntries e hpre).static_decl with ⟨g, _, _, _, _, _, _, hglob, _⟩
        rw [← Array.find?_toList] at hglob
        have hps := List.find?_some hglob
        have hidEq : g.id = e.gid := beq_iff_eq.mp hps
        exact hidEq ▸ List.mem_map_of_mem (f := PolyGlobalDecl.id) (List.mem_of_find?_eq_some hglob)
      · rcases (hPostEntries e hpost).static_decl with ⟨g, _, _, _, _, _, _, hglob, _⟩
        rw [← Array.find?_toList] at hglob
        have hps := List.find?_some hglob
        have hidEq : g.id = e.gid := beq_iff_eq.mp hps
        exact hidEq ▸ List.mem_map_of_mem (f := PolyGlobalDecl.id) (List.mem_of_find?_eq_some hglob)
    have hle := nodup_length_le_of_mem _ _ hEntriesNodup hsubGlob
    simpa [List.length_append, List.length_map, Array.length_toList] using hle
  refine PromotedFunInst.constOrPromotedOuter st0 _ resLocals.1 retTy rc1.1 rc1.2.1 rc1.2.2.1
    _ _ resPre.2 resPost.2 _ _ _ _ _ _ _ _ _ _ hkind hemb
    (promGlobalsBounded_mono hbnd (MonoState.RawSub.trans hpreRaw hinstRaw))
    hfit hargsNil rfl rfl rfl rfl rfl
    hLocAll.1 hretTy ?_ ?_ hlockSt1 (hemb.staticInitLock_sub rc1.2.2.1 hlockSt1)
    (by rw [hinstEq.2.2.2]; exact hlockMemPost) hlockProg
    ⟨sz, al, hlay, by rw [hinstEq.2.2.2]; exact hflagRetMemPost.1,
      by rw [hinstEq.2.2.2]; exact hflagRetMemPost.2,
      hemb.promoted_sub _ _ (by rw [hinstEq.2.2.2]; exact hflagRetMemPost.1),
      hemb.promoted_sub _ _ (by rw [hinstEq.2.2.2]; exact hflagRetMemPost.2)⟩
    hEntriesNodup ?_ ?_ ?_ hLenLe ?_
    rfl rfl rfl hnextId3Eq rfl hExtraIds
    ⟨internInst_tbl_fnOfKey _ hPostCoh (MonoState.RawSub.refl _) hemb, resPost.1, hpreRaw, rfl, rfl⟩ rfl ?_
  · rcases hcMem with ⟨env', henv', hmem'⟩
    exact ⟨env', henv', by rw [hinstEq.1, hPostWf.2.1, hPreWf.2.1]; exact hmem'⟩
  · rcases hcMem with ⟨env', henv', hmem'⟩
    letI := equivBEq_nat_monoEnv
    exact hemb.constInitCaches_sub pf.id env (rc1.1, rc1.2.1)
      (list_find?_reverse_map_snd_of_beq_mem_eqv _ (pf.id, env) (pf.id, env') (rc1.1, rc1.2.1)
        (by rw [hinstEq.1, hPostWf.2.1, hPreWf.2.1]; exact hpair1 (by rw [hLocC]; exact hc.constInitCaches_beq_pw))
        (by rw [hinstEq.1, hPostWf.2.1, hPreWf.2.1]; exact hmem')
        (Bool.and_eq_true _ _ |>.mpr ⟨beq_self_eq_true pf.id, henv'⟩))
  · rcases hcMem with ⟨env', _, hmem'⟩
    exact outer_cache_globals_nodup hdisjSt1.1 hlockSt1
      (by rw [hinstEq.1, hPostWf.2.1, hPreWf.2.1]; exact hmem')
      (by simpa [List.map_append] using hEntriesNodup)
      (fun e he => by
        rw [List.mem_append] at he
        rcases he with hpre | hpost
        · rcases (hPreEntries e hpre).static_decl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsid, _⟩
          rw [hinstEq.2.2.1]; exact hPostWf.2.2.2.2.2.1 _ hsid
        · rcases (hPostEntries e hpost).static_decl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsid, _⟩
          rw [hinstEq.2.2.1]; exact hsid)
  · have hAllowedEq : preGids ++ postGids = (resPre.2 ++ resPost.2).map (·.gid) := by
      simp [List.map_append, hPreWf.2.2.2.2.1, hPostWf.2.2.2.2.1]
    intro e he
    rw [List.mem_append] at he
    rcases he with hpre | hpost
    · rcases (hPreEntries e hpre).static_decl with
        ⟨g, ifid, ienv, ipf, s, a, cg, hglob, hstat, htl, hinit, hpf,
          han, hita, hica, hitra, hrp, hcc, hgty, hlayE, htblSid, hsid, hcgAllowed,
          ⟨htblFn, ps, hps1, hefn, hps2⟩, hbMem, hfMem, hbProg, hfProg⟩
      have hPostTail := MonoState.RawSub.trans hPostWf.1 hinstRaw
      rcases hPostTail.promoted_ext with ⟨pref, hpref⟩
      exact ⟨⟨g, ifid, ienv, ipf, s, a, cg, hglob, hstat, htl, hinit, hpf,
        han, hita, hica, hitra, hrp, hcc, hgty, hlayE, htblSid,
        by rw [hinstEq.2.2.1]; exact hPostWf.2.2.2.2.2.1 _ hsid,
        fun x hx => hAllowedEq ▸ hcgAllowed x hx,
        ⟨htblFn, ps, MonoState.RawSub.trans (MonoState.RawSub.trans hlocRaw hrc1Raw) hps1, hefn,
          MonoState.RawSub.trans hps2 hPostTail⟩,
        by rw [hpref]; exact List.mem_append_right pref hbMem,
        by rw [hpref]; exact List.mem_append_right pref hfMem,
        hbProg, hfProg⟩⟩
    · rcases (hPostEntries e hpost).static_decl with
        ⟨g, ifid, ienv, ipf, s, a, cg, hglob, hstat, htl, hinit, hpf,
          han, hita, hica, hitra, hrp, hcc, hgty, hlayE, htblSid, hsid, hcgAllowed,
          ⟨htblFn, ps, hps1, hefn, hps2⟩, hbMem, hfMem, hbProg, hfProg⟩
      exact ⟨⟨g, ifid, ienv, ipf, s, a, cg, hglob, hstat, htl, hinit, hpf,
        han, hita, hica, hitra, hrp, hcc, hgty, hlayE, htblSid,
        by rw [hinstEq.2.2.1]; exact hsid,
        fun x hx => hAllowedEq ▸ hcgAllowed x hx,
        ⟨htblFn, ps, MonoState.RawSub.trans (MonoState.RawSub.trans hlocRaw (MonoState.RawSub.trans hrc1Raw hPreWf.1)) hps1,
          hefn, MonoState.RawSub.trans hps2 hinstRaw⟩,
        by rw [hinstEq.2.2.2]; exact hbMem,
        by rw [hinstEq.2.2.2]; exact hfMem,
        hbProg, hfProg⟩⟩
  · intro gid hgid
    conv at hgid => arg 1; whnf
    have hm := foldl_ins_mem_nil _ _ gid hgid (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hPostWf.2.2.2.2.1, ← hPostGidsEq]
    exact (List.mem_filter.mp hm).1
  · intro hgb
    exact hnextId3Eq ▸ (by omega : 9 + 4 * (resPre.2.length + resPost.2.length) + 2 < UInt32.size)
  · dsimp only
    refine congrArg (fun (l : List (BbName × BasicBlock)) =>
      List.foldl (fun acc (p : BbName × BasicBlock) => (acc.insert p.1 p.2).2) SpecMap.empty l) ?_
    simp only [constOuterHeaderBlks, List.append_assoc]
    congr 20
    exact hPostGidsEq.symm

private theorem prom_constInner_finish {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    {baseLocals : SpecMap LocalName Ty} {localTrees : List (Nat × PointeeOnlyTree)} {locSt : MonoState}
    {promSt : MonoState} {promotedSubs : List (Nat × GlobalName × Ty)}
    {outerLocals : SpecMap LocalName Ty} {outerSt : MonoState} {outerNl outerNb : Nat}
    {outerBlks : SpecMap BbName BasicBlock} {retTy : Ty} {rc2_1 rc2_2_1 rc2_2_2_1 : GlobalName}
    (hfind : findFun? bundle pf.id = .ok pf)
    (hEnv : EnvNoCycleStubs env)
    (hDyn : EnvDynKeysNorm env)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hbnd : PromGlobalsBounded (bundleBasePromId bundle) st0)
    (hfit : st1.nextPromotedGlobalId < UInt32.size)
    (hkind : pf.constInitKind = .ConstOrPromoted)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hLocWf : PromPolyLocalsWf T bundle env pf baseLocals)
    (hTreesWf : PromPolyLocalTreesWf T bundle env pf localTrees)
    (hlocRaw : MonoState.RawSub st0 locSt)
    (hLocC : locSt.constInitCaches = st0.constInitCaches)
    (hLocLock : locSt.staticInitLockGlobal? = st0.staticInitLockGlobal?)
    (hLocSid : locSt.staticInitData = st0.staticInitData)
    (hLocNextProm : locSt.nextPromotedGlobalId = st0.nextPromotedGlobalId)
    (hretFindFn : ∀ ty, baseLocals.get ⟨mkName pf.ret⟩ = some ty →
      ∃ id' retPoly,
        pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) ∧
        resolvePolyTy? T bundle env retPoly = .ok ty)
    (hPromC : promSt.constInitCaches = locSt.constInitCaches)
    (hPromSid : promSt.staticInitData = locSt.staticInitData)
    (hsubsWf1 : PromotedSubsWf T bundle prog env pf promSt promotedSubs)
    (hsubsRaw : MonoState.RawSub locSt promSt)
    (hsubsLock : promSt.staticInitLockGlobal? = locSt.staticInitLockGlobal?)
    (hsubsIds : ∀ gName ∈ promotedSubs.map (·.2.1),
      ∃ pid, locSt.nextPromotedGlobalId ≤ pid ∧ pid < promSt.nextPromotedGlobalId ∧ gName = ⟨mkName pid⟩)
    (hBlkStep : PromStateStep promSt outerSt)
    (hOuterWfTrue : PromBlocksWf T bundle prog tbl env promotedSubs true localTrees (specUwKindOf pf.blocks) pf.blocks
      baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
      (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
      outerLocals outerNl outerNb outerBlks)
    (hEntNd : (outerBlks.entries.map Prod.fst).Nodup)
    (hretTy : outerLocals.get ⟨mkName pf.ret⟩ = some retTy)
    (hrc2 : ensureConstInitCache? T pf { funId := pf.id, env, inStaticInit } retTy outerSt =
      .ok (rc2_1, rc2_2_1, rc2_2_2_1, st1))
    (hfnArgs : fn.args = pf.args.map (fun l => ⟨mkName l⟩))
    (hfnRet : fn.ret = ⟨mkName pf.ret⟩)
    (hfnStart : fn.start = ⟨mkName outerNb⟩)
    (hfnCC : fn.calling_convention = pf.callingConvention)
    (hfnIW : fn.implicit_writes = pf.implicitWrites)
    (hfnLocals : fn.locals = ((outerLocals.insert ⟨mkName outerNl⟩ (.Int u8IntTy)).2.insert
      ⟨mkName (outerNl + 1)⟩ unitTy).2)
    (hfnBlocks : let storeRetBb : BbName := ⟨mkName (outerNb + 3)⟩
      let blocksRewritten := outerBlks.entries.foldl (fun acc (bn, b) =>
        let b' := match b.terminator with
          | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
          | _ => b
        (acc.insert bn b').2) SpecMap.empty
      fn.blocks = (constInnerExtraBlks pf retTy rc2_1 rc2_2_1 outerNl outerNb).foldl
        (fun acc p => (acc.insert p.1 p.2).2) blocksRewritten) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  rcases ensureConstInitCache?_spec pf { funId := pf.id, env, inStaticInit } retTy outerSt st1
      rc2_1 rc2_2_1 rc2_2_2_1 hrc2 with
    ⟨hargsNil, hcMem, hpair2, hlockEq, _, hlockInvFn, hrc2Raw, _, _, _, sz, al, hlay, hpromOrHit⟩
  have hGapProm : CachePromGapInv promSt.nextPromotedGlobalId st0.nextPromotedGlobalId promSt := by
    have htotProm : MonoState.RawSub st0 promSt := MonoState.RawSub.trans hlocRaw hsubsRaw
    have hdisj0 := CacheIdsDisj.of_cachesCoherent hc
    refine ⟨Nat.le_refl _,
      hdisj0.of_eq htotProm.nextProm_le (hsubsLock.trans hLocLock) (hPromSid.trans hLocSid)
        (hPromC.trans hLocC),
      fun ln hl => ?_, fun g hg => ?_⟩
    · rw [hsubsLock, hLocLock] at hl
      rcases htotProm.promoted_ext with ⟨pref, hpref⟩
      rw [hpref]; exact List.mem_append_right pref (hc.staticInitLock_prom ln hl)
    · have hg0 : g ∈ cacheGlobalNames st0 := by
        simpa [cacheGlobalNames, hsubsLock, hLocLock, hPromSid, hLocSid, hPromC, hLocC] using hg
      rcases hdisj0.2 g hg0 with ⟨n, hn, hgnm⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn htotProm.nextProm_le, hgnm, Or.inl hn⟩
  have hGapOut : CachePromGapInv promSt.nextPromotedGlobalId st0.nextPromotedGlobalId outerSt :=
    hBlkStep.2.2.2 promSt.nextPromotedGlobalId st0.nextPromotedGlobalId hGapProm
      (Nat.lt_of_le_of_lt hrc2Raw.nextProm_le hfit)
  have hGapSt1 : CachePromGapInv promSt.nextPromotedGlobalId st0.nextPromotedGlobalId st1 :=
    hlockInvFn promSt.nextPromotedGlobalId st0.nextPromotedGlobalId hGapOut hfit
  have hlockMemSt1 :
      (rc2_2_2_1, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals :=
    hGapSt1.2.2.1 rc2_2_2_1 hlockEq
  have hlockProg : prog.globals.get rc2_2_2_1 =
      some { bytes := [some 0], relocations := [], align := Align.ONE } :=
    hemb.promoted_sub _ _ hlockMemSt1
  have hOutC := hBlkStep.2.1
  have hPwSt1 : st1.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false) :=
    hpair2 (by rw [hOutC, hPromC, hLocC]; exact hc.constInitCaches_beq_pw)
  have htblLock : tbl.staticInitLock = some rc2_2_2_1 :=
    hemb.staticInitLock_sub rc2_2_2_1 hlockEq
  have htblCache : tbl.constInitCache pf.id env = some (rc2_1, rc2_2_1) := by
    rcases hcMem with ⟨env', henv', hmem'⟩
    letI := equivBEq_nat_monoEnv
    exact hemb.constInitCaches_sub pf.id env (rc2_1, rc2_2_1)
      (list_find?_reverse_map_snd_of_beq_mem_eqv st1.constInitCaches (pf.id, env) (pf.id, env')
        (rc2_1, rc2_2_1) hPwSt1 hmem' (Bool.and_eq_true _ _ |>.mpr ⟨beq_self_eq_true pf.id, henv'⟩))
  have hnlRet := promBlocksWf_nl_nb_ret hOuterWfTrue
  have hretLtInit : pf.ret < 1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) := by
    have h1 := foldl_max_ge pf.args pf.ret
    have h2 := foldl_max_fst_ge pf.locals (pf.args.foldl max pf.ret)
    omega
  have hbaseRet : outerNl < UInt32.size → baseLocals.get ⟨mkName pf.ret⟩ = some retTy := by
    intro hlt
    rw [← hnlRet.2.2 pf.ret hretLtInit hlt]
    exact hretTy
  have htotRaw01 : MonoState.RawSub st0 st1 :=
    MonoState.RawSub.trans hlocRaw (MonoState.RawSub.trans hsubsRaw (MonoState.RawSub.trans hBlkStep.1 hrc2Raw))
  have hdisjCacheSt1 := cachePromGapInv_subs_disj hGapSt1 hfit (fun gName hg => by
    rcases hsubsIds gName hg with ⟨pid, hlo, hhi, hnm⟩
    exact ⟨pid, by rwa [← hLocNextProm], hhi, hnm⟩)
  have hdisjSubs : ∀ gName ∈ promotedSubs.map (·.2.1),
      gName ≠ rc2_1 ∧ gName ≠ rc2_2_1 ∧ gName ≠ rc2_2_2_1 := by
    intro gName hg
    rcases hdisjCacheSt1 gName hg with ⟨hln, _, hcic⟩
    rcases hcMem with ⟨env', _, hmem'⟩
    have hpair := hcic pf.id env' rc2_1 rc2_2_1 hmem'
    exact ⟨hpair.1, hpair.2, hln rc2_2_2_1 hlockEq⟩
  have hdisjTriple : rc2_2_2_1 ≠ rc2_1 ∧ rc2_2_2_1 ≠ rc2_2_1 ∧ rc2_1 ≠ rc2_2_1 := by
    rcases hcMem with ⟨env', _, hmem'⟩
    rcases constInitCache_pair_disj hGapSt1.2.1.1 hmem' with ⟨hrf, hlockC, _⟩
    exact ⟨(hlockC rc2_2_2_1 hlockEq).1, (hlockC rc2_2_2_1 hlockEq).2, hrf⟩
  have hflagMemSt1 :
      (rc2_2_1, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st1.promotedGlobals ∧
      (outerNl < UInt32.size →
        (rc2_1, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st1.promotedGlobals) := by
    rcases hpromOrHit with ⟨env', henv', hcacheFind, _⟩ | ⟨_, _, _, _, _, _, hb1, hb2, _⟩
    · have hfind0 : st0.constInitCaches.find? (fun p => p.1 == (pf.id, env)) = some ((pf.id, env'), rc2_1, rc2_2_1) := by
        rw [← hLocC, ← hPromC, ← hOutC]; exact hcacheFind
      have hmem0 := List.mem_of_find?_eq_some hfind0
      rcases hc.constInitCaches_prom pf.id env' rc2_1 rc2_2_1 hmem0 with ⟨_, _, _, hflag0, hret0⟩
      rcases htotRaw01.promoted_ext with ⟨pref, hpref⟩
      refine ⟨by rw [hpref]; exact List.mem_append_right pref hflag0, fun hlt => ?_⟩
      rcases hretFindFn retTy (hbaseRet hlt) with ⟨id', retPoly, hlocFind, hresRet⟩
      have hbuf0 := hret0 env henv' hEnv hDyn pf id' retPoly retTy sz al hfind hlocFind hresRet hlay
      rw [hpref]; exact List.mem_append_right pref hbuf0
    · exact ⟨hb2, fun _ => hb1⟩
  have hfnArgsNil : fn.args = [] := by rw [hfnArgs, hargsNil]; rfl
  exact PromotedFunInst.constOrPromotedInner st1 promotedSubs localTrees baseLocals outerLocals
    outerBlks retTy rc2_1 rc2_2_1 rc2_2_2_1 outerNl outerNb hkind hemb
    (promGlobalsBounded_mono hbnd htotRaw01) hfit
    hargsNil hfnArgsNil hfnRet hnlRet.1 hnlRet.2.1 hfnStart hfnCC hfnIW
    hLocWf hTreesWf hretTy hbaseRet hfnLocals
    (PromotedSubsWf.of_rawSub (MonoState.RawSub.trans hBlkStep.1 hrc2Raw) hsubsWf1)
    hdisjSubs hdisjCacheSt1 hdisjTriple hEntNd hOuterWfTrue hlockEq htblLock hlockMemSt1 hlockProg
    hcMem htblCache ⟨sz, al, hlay, hflagMemSt1.1, hemb.promoted_sub _ _ hflagMemSt1.1,
      fun hlt => ⟨hflagMemSt1.2 hlt, hemb.promoted_sub _ _ (hflagMemSt1.2 hlt)⟩⟩ hfnBlocks

private theorem instantiatePolyFunction?_constInner_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    (hsop : pf.specialOp? = none)
    (hfind : findFun? bundle pf.id = .ok pf)
    (hEnv : EnvNoCycleStubs env)
    (hDyn : EnvDynKeysNorm env)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hbnd : PromGlobalsBounded (bundleBasePromId bundle) st0)
    (hfit : st1.nextPromotedGlobalId < UInt32.size)
    (hConst : (pf.constInitKind == .ConstOrPromoted && !inStaticInit) ≠ true)
    (hkind : pf.constInitKind = .ConstOrPromoted)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  unfold instantiatePolyFunction? at h
  extract_lets jp1 at h
  simp only [bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  conv at h => lhs; whnf
  rw [hsop] at h
  conv at h => lhs; whnf
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  simp +zetaDelta only [bind, Except.bind, pure, Except.pure] at hforLocals
  have hLocAll : PromPolyLocalsWf T bundle env pf resLocals.1 ∧
      PromPolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
      SameNonWarn st0 resLocals.2.2 := by
    solve_prom_locals hforLocals
  have hretFindFn : ∀ ty, resLocals.1.get ⟨mkName pf.ret⟩ = some ty →
      ∃ id' retPoly,
        pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) ∧
        resolvePolyTy? T bundle env retPoly = .ok ty := by
    intro ty hgetTy
    solve_prom_locals_find hforLocals, hgetTy
  have hlocRaw : MonoState.RawSub st0 resLocals.2.2 := hLocAll.2.2.to_rawSub
  rcases hLocAll.2.2 with ⟨_, hLocStateEq⟩
  have hLocC : resLocals.2.2.constInitCaches = st0.constInitCaches := by rw [hLocStateEq]
  have hLocLock : resLocals.2.2.staticInitLockGlobal? = st0.staticInitLockGlobal? := by rw [hLocStateEq]
  have hLocSid : resLocals.2.2.staticInitData = st0.staticInitData := by rw [hLocStateEq]
  have hLocNextProm : resLocals.2.2.nextPromotedGlobalId = st0.nextPromotedGlobalId := by rw [hLocStateEq]
  have hLocPromCoh : PromCacheKeysCoh resLocals.2.2 := by
    rw [hLocStateEq]
    exact { PromCacheKeysCoh.of_cachesCoherent hc with }
  have hConstBool : (pf.constInitKind == .ConstOrPromoted && !inStaticInit) = false := by
    cases hb : (pf.constInitKind == .ConstOrPromoted && !inStaticInit)
    · rfl
    · exact absurd hb hConst
  rw [hsop] at h
  conv at h => lhs; whnf
  rw [hConstBool] at h
  conv at h => lhs; whnf
  have hProm : (pf.constInitKind != .None) = true := by rw [hkind]; decide
  have hInner : (pf.constInitKind == .ConstOrPromoted) = true := by rw [hkind]; decide
  rw [hProm] at h
  conv at h => lhs; whnf
  split at h <;> try (cases h; done)
  rename_i resProm hforProm
  conv at h => lhs; whnf
  split at h <;> try (cases h; done)
  rename_i resOuter hforOuter
  dsimp +zetaDelta only at hforOuter
  rw [hProm] at hforOuter
  have ⟨hPromStep, hPromSid⟩ := prom_subs_loop_step hforProm
  have hPromCoh : PromCacheKeysCoh resProm.1 := hPromStep.2.2.1 hLocPromCoh
  rw [hInner] at h
  conv at h => lhs; whnf
  have ⟨retTy, hretTy⟩ : ∃ retTy, resOuter.1.get ⟨mkName pf.ret⟩ = some retTy := by
    cases hrt : resOuter.1.get ⟨mkName pf.ret⟩ with
    | none => rw [hrt] at h; (conv at h => lhs; whnf); cases h
    | some rt => exact ⟨rt, rfl⟩
  rw [hretTy] at h
  conv at h => lhs; whnf
  split at h <;> try (cases h; done)
  rename_i rc2 hrc2
  rcases rc2 with ⟨rc2_1, rc2_2_1, rc2_2_2_1, rc2_st⟩
  cases h
  have hrc2Raw := ensureConstInitCache?_rawSub T pf { funId := pf.id, env, inStaticInit } retTy resOuter.2.1 st1 rc2_1 rc2_2_1 rc2_2_2_1 hrc2
  have hBlkAll := prom_blk_body_wf (T := T) (bundle := bundle) (env := env)
    (promotedSubs := resProm.2) (effInStaticInit := (inStaticInit || true))
    (localTrees := resLocals.2.1) (uwKindOf := specUwKindOf pf.blocks) _ hPromCoh List.Pairwise.nil hrc2Raw hemb
    (by solve_prom_blk_step T, bundle, prog, tbl, env, resProm.2, resLocals.2.1, (specUwKindOf pf.blocks), st1, hemb)
    hforOuter
  have hsubsWf := prom_subs_loop_wf (MonoState.RawSub.trans hBlkAll.1.1 hrc2Raw) hfit hemb hforProm
  have hOuterWfTrue : PromBlocksWf T bundle prog tbl env resProm.2 true resLocals.2.1 (specUwKindOf pf.blocks) pf.blocks
      resLocals.1 (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
      (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
      resOuter.1 resOuter.2.2.1 resOuter.2.2.2.1 resOuter.2.2.2.2 := by
    simpa [hProm] using hBlkAll.2.1
  exact prom_constInner_finish hfind hEnv hDyn hc hbnd hfit hkind hemb
    hLocAll.1 hLocAll.2.1 hlocRaw hLocC hLocLock hLocSid hLocNextProm hretFindFn
    hPromStep.2.1 hPromSid hsubsWf.1 hsubsWf.2.1 hsubsWf.2.2.1 hsubsWf.2.2.2
    hBlkAll.1 hOuterWfTrue hBlkAll.2.2 hretTy hrc2 rfl rfl rfl rfl rfl rfl rfl

private theorem instantiatePolyFunction?_staticInit_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    (hsop : pf.specialOp? = none)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hbnd : PromGlobalsBounded (bundleBasePromId bundle) st0)
    (hfit : st1.nextPromotedGlobalId < UInt32.size)
    (hkindStatic : pf.constInitKind = .StaticInit)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  unfold instantiatePolyFunction? at h
  extract_lets jp1 at h
  simp only [bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  conv at h => lhs; whnf
  rw [hsop] at h
  conv at h => lhs; whnf
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  simp +zetaDelta only [bind, Except.bind, pure, Except.pure] at hforLocals
  have hLocAll : PromPolyLocalsWf T bundle env pf resLocals.1 ∧
      PromPolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
      SameNonWarn st0 resLocals.2.2 := by
    solve_prom_locals hforLocals
  have hlocRaw : MonoState.RawSub st0 resLocals.2.2 := hLocAll.2.2.to_rawSub
  rcases hLocAll.2.2 with ⟨_, hLocStateEq⟩
  have hLocC : resLocals.2.2.constInitCaches = st0.constInitCaches := by rw [hLocStateEq]
  have hLocLock : resLocals.2.2.staticInitLockGlobal? = st0.staticInitLockGlobal? := by rw [hLocStateEq]
  have hLocSid : resLocals.2.2.staticInitData = st0.staticInitData := by rw [hLocStateEq]
  have hLocNextProm : resLocals.2.2.nextPromotedGlobalId = st0.nextPromotedGlobalId := by rw [hLocStateEq]
  have hLocPromCoh : PromCacheKeysCoh resLocals.2.2 := by
    rw [hLocStateEq]
    exact { PromCacheKeysCoh.of_cachesCoherent hc with }
  have hConstBool : (pf.constInitKind == .ConstOrPromoted && !inStaticInit) = false := by
    have hbeq : (ConstInitKind.StaticInit == ConstInitKind.ConstOrPromoted) = false := rfl
    rw [hkindStatic, hbeq, Bool.false_and]
  have hProm : (pf.constInitKind != .None) = true := by rw [hkindStatic]; decide
  have hInnerBool : (pf.constInitKind == .ConstOrPromoted) = false := by
    rw [hkindStatic]; decide
  rw [hsop] at h
  conv at h => lhs; whnf
  rw [hConstBool] at h
  conv at h => lhs; whnf
  rw [hProm] at h
  conv at h => lhs; whnf
  split at h <;> try (cases h; done)
  rename_i resProm hforProm
  conv at h => lhs; whnf
  split at h <;> try (cases h; done)
  rename_i resOuter hforOuter
  dsimp +zetaDelta only at hforOuter
  rw [hProm] at hforOuter
  have ⟨hPromStep, hPromSid⟩ := prom_subs_loop_step hforProm
  have hPromCoh : PromCacheKeysCoh resProm.1 := hPromStep.2.2.1 hLocPromCoh
  rw [hInnerBool] at h
  conv at h => lhs; whnf
  cases h
  have hBlkAll := prom_blk_body_wf (T := T) (bundle := bundle) (env := env)
    (promotedSubs := resProm.2) (effInStaticInit := (inStaticInit || true))
    (localTrees := resLocals.2.1) (uwKindOf := specUwKindOf pf.blocks) _ hPromCoh List.Pairwise.nil (MonoState.RawSub.refl _) hemb
    (by solve_prom_blk_step T, bundle, prog, tbl, env, resProm.2, resLocals.2.1, (specUwKindOf pf.blocks), resOuter.2.1, hemb)
    hforOuter
  have hsubsWf := prom_subs_loop_wf hBlkAll.1.1 hfit hemb hforProm
  have hGapProm : CachePromGapInv resProm.1.nextPromotedGlobalId st0.nextPromotedGlobalId resProm.1 := by
    have htotProm : MonoState.RawSub st0 resProm.1 := MonoState.RawSub.trans hlocRaw hsubsWf.2.1
    have hdisj0 := CacheIdsDisj.of_cachesCoherent hc
    refine ⟨Nat.le_refl _,
      hdisj0.of_eq htotProm.nextProm_le (hsubsWf.2.2.1.trans hLocLock) (hPromSid.trans hLocSid)
        (hPromStep.2.1.trans hLocC),
      fun ln hl => ?_, fun g hg => ?_⟩
    · rw [hsubsWf.2.2.1, hLocLock] at hl
      rcases htotProm.promoted_ext with ⟨pref, hpref⟩
      rw [hpref]; exact List.mem_append_right pref (hc.staticInitLock_prom ln hl)
    · have hg0 : g ∈ cacheGlobalNames st0 := by
        simpa [cacheGlobalNames, hsubsWf.2.2.1, hLocLock, hPromSid, hLocSid, hPromStep.2.1, hLocC] using hg
      rcases hdisj0.2 g hg0 with ⟨n, hn, hgnm⟩
      exact ⟨n, Nat.lt_of_lt_of_le hn htotProm.nextProm_le, hgnm, Or.inl hn⟩
  have hGapOut := hBlkAll.1.2.2.2 resProm.1.nextPromotedGlobalId st0.nextPromotedGlobalId hGapProm hfit
  have hdisjCacheOut := cachePromGapInv_subs_disj hGapOut hfit (fun gName hg => by
    rcases hsubsWf.2.2.2 gName hg with ⟨pid, hlo, hhi, hnm⟩
    exact ⟨pid, by rwa [← hLocNextProm], hhi, hnm⟩)
  have hOuterWfTrue : PromBlocksWf T bundle prog tbl env resProm.2 true resLocals.2.1 (specUwKindOf pf.blocks) pf.blocks
      resLocals.1 (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
      (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
      resOuter.1 resOuter.2.2.1 resOuter.2.2.2.1 resOuter.2.2.2.2 := by
    simpa [hProm] using hBlkAll.2.1
  exact PromotedFunInst.staticInit resOuter.2.1 resProm.2 resLocals.2.1 resLocals.1
    resOuter.2.2.1 resOuter.2.2.2.1 hkindStatic hemb
    (promGlobalsBounded_mono hbnd (MonoState.RawSub.trans hlocRaw (MonoState.RawSub.trans hsubsWf.2.1 hBlkAll.1.1)))
    hfit rfl rfl rfl rfl rfl hLocAll.1 hLocAll.2.1
    (PromotedSubsWf.of_rawSub hBlkAll.1.1 hsubsWf.1) hdisjCacheOut hOuterWfTrue

/-- Soundness extraction for any `pf.specialOp? = none`, `pf.constInitKind = .None` body
    (including `pf.promotedLocals = []` with `.Drop`, non-Enum `GetDiscriminant`, etc.). -/
theorem instantiatePolyFunction?_regularBody_blocksWf {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    (hsop : pf.specialOp? = none)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hkindNone : pf.constInitKind = .None)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    MonoState.RawSub st0 st1 ∧
    ∃ (localTrees : List (Nat × PointeeOnlyTree)) (baseLocals : SpecMap LocalName Ty) (nextLid nextBid : Nat),
      fn.args = pf.args.map (fun id => ⟨mkName id⟩) ∧
      fn.ret = ⟨mkName pf.ret⟩ ∧
      fn.start = ⟨mkName pf.start⟩ ∧
      fn.calling_convention = pf.callingConvention ∧
      fn.implicit_writes = pf.implicitWrites ∧
      PromPolyLocalsWf T bundle env pf baseLocals ∧
      PromPolyLocalTreesWf T bundle env pf localTrees ∧
      PromBlocksWf T bundle prog tbl env [] (inStaticInit || (pf.constInitKind != .None)) localTrees (specUwKindOf pf.blocks) pf.blocks
        baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
        (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
        fn.locals nextLid nextBid fn.blocks := by
  unfold instantiatePolyFunction? at h
  extract_lets jp1 at h
  simp only [bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  conv at h => lhs; whnf
  rw [hsop] at h
  conv at h => lhs; whnf
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  simp +zetaDelta only [bind, Except.bind, pure, Except.pure] at hforLocals
  have hLocAll : PromPolyLocalsWf T bundle env pf resLocals.1 ∧
      PromPolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
      SameNonWarn st0 resLocals.2.2 := by
    solve_prom_locals hforLocals
  have hlocRaw : MonoState.RawSub st0 resLocals.2.2 := hLocAll.2.2.to_rawSub
  rcases hLocAll.2.2 with ⟨_, hLocStateEq⟩
  have hLocPromCoh : PromCacheKeysCoh resLocals.2.2 := by
    rw [hLocStateEq]
    exact { PromCacheKeysCoh.of_cachesCoherent hc with }
  have hConstBool : (pf.constInitKind == .ConstOrPromoted && !inStaticInit) = false := by
    have hbeq : (ConstInitKind.None == ConstInitKind.ConstOrPromoted) = false := rfl
    rw [hkindNone, hbeq, Bool.false_and]
  have hPromBool : (pf.constInitKind != .None) = false := by rw [hkindNone]; decide
  have hInnerBool : (pf.constInitKind == .ConstOrPromoted) = false := by
    rw [hkindNone]; decide
  rw [hsop] at h
  conv at h => lhs; whnf
  rw [hConstBool] at h
  conv at h => lhs; whnf
  rw [hPromBool] at h
  conv at h => lhs; whnf
  split at h <;> try (cases h; done)
  rename_i resOuter hforOuter
  dsimp +zetaDelta only at hforOuter
  rw [hPromBool] at hforOuter
  rw [hInnerBool] at h
  conv at h => lhs; whnf
  cases h
  have hBlkAll := prom_blk_body_wf (T := T) (bundle := bundle) (env := env)
    (promotedSubs := []) (effInStaticInit := (inStaticInit || false))
    (localTrees := resLocals.2.1) (uwKindOf := specUwKindOf pf.blocks) _ hLocPromCoh List.Pairwise.nil (MonoState.RawSub.refl _) hemb
    (by solve_prom_blk_step T, bundle, prog, tbl, env, [], resLocals.2.1, (specUwKindOf pf.blocks), resOuter.2.1, hemb)
    hforOuter
  have hBlocksWf : PromBlocksWf T bundle prog tbl env [] (inStaticInit || (pf.constInitKind != .None))
      resLocals.2.1 (specUwKindOf pf.blocks) pf.blocks resLocals.1
      (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
      (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
      resOuter.1 resOuter.2.2.1 resOuter.2.2.2.1 resOuter.2.2.2.2 := by
    rw [hPromBool]; exact hBlkAll.2.1
  exact ⟨MonoState.RawSub.trans hlocRaw hBlkAll.1.1,
    resLocals.2.1, resLocals.1, resOuter.2.2.1, resOuter.2.2.2.1,
    rfl, rfl, rfl, rfl, rfl, hLocAll.1, hLocAll.2.1, hBlocksWf⟩

private theorem instantiatePolyFunction?_regularPromoted_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    (hsop : pf.specialOp? = none)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hbnd : PromGlobalsBounded (bundleBasePromId bundle) st0)
    (hfit : st1.nextPromotedGlobalId < UInt32.size)
    (hkindNone : pf.constInitKind = .None)
    (hPromNe : pf.promotedLocals ≠ [])
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  obtain ⟨hraw, localTrees, baseLocals, nextLid, nextBid, hargs, hret, hstart, hcc, hiw, hLocWf, hTreesWf, hBlocksWf⟩ :=
    instantiatePolyFunction?_regularBody_blocksWf hsop hc hkindNone h hemb
  exact PromotedFunInst.regularPromoted st1 (inStaticInit || (pf.constInitKind != .None))
    localTrees baseLocals nextLid nextBid hkindNone hPromNe hemb
    (promGlobalsBounded_mono hbnd hraw) hfit hargs hret hstart hcc hiw hLocWf hTreesWf hBlocksWf

/-- Direct soundness extraction for `FunInst.promoted` from `instantiatePolyFunction?`. -/
theorem instantiatePolyFunction?_promoted_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {st0 st1 : MonoState} {inStaticInit : Bool}
    (hsop : pf.specialOp? = none)
    (hcond : pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None)
    (hfind : findFun? bundle pf.id = .ok pf)
    (hEnv : EnvNoCycleStubs env)
    (hDyn : EnvDynKeysNorm env)
    (hc : MonoState.CachesCoherent T bundle st0)
    (hbnd : PromGlobalsBounded (bundleBasePromId bundle) st0)
    (hfit : st1.nextPromotedGlobalId < UInt32.size)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  by_cases hConst : (pf.constInitKind == .ConstOrPromoted && !inStaticInit) = true
  · exact instantiatePolyFunction?_constOuter_sound hsop hfind hEnv hDyn hc hbnd hfit hConst h hemb
  · cases hkind : pf.constInitKind with
    | ConstOrPromoted =>
      exact instantiatePolyFunction?_constInner_sound hsop hfind hEnv hDyn hc hbnd hfit hConst hkind h hemb
    | StaticInit =>
      exact instantiatePolyFunction?_staticInit_sound hsop hc hbnd hfit hkind h hemb
    | None =>
      have hPromNe : pf.promotedLocals ≠ [] := by
        rcases hcond with h1 | h2
        · exact h1
        · exact absurd hkind h2
      exact instantiatePolyFunction?_regularPromoted_sound hsop hc hbnd hfit hkind hPromNe h hemb

/-- Unconditional extraction of `PromotedFunInst` from `FunInst.promoted`. -/
theorem FunInst.asPromoted {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : FunInst T bundle prog tbl pf env fn)
    (hsop : pf.specialOp? = none)
    (hcond : pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None) :
    PromotedFunInst T bundle prog tbl pf env fn := by
  cases h with
  | standard _ hp hc _ =>
    rcases hcond with h1 | h2
    · exact absurd hp h1
    · exact absurd hc h2
  | specialOp _ h1 _ =>
    rw [hsop] at h1
    cases h1
  | promoted hsop' _ hfind _ hEnv hDyn hwit =>
    rcases hwit with ⟨st0, st1, inStaticInit, hc, hbnd, hfit, hint, hemb⟩
    exact instantiatePolyFunction?_promoted_sound hsop' hcond hfind hEnv hDyn hc hbnd hfit hint hemb

end PromotedFunSection

end LLBC.Poly
