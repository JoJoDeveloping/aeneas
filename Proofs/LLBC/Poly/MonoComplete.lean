import Proofs.LLBC.Poly.MonoBundleSound
import Proofs.LLBC.Poly.ReprInversion

/-!
# Complete `monomorphize?` Soundness & Downstream Interface (`LLBC.Poly.MonoComplete`)

Final module of Wave 0B, bridging the relational per-function soundness from
`LLBC.Poly.MonoBundleSound` and trait-map transfer from `LLBC.Poly.ReprInversion`
to full `monomorphize?` / `monomorphizeWithOracle?` bundle soundness:

1. **Section 1: Helpers** (`Except`, `SpecMap`, `Std.HashMap`, `Std.HashSet`, `List`,
   `Range` step bounds, and `PolyBundle` lookup/id helpers).
2. **Section 2: Counter-Coverage (`CoversStep` / `CoversIds`)** deriving
   `MonoIdsFit stFinal` purely from `prog.functions.entries.length < UInt32.size`,
   `prog.vtables.entries.length < UInt32.size`, and the fuel-free output-size bound
   `1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size`.
3. **Section 3: `PolyBundle.IdsWf`, `MonoBundleSoundSpec`, and `MonoBundleSound`**.
4. **Section 4: Worklist-Drain Soundness & Top-Level Theorems**:
   `monomorphize?_traits_eq`, `monomorphize?_sound_full`, `OracleValid.of_monomorphize?`,
   `monomorphizeWithOracle?_sound_full`, `OracleValid.of_monomorphizeWithOracle?`,
   and downstream `MonoBundleSoundSpec` / `MonoBundleSound` corollaries.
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

/-! ## Section 1: Helpers -/

section Helpers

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
      (@ite (Except String α) c2 hd2 (bind (throw msg : Except String Unit) k) (k ()))
      (k ()) = .ok x) :
    k () = .ok x := by
  by_cases h1 : c1
  · rw [ite_eq_left h1] at h
    by_cases h2 : c2
    · rw [ite_eq_left h2] at h
      simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      cases h
    · rw [ite_eq_right h2] at h; exact h
  · rw [ite_eq_right h1] at h; exact h

private theorem ite_except_elim {α : Type} {c : Prop} {hd : Decidable c}
    {t e : Except String α} {x : α}
    (h : @ite (Except String α) c hd t e = .ok x) :
    t = .ok x ∨ e = .ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact Or.inl h
  · rw [ite_eq_right hc] at h; exact Or.inr h

private theorem findFun?_mem {bundle : PolyBundle} {id : Nat} {pf : PolyFunction}
    (h : findFun? bundle id = .ok pf) : pf ∈ bundle.functions.toList ∧ pf.id = id := by
  unfold findFun? at h
  cases hfind : bundle.functions.find? (·.id == id) with
  | none => rw [hfind] at h; cases h
  | some f =>
    rw [hfind] at h
    have heq := except_pure_ok_eq h
    subst heq
    rw [← Array.find?_toList] at hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    exact ⟨hmem, hpred⟩

private theorem specMap_get_insert_isSome_of_isSome {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k k' : K) (v : V) (hs : (m.get k').isSome = true) :
    ((m.insert k v).2.get k').isSome = true := by
  by_cases h : k = k'
  · subst h; rw [specMap_get_insert_self]; rfl
  · rw [specMap_get_insert_ne m h v]; exact hs

private theorem specMap_get_insert_self_isSome {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    ((m.insert k v).2.get k).isSome = true := by
  rw [specMap_get_insert_self]; rfl

private theorem list_nodup_map_inj_on {α β : Type} (f : α → β) {l : List α}
    (hnodup : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons] at hnodup ⊢
    refine ⟨?_, ih hnodup.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) heq
    exact hnodup.1 (hxy ▸ hy)

private theorem list_nodup_subset_length {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnodup : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    have hx : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hlen : (l2.erase x).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < l2.length := List.length_pos_of_mem hx
      omega
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnodup.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hih := ih hnodup.2 hsub'
    simp only [List.length_cons]
    omega

private theorem foldl_max_le {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun m x => max m (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun m x => max m (f x)) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have h1 := ih (max init (f hd))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
    · exact h1.2 x htl

end Helpers

/-! ## Section 2: Counter-Coverage (`CoversStep` / `CoversIds`) -/

section CounterCoverage

private structure CoversStep (s1 s2 : MonoState) : Prop where
  nextFn_le   : s1.nextFnId ≤ s2.nextFnId
  nextVt_le   : s1.nextVTableId ≤ s2.nextVTableId
  nextProm_le : s1.nextPromotedGlobalId ≤ s2.nextPromotedGlobalId
  wl_ext      : ∀ p ∈ s1.worklist, p ∈ s2.worklist
  funs_some   : ∀ k, (s1.functions.get k).isSome = true → (s2.functions.get k).isSome = true
  vts_some    : ∀ k, (s1.vtables.get k).isSome = true → (s2.vtables.get k).isSome = true
  prom_mem    : ∀ p ∈ s1.promotedGlobals, p ∈ s2.promotedGlobals
  new_fn      : ∀ n, s1.nextFnId ≤ n → n < s2.nextFnId →
    (∃ p ∈ s2.worklist, p.2 = ⟨mkName n⟩) ∨ (s2.functions.get ⟨mkName n⟩).isSome = true
  new_vt      : ∀ n, s1.nextVTableId ≤ n → n < s2.nextVTableId →
    (s2.vtables.get ⟨mkName n⟩).isSome = true
  new_prom    : ∀ n, s1.nextPromotedGlobalId ≤ n → n < s2.nextPromotedGlobalId →
    ∃ g, (⟨mkName n⟩, g) ∈ s2.promotedGlobals

private theorem CoversStep.refl (s : MonoState) : CoversStep s s where
  nextFn_le := Nat.le_refl _
  nextVt_le := Nat.le_refl _
  nextProm_le := Nat.le_refl _
  wl_ext _ h := h
  funs_some _ h := h
  vts_some _ h := h
  prom_mem _ h := h
  new_fn _ h1 h2 := absurd h2 (Nat.not_lt_of_ge h1)
  new_vt _ h1 h2 := absurd h2 (Nat.not_lt_of_ge h1)
  new_prom _ h1 h2 := absurd h2 (Nat.not_lt_of_ge h1)

private theorem CoversStep.trans {s1 s2 s3 : MonoState}
    (h12 : CoversStep s1 s2) (h23 : CoversStep s2 s3) : CoversStep s1 s3 where
  nextFn_le := Nat.le_trans h12.nextFn_le h23.nextFn_le
  nextVt_le := Nat.le_trans h12.nextVt_le h23.nextVt_le
  nextProm_le := Nat.le_trans h12.nextProm_le h23.nextProm_le
  wl_ext p hp := h23.wl_ext p (h12.wl_ext p hp)
  funs_some k hk := h23.funs_some k (h12.funs_some k hk)
  vts_some k hk := h23.vts_some k (h12.vts_some k hk)
  prom_mem p hp := h23.prom_mem p (h12.prom_mem p hp)
  new_fn n hlo hhi := by
    by_cases hmid : n < s2.nextFnId
    · rcases h12.new_fn n hlo hmid with ⟨p, hp, heq⟩ | hf
      · exact Or.inl ⟨p, h23.wl_ext p hp, heq⟩
      · exact Or.inr (h23.funs_some _ hf)
    · exact h23.new_fn n (Nat.le_of_not_lt hmid) hhi
  new_vt n hlo hhi := by
    by_cases hmid : n < s2.nextVTableId
    · exact h23.vts_some _ (h12.new_vt n hlo hmid)
    · exact h23.new_vt n (Nat.le_of_not_lt hmid) hhi
  new_prom n hlo hhi := by
    by_cases hmid : n < s2.nextPromotedGlobalId
    · rcases h12.new_prom n hlo hmid with ⟨g, hg⟩
      exact ⟨g, h23.prom_mem _ hg⟩
    · exact h23.new_prom n (Nat.le_of_not_lt hmid) hhi

private theorem addWarning_coversStep (st : MonoState) (msg : String) :
    CoversStep st (addWarning st msg) := by
  unfold addWarning
  split
  · exact CoversStep.refl st
  · exact { CoversStep.refl st with }

private theorem addWarning_coversStep_step {s0 s1 : MonoState} (msg : String)
    (h : CoversStep s0 s1) : CoversStep s0 (addWarning s1 msg) :=
  CoversStep.trans h (addWarning_coversStep s1 msg)

private theorem markGlobalUsed_coversStep (st : MonoState) (gid : Nat) :
    CoversStep st (markGlobalUsed st gid) := by
  unfold markGlobalUsed
  split
  · exact CoversStep.refl st
  · exact { CoversStep.refl st with }

private theorem internInst_coversStep (st : MonoState) (key : MonoKey) :
    CoversStep st (internInst st key).2 := by
  unfold internInst; dsimp only
  split
  · exact CoversStep.refl st
  · split
    · exact CoversStep.refl st
    · refine {
        nextFn_le := Nat.le_succ _
        nextVt_le := Nat.le_refl _
        nextProm_le := Nat.le_refl _
        wl_ext := fun _ h => List.mem_append.mpr (Or.inl h)
        funs_some := fun _ h => h
        vts_some := fun _ h => h
        prom_mem := fun _ h => h
        new_fn := fun n hlo hhi => ?_
        new_vt := fun _ hlo hhi => absurd hhi (Nat.not_lt_of_ge hlo)
        new_prom := fun _ hlo hhi => absurd hhi (Nat.not_lt_of_ge hlo)
      }
      dsimp only at hhi
      have hn : n = st.nextFnId := by omega
      subst hn
      exact Or.inl ⟨(key, ⟨mkName st.nextFnId⟩),
        List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), rfl⟩

private theorem coversStep_insert_fn (st stBase : MonoState) (fn : Function)
    (hfnId : stBase.nextFnId = st.nextFnId)
    (hvtId : stBase.nextVTableId = st.nextVTableId)
    (hprom : stBase.nextPromotedGlobalId = st.nextPromotedGlobalId)
    (hwl : stBase.worklist = st.worklist)
    (hfns : stBase.functions = st.functions)
    (hvts : stBase.vtables = st.vtables)
    (hproms : stBase.promotedGlobals = st.promotedGlobals) :
    CoversStep st { stBase with
      functions := (stBase.functions.insert ⟨mkName st.nextFnId⟩ fn).2
      nextFnId := stBase.nextFnId + 1 } where
  nextFn_le := by dsimp only; omega
  nextVt_le := by dsimp only; omega
  nextProm_le := by dsimp only; omega
  wl_ext _ h := by dsimp only; rwa [hwl]
  funs_some k h := by
    dsimp only; rw [hfns]
    exact specMap_get_insert_isSome_of_isSome _ _ _ _ h
  vts_some _ h := by dsimp only; rwa [hvts]
  prom_mem _ h := by dsimp only; rwa [hproms]
  new_fn n hlo hhi := by
    dsimp only at hhi ⊢
    have hn : n = st.nextFnId := by omega
    subst hn
    exact Or.inr (specMap_get_insert_self_isSome stBase.functions ⟨mkName st.nextFnId⟩ fn)
  new_vt _ hlo hhi := by dsimp only at hhi; omega
  new_prom _ hlo hhi := by dsimp only at hhi; omega

private theorem ensureStaticInitLock_coversStep (st : MonoState) :
    CoversStep st (ensureStaticInitLock st).2 := by
  unfold ensureStaticInitLock; dsimp only
  split
  · exact CoversStep.refl st
  · refine {
      CoversStep.refl st with
      nextProm_le := Nat.le_succ _
      prom_mem := fun _ hp => List.mem_cons_of_mem _ hp
      new_prom := fun n hlo hhi => ?_
    }
    dsimp only at hhi
    have hn : n = st.nextPromotedGlobalId := by omega
    subst hn
    exact ⟨_, List.mem_cons_self ..⟩

local macro "close_static_init_buf_coversStep" s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact CoversStep.refl $s0
  all_goals (
    cases hBuf
    exact {
      CoversStep.refl $s0 with
      nextProm_le := by dsimp only; omega
      prom_mem := fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
      new_prom := fun n hlo hhi => by
        dsimp only at hhi
        by_cases hn : n = ($s0).nextPromotedGlobalId
        · subst hn; exact ⟨_, List.mem_cons_self ..⟩
        · have hn1 : n = ($s0).nextPromotedGlobalId + 1 := by omega
          subst hn1; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    })))

local macro "close_static_init_entry_coversStep" s0:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure] at hEntry
  split at hEntry <;> try (cases hEntry; done)
  rename_i resBuf hBuf
  cases hEntry
  refine CoversStep.trans ?_ (internInst_coversStep resBuf.2.2.2.2.2.2 _)
  revert hBuf; close_static_init_buf_coversStep $s0))

private theorem internStaticInitAddr?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (gid : Nat) (inStaticInit : Bool) (st st' : MonoState) (fnName : FnName)
    (h : internStaticInitAddr? T bundle gid inStaticInit st = .ok (fnName, st')) :
    CoversStep st st' := by
  unfold internStaticInitAddr? at h
  split at h
  · simp (config := { zeta := false }) only [pure, Except.pure] at h
    cases h; exact CoversStep.refl st
  · dsimp only at h
    by_cases hIn : inStaticInit = true
    · simp (config := { zeta := false }) only [hIn, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i resBuf hBuf
      cases h
      have h1 : CoversStep st resBuf.2.2.2.2.2.2 := by
        revert hBuf; close_static_init_buf_coversStep st
      exact CoversStep.trans h1
        { coversStep_insert_fn resBuf.2.2.2.2.2.2 resBuf.2.2.2.2.2.2 _ rfl rfl rfl rfl rfl rfl rfl with }
    · simp (config := { zeta := false }) only [hIn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i resEntries hforEntries
      split at h <;> try (cases h; done)
      cases h
      refine CoversStep.trans (ensureStaticInitLock_coversStep st) ?_
      have hEntries : CoversStep (ensureStaticInitLock st).2 resEntries.1 :=
        list_forIn_except_inv _ _ resEntries _ (fun p => CoversStep (ensureStaticInitLock st).2 p.1)
          (CoversStep.refl _)
          (fun sgid _hx p hp step hstep => by
            try dsimp only at hstep
            split at hstep <;> try (cases hstep; done)
            rename_i resEntry hEntry
            cases hstep
            refine CoversStep.trans hp ?_
            revert hEntry; close_static_init_entry_coversStep p.1)
          hforEntries
      exact CoversStep.trans hEntries
        { coversStep_insert_fn resEntries.1 resEntries.1 _ rfl rfl rfl rfl rfl rfl rfl with }

private theorem internStaticGlobalGetter?_coversStep (gid : Nat) (ty : Ty) (st : MonoState) :
    CoversStep st (internStaticGlobalGetter? gid ty st).2 := by
  unfold internStaticGlobalGetter?; dsimp only
  split
  · exact CoversStep.refl st
  · let st1 := markGlobalUsed st gid
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let localsMap : SpecMap LocalName Ty := (SpecMap.empty.insert ⟨mkName 0⟩ ty).2
    let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := ⟨mkName gid⟩, offset := Size.ZERO }) (.Ptr (.Raw ty.metaKind))
    let bb0 : BasicBlock := {
      statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref ptrExpr ty))]
      terminator := .Return
      kind := .Regular
    }
    let fn : Function := {
      locals := localsMap, args := [], ret := ⟨mkName 0⟩, calling_convention := .Rust,
      blocks := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2, start := ⟨mkName 0⟩, implicit_writes := true
    }
    have h1 := markGlobalUsed_coversStep st gid
    have hfnId : st1.nextFnId = st.nextFnId := by dsimp [st1, markGlobalUsed]; split <;> rfl
    let fnName1 : FnName := ⟨mkName st1.nextFnId⟩
    have hfnm : fnName = fnName1 := congrArg FnName.mk (congrArg mkName hfnId.symm)
    have h2 : CoversStep st1 { st1 with
        functions := (st1.functions.insert fnName fn).2
        nextFnId := st1.nextFnId + 1
        staticGlobalGetters := ((gid, ty), fnName) :: st1.staticGlobalGetters } := {
      nextFn_le := Nat.le_succ _
      nextVt_le := Nat.le_refl _
      nextProm_le := Nat.le_refl _
      wl_ext := fun _ h => h
      funs_some := fun k hk => specMap_get_insert_isSome_of_isSome _ _ _ _ hk
      vts_some := fun _ h => h
      prom_mem := fun _ h => h
      new_fn := fun n hlo hhi => by
        dsimp only at hhi
        have hn : n = st.nextFnId := by omega
        subst hn
        refine Or.inr ?_
        rw [← hfnId, hfnm]
        exact specMap_get_insert_self_isSome st1.functions fnName1 fn
      new_vt := fun _ hlo hhi => absurd hhi (Nat.not_lt_of_ge hlo)
      new_prom := fun _ hlo hhi => absurd hhi (Nat.not_lt_of_ge hlo)
    }
    exact CoversStep.trans h1 h2

private theorem internSuperVTableGetter?_coversStep (superVtName : VTableName)
    (superTraitId : Nat) (st : MonoState) :
    CoversStep st (internSuperVTableGetter? superVtName superTraitId st).2 := by
  unfold internSuperVTableGetter?; dsimp only
  split
  · exact CoversStep.refl st
  · exact { coversStep_insert_fn st st _ rfl rfl rfl rfl rfl rfl rfl with }

private theorem internDropShimForDestruct?_coversStep (T : Type) [Target T]
    (bundle : PolyBundle) (traitId : Nat) (rSelf : ResolvedTy)
    (destructRef : ResolvedTraitRef) (st st' : MonoState) (fnName : FnName)
    (h : internDropShimForDestruct? T bundle traitId rSelf destructRef st = .ok (fnName, st')) :
    CoversStep st st' := by
  unfold internDropShimForDestruct? at h; dsimp only at h
  split at h
  · cases h; exact CoversStep.refl st
  · cases destructRef with
    | NoopDestruct =>
      dsimp only at h; cases h
      exact { coversStep_insert_fn st st _ rfl rfl rfl rfl rfl rfl rfl with }
    | Impl destructImplId dTys dConsts dTrs =>
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      obtain ⟨destructImpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      cases hmf : destructImpl.methods.find? (fun p => p.1 == 0) with
      | none => rw [hmf] at h; cases h
      | some p0 =>
        rw [hmf] at h; try dsimp only at h
        obtain ⟨fTys, _, h⟩ := except_bind_ok h
        obtain ⟨fConsts, _, h⟩ := except_bind_ok h
        obtain ⟨⟨fTrs, fTrParents⟩, _, h⟩ := except_bind_ok h
        try dsimp only at h
        have h' := except_pure_ok_eq h
        cases h'
        let key : MonoKey := { funId := p0.2.funId, env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents } }
        refine CoversStep.trans (internInst_coversStep st key) ?_
        exact { coversStep_insert_fn (internInst st key).2 (internInst st key).2 _ rfl rfl rfl rfl rfl rfl rfl with }
    | UnknownDestruct | UnsupportedDynAssocBound _ | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ => cases h

local macro "vtable_shim_covers_leaf" st:ident "," concreteKey:ident "," heq_inst:term : tactic => `(tactic| (
  intro h
  split at h
  · cases h
    have h_inst := internInst_coversStep $st $concreteKey
    have h_eq := $heq_inst
    rw [h_eq] at h_inst
    exact h_inst
  · split at h <;> try (cases h; done)
    cases h
    have h_inst := internInst_coversStep $st $concreteKey
    have h_eq := $heq_inst
    rw [h_eq] at h_inst
    exact CoversStep.trans h_inst { coversStep_insert_fn _ _ _ rfl rfl rfl rfl rfl rfl rfl with }))

local macro "vtable_self_covers_tail2" bundle:ident "," selfId:ident "," st:ident "," concreteKey:ident "," heq_inst:term : tactic => `(tactic| (
  intro h
  cases hgp : getPolyTy? $bundle $selfId with
  | error _ =>
    simp (config := { zeta := false }) only [hgp] at h
    cases h
  | ok ptd =>
    simp (config := { zeta := false }) only [hgp] at h
    clear hgp
    cases ptd <;> try (cases h; done)
    rename_i d v
    cases d <;> try (cases h; done)
    cases v <;> try (cases h; done)
    try dsimp (config := { zeta := false }) at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    revert h; vtable_shim_covers_leaf $st, $concreteKey, $heq_inst))

local macro "vtable_self_covers_tail1" bundle:ident "," selfId:ident "," st:ident "," concreteKey:ident "," heq_inst:term : tactic => `(tactic| (
  intro h
  cases hgp : getPolyTy? $bundle $selfId with
  | error _ =>
    simp (config := { zeta := false }) only [hgp] at h
    cases h
  | ok ptd =>
    simp (config := { zeta := false }) only [hgp] at h
    clear hgp
    cases ptd <;> try (cases h; done)
    rename_i d v
    cases d <;> try (cases h; done)
    cases v <;> try (cases h; done)
    try dsimp (config := { zeta := false }) at h
    split at h <;> try (cases h; done)
    revert h; vtable_shim_covers_leaf $st, $concreteKey, $heq_inst))

private theorem internVTableMethodShim?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv)
    (methodFun : PolyFunRef) (st st' : MonoState) (fnName : FnName)
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun st = .ok (fnName, st')) :
    CoversStep st st' := by
  unfold internVTableMethodShim? at h
  split at h <;> try (cases h; done)
  have h1 := except_bind_ok h; clear h; obtain ⟨res, _, h⟩ := h1
  dsimp only at h
  split at h <;> try (cases h; done)
  rename_i concreteKey _
  cases heq_inst : internInst st concreteKey with
  | mk concreteFn st1 =>
    rw [heq_inst] at h
    dsimp only at h
    have h2 := except_bind_ok h; clear h; obtain ⟨pf, _, h⟩ := h2
    have h3 := except_bind_ok h; clear h; obtain ⟨concreteArgTys, _, h⟩ := h3
    have h4 := except_bind_ok h; clear h; obtain ⟨retLidTy, _, h⟩ := h4
    have h5 := except_bind_ok h; clear h; obtain ⟨concreteRetTy, _, h⟩ := h5
    split at h <;>
      (try (simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    have h6 := except_bind_ok h; clear h; obtain ⟨msigRecvDef, hgp_recv, h⟩ := h6
    clear hgp_recv
    simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
      MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    · rename_i rk selfId
      revert h; vtable_self_covers_tail2 bundle, selfId, st, concreteKey, heq_inst
    · rename_i selfId _
      revert h; vtable_self_covers_tail2 bundle, selfId, st, concreteKey, heq_inst
    · rename_i selfId
      revert h; vtable_self_covers_tail1 bundle, selfId, st, concreteKey, heq_inst
    · split at h <;> try (cases h; done)
      revert h; vtable_shim_covers_leaf st, concreteKey, heq_inst

private theorem coversStep_insert_fn_dyn (st : MonoState) (fn : Function)
    (dt : List ((Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty) × FnName)) :
    CoversStep st { st with
      functions := (st.functions.insert ⟨mkName st.nextFnId⟩ fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := dt } :=
  { coversStep_insert_fn st st fn rfl rfl rfl rfl rfl rfl rfl with }

private theorem internDynDispatchTrampoline?_coversStep (T : Type) [Target T]
    (bundle : PolyBundle) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
    (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
    (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st st' : MonoState) (fnName : FnName) (byValRawRecvTy? : Option PtrType)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, byValRawRecvTy?, st')) :
    CoversStep st st' := by
  unfold internDynDispatchTrampoline? at h
  obtain ⟨td, _, h1⟩ := except_bind_ok h
  clear h
  dsimp (config := { zeta := false }) only at h1
  extract_lets _ _ _ _ _ _ jp at h1
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat)),
      jp x = .ok (fnName, byValRawRecvTy?, st') → CoversStep st st' := by
    intro x hx
    dsimp only [jp] at hx
    split at hx <;> try (cases hx; done)
    split at hx
    all_goals
      try dsimp only at hx
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at hx
      obtain ⟨argTys, _, hx⟩ := except_bind_ok hx
      obtain ⟨retTy, _, hx⟩ := except_bind_ok hx
      split at hx <;> try (cases hx; done)
      split at hx
      · try dsimp only at hx
        try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at hx
        cases hfind : st.dynTrampolines.find? (fun p => p.1 == _)
        · rw [hfind] at hx; try dsimp only at hx
          obtain ⟨_, _, hx⟩ := except_bind_ok hx
          obtain ⟨_, _, hx⟩ := except_bind_ok hx
          split at hx
          · have hst := (congrArg (fun p => p.2.2) (Except.ok.inj hx)).symm
            dsimp only at hst; rw [hst]; exact coversStep_insert_fn_dyn st _ _
          · split at hx <;> try (cases hx; done)
            split at hx <;> try (cases hx; done)
            all_goals
              (split at hx <;> try (cases hx; done)
               have hst := (congrArg (fun p => p.2.2) (Except.ok.inj hx)).symm
               dsimp only at hst; rw [hst]; exact coversStep_insert_fn_dyn st _ _)
        · rw [hfind] at hx
          have hst := (congrArg (fun p => p.2.2) (Except.ok.inj hx)).symm
          dsimp only at hst; rw [hst]; exact CoversStep.refl st
      · split at hx <;> try (cases hx; done)
        try dsimp only at hx
        try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at hx
        cases hfind : st.dynTrampolines.find? (fun p => p.1 == _)
        · rw [hfind] at hx; try dsimp only at hx
          obtain ⟨_, _, hx⟩ := except_bind_ok hx
          obtain ⟨_, _, hx⟩ := except_bind_ok hx
          split at hx
          · have hst := (congrArg (fun p => p.2.2) (Except.ok.inj hx)).symm
            dsimp only at hst; rw [hst]; exact coversStep_insert_fn_dyn st _ _
          · split at hx <;> try (cases hx; done)
            split at hx <;> try (cases hx; done)
            all_goals
              (split at hx <;> try (cases hx; done)
               have hst := (congrArg (fun p => p.2.2) (Except.ok.inj hx)).symm
               dsimp only at hst; rw [hst]; exact coversStep_insert_fn_dyn st _ _)
        · rw [hfind] at hx
          have hst := (congrArg (fun p => p.2.2) (Except.ok.inj hx)).symm
          dsimp only at hst; rw [hst]; exact CoversStep.refl st
  by_cases hcond : (td.langItem == some "Destruct" && methodId == 0) = true
  · simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
      throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, ↓reduceIte] at h1
    cases h0 : dynTys[0]? with
    | none => simp (config := { zeta := false }) only [h0] at h1; cases h1
    | some dyn0 =>
      simp (config := { zeta := false }) only [h0] at h1
      cases hlay : dyn0.pointee.layout <;>
        simp (config := { zeta := false }) only [hlay] at h1 <;> try (cases h1; done)
      rename_i tn
      cases h2 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
      | none => simp (config := { zeta := false }) only [h2] at h1; cases h1
      | some vtd =>
        simp (config := { zeta := false }) only [h2] at h1
        cases h3 : vtd.dropSlot? with
        | none => simp (config := { zeta := false }) only [h3] at h1; cases h1
        | some dSlot =>
          simp (config := { zeta := false }) only [h3] at h1
          cases h4 : vtd.vtableMethodSlots with
          | some slots =>
            simp (config := { zeta := false }) only [h4] at h1
            by_cases h5 : (!slots.contains dSlot) = true
            · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h1; cases h1
            · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h1
              exact hjp _ h1
          | none =>
            simp (config := { zeta := false }) only [h4] at h1
            by_cases h5 : (!(List.range vtd.methods.length).contains dSlot) = true
            · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h1; cases h1
            · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h1
              exact hjp _ h1
  · simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
      throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, Bool.false_eq_true, ↓reduceIte] at h1
    cases h0 : td.vtableMethodMap.find? (fun p => p.1 == methodId) with
    | none => simp (config := { zeta := false }) only [h0] at h1; cases h1
    | some p =>
      simp (config := { zeta := false }) only [h0] at h1
      cases h1' : dynTys[0]? with
      | none =>
        simp (config := { zeta := false }) only [h1'] at h1
        exact hjp _ h1
      | some dyn0 =>
        simp (config := { zeta := false }) only [h1'] at h1
        cases h2 : dyn0.pointee.layout <;>
          simp (config := { zeta := false }) only [h2] at h1 <;>
          try exact hjp _ h1
        rename_i tn
        by_cases h3 : (tn == ({ raw := mkName tid } : TraitName) && dynSuperPath.isEmpty) = true
        · simp (config := { zeta := false }) only [h3, ↓reduceIte] at h1
          exact hjp _ h1
        · simp (config := { zeta := false }) only [h3, Bool.false_eq_true, ↓reduceIte] at h1
          cases h4 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
          | none => simp (config := { zeta := false }) only [h4] at h1; cases h1
          | some vtd =>
            simp (config := { zeta := false }) only [h4] at h1
            cases h5 : (if (!dynSuperPath.isEmpty) = true then
                resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid
              else
                findSuperTraitSlotPath? bundle vtd.id tid) with
            | none => simp (config := { zeta := false }) only [h5] at h1; cases h1
            | some spath =>
              simp (config := { zeta := false }) only [h5] at h1
              exact hjp _ h1

private theorem coversStep_finish_vt (st curSt endSt : MonoState) (vt : VTable)
    (hcur_fn : curSt.nextFnId = st.nextFnId)
    (hcur_vt : curSt.nextVTableId = st.nextVTableId + 1)
    (hcur_prom : curSt.nextPromotedGlobalId = st.nextPromotedGlobalId)
    (hcur_wl : curSt.worklist = st.worklist)
    (hcur_funs : curSt.functions = st.functions)
    (hcur_vts : curSt.vtables = st.vtables)
    (hcur_proms : curSt.promotedGlobals = st.promotedGlobals)
    (hsub : CoversStep curSt endSt) :
    CoversStep st { endSt with vtables := (endSt.vtables.insert ⟨mkName st.nextVTableId⟩ vt).2 } where
  nextFn_le := hcur_fn ▸ hsub.nextFn_le
  nextVt_le := Nat.le_trans (Nat.le_of_lt (by omega)) hsub.nextVt_le
  nextProm_le := hcur_prom ▸ hsub.nextProm_le
  wl_ext p hp := hsub.wl_ext p (hcur_wl ▸ hp)
  funs_some k hk := hsub.funs_some k (hcur_funs ▸ hk)
  vts_some k hk := specMap_get_insert_isSome_of_isSome _ _ _ _ (hsub.vts_some k (hcur_vts ▸ hk))
  prom_mem p hp := hsub.prom_mem p (hcur_proms ▸ hp)
  new_fn n hlo hhi := hsub.new_fn n (hcur_fn ▸ hlo) hhi
  new_vt n hlo hhi := by
    by_cases heq : n = st.nextVTableId
    · subst heq
      exact specMap_get_insert_self_isSome endSt.vtables ⟨mkName st.nextVTableId⟩ vt
    · have hlo' : curSt.nextVTableId ≤ n := by omega
      exact specMap_get_insert_isSome_of_isSome _ _ _ _ (hsub.new_vt n hlo' hhi)
  new_prom n hlo hhi := hsub.new_prom n (hcur_prom ▸ hlo) hhi

private theorem internBuiltinCopyClone?_coversStep (isCloneFrom : Bool) (rSelf : ResolvedTy)
    (st : MonoState) :
    CoversStep st (internBuiltinCopyClone? isCloneFrom rSelf st).2 := by
  unfold internBuiltinCopyClone?; dsimp only
  split
  · exact CoversStep.refl st
  · exact { coversStep_insert_fn st st _ rfl rfl rfl rfl rfl rfl rfl with }

private theorem resolveCallee?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (callee : PolyCallee) (st st' : MonoState) (fnName : FnName)
    (h : resolveCallee? T bundle env callee st = .ok (fnName, st')) :
    CoversStep st st' := by
  unfold resolveCallee? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  obtain ⟨rc, _, h⟩ := except_bind_ok h
  cases rc with
  | mono key =>
    have h' := except_pure_ok_eq h
    have hst' : st' = (internInst st key).2 := (congrArg Prod.snd h').symm
    rw [hst']; exact internInst_coversStep st key
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    try dsimp only at h
    obtain ⟨⟨fnName', byValRawRecvTy?, st1⟩, hd, h⟩ := except_bind_ok h
    split at h
    · cases h
    · have h' := except_pure_ok_eq h
      cases h'
      exact internDynDispatchTrampoline?_coversStep T bundle tid dynTys dynConsts
        methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st _ fnName' byValRawRecvTy? hd
  | builtinCopyClone isCloneFrom rSelf =>
    have h' := except_pure_ok_eq h
    have hst' : st' = (internBuiltinCopyClone? isCloneFrom rSelf st).2 := (congrArg Prod.snd h').symm
    rw [hst']; exact internBuiltinCopyClone?_coversStep isCloneFrom rSelf st
  | staticGlobalGetter gid gTy =>
    have h' := except_pure_ok_eq h
    have hst' : st' = (internStaticGlobalGetter? gid gTy st).2 := (congrArg Prod.snd h').symm
    rw [hst']; exact internStaticGlobalGetter?_coversStep gid gTy st
  | staticInitAddr gid =>
    exact internStaticInitAddr?_coversStep T bundle gid false st st' fnName h
  | noopDestruct => cases h

private theorem internBuiltinSizedVTable?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName)
    (h : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st = .ok (vtName, st')) :
    CoversStep st st' := by
  unfold internBuiltinSizedVTable? at h; dsimp only at h
  split at h
  · have h' := except_pure_ok_eq h; cases h'; exact CoversStep.refl st
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    cases hlay : rSelf.pointee.layout
    all_goals (try (rw [hlay] at h; cases h; done))
    rw [hlay] at h; dsimp only at h
    cases hcell : rSelf.pointee.unsafe_cells
    all_goals (try (rw [hcell] at h; cases h; done))
    rw [hcell] at h; dsimp only at h
    obtain ⟨td, _, h⟩ := except_bind_ok h
    try dsimp only at h
    let curSt : MonoState := {
      st with
        builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st.nextVTableId⟩) :: st.builtinSizedVTables
        nextVTableId := st.nextVTableId + 1
    }
    obtain ⟨res, hfor, hret⟩ := except_bind_ok h
    have hret' := except_pure_ok_eq hret
    cases hret'
    have hsub : CoversStep curSt res.1 :=
      list_forIn_except_inv _ (curSt, SpecMap.empty) res _
        (fun p => CoversStep curSt p.1) (CoversStep.refl curSt)
        (fun slotIdx _ p hp step hstep => by
          split at hstep
          · cases selfDestructRef? with
            | none => cases hstep
            | some dRef =>
              dsimp only at hstep
              obtain ⟨⟨fnName, nxtSt⟩, hd, hs⟩ := except_bind_ok hstep
              have hs' := except_pure_ok_eq hs; cases hs'
              exact CoversStep.trans hp
                (internDropShimForDestruct?_coversStep T bundle traitId rSelf dRef p.1 nxtSt fnName hd)
          · cases hstep)
        hfor
    exact coversStep_finish_vt st curSt res.1 _ rfl rfl rfl rfl rfl rfl rfl hsub

private theorem internVTable_tail_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (vt : PolyVTableDecl) (rSelf : ResolvedTy)
    (sz : Size) (al : Align) (cells : SpecList (Offset × Size))
    (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName) (fuel' : Nat)
    (ihVt : ∀ (gid : Nat) (env : MonoEnv) (s0 s1 : MonoState) (vn : VTableName),
      internVTable? T bundle gid env s0 fuel' = .ok (vn, s1) → CoversStep s0 s1)
    (ihSynth : ∀ (iid : Nat) (env : MonoEnv) (s0 s1 : MonoState) (vn : VTableName),
      internSynthesizedVTable? T bundle iid env s0 fuel' = .ok (vn, s1) → CoversStep s0 s1)
    (h : (do
      let key : VTableMonoKey := { globalId, env := vtEnv }
      let vtN : VTableName := ⟨mkName st.nextVTableId⟩
      let mut curSt : MonoState := {
        st with
          vtableAssigned := (key, vtN) :: st.vtableAssigned
          nextVTableId := st.nextVTableId + 1
      }
      let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
      for (slotIdx, mFun) in vt.methods do
        let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
        curSt := nxtSt
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      for ss in vt.superSlots do
        let (superVtName, nxtSt) ← match ss.target with
          | .Global gid tArgs cArgs trArgs =>
            let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
            let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
            let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
            let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
            internVTable? T bundle gid subEnv curSt fuel'
          | .TraitRef trId =>
            match ← resolveTraitRef? T bundle vtEnv trId with
            | .Impl sImplId sImplTys sImplConsts sImplTrs =>
              let sTimpl ← findTraitImpl? bundle sImplId
              let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
              match sTimpl.vtableGlobalId with
              | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
              | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
            | .Builtin sTid _ _ =>
              internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
            | other =>
              throw s!"supertrait slot {ss.slotIdx} of VTable `{vt.name}` resolved to {repr other}"
        curSt := nxtSt
        let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId curSt
        curSt := nxtSt2
        methodsMap := (methodsMap.insert ⟨mkName ss.slotIdx⟩ getterFn).2
      let vtable : VTable := {
        trait_name := ⟨mkName vt.traitId⟩
        size := sz
        align := al
        cells
        methods := methodsMap
      }
      return (vtN, { curSt with vtables := (curSt.vtables.insert vtN vtable).2 }) : Except String (VTableName × MonoState)) = .ok (vtName, st')) :
    CoversStep st st' := by
  dsimp only at h
  let key : VTableMonoKey := { globalId, env := vtEnv }
  let vtN : VTableName := ⟨mkName st.nextVTableId⟩
  let curSt : MonoState := {
    st with
      vtableAssigned := (key, vtN) :: st.vtableAssigned
      nextVTableId := st.nextVTableId + 1
  }
  obtain ⟨loop1Res, hfor1, h⟩ := except_bind_ok h
  try dsimp only at h
  obtain ⟨loop2Res, hfor2, hret⟩ := except_bind_ok h
  try dsimp only at hret
  have hret' := except_pure_ok_eq hret; cases hret'
  have h1 : CoversStep curSt loop1Res.1 :=
    list_forIn_except_inv vt.methods (curSt, SpecMap.empty) loop1Res _
      (fun p => CoversStep curSt p.1) (CoversStep.refl curSt)
      (fun item _ p hp step hstep => by
        try dsimp only at hstep
        obtain ⟨⟨fnName, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
        have hs' := except_pure_ok_eq hs; cases hs'
        exact CoversStep.trans hp (resolveCallee?_coversStep T bundle vtEnv (.Fun item.2) p.1 nxtSt fnName hc))
      hfor1
  have h2 : CoversStep curSt loop2Res.1 :=
    list_forIn_except_inv vt.superSlots loop1Res loop2Res _
      (fun p => CoversStep curSt p.1) h1
      (fun ss _ p hp step hstep => by
        cases htgt : ss.target with
        | Global gid tArgs cArgs trArgs =>
          rw [htgt] at hstep; try dsimp only at hstep
          obtain ⟨sTys, _, hstep⟩ := except_bind_ok hstep
          obtain ⟨sConsts, _, hstep⟩ := except_bind_ok hstep
          obtain ⟨⟨sTrs, sTrParents⟩, _, hstep⟩ := except_bind_ok hstep
          obtain ⟨⟨superVtName, nxtSt⟩, hs1, hs2⟩ := except_bind_ok hstep
          try dsimp only at hs2
          have hs2' := except_pure_ok_eq hs2; cases hs2'
          exact CoversStep.trans (CoversStep.trans hp (ihVt gid _ p.1 nxtSt superVtName hs1))
            (internSuperVTableGetter?_coversStep superVtName ss.superTraitId nxtSt)
        | TraitRef trId =>
          rw [htgt] at hstep; try dsimp only at hstep
          obtain ⟨tr, _, hstep⟩ := except_bind_ok hstep
          try dsimp only at hstep
          cases tr with
          | Impl sImplId sImplTys sImplConsts sImplTrs =>
            obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
            try dsimp only at hstep
            cases hvgi : sTimpl.vtableGlobalId with
            | some sVtGid =>
              rw [hvgi] at hstep
              obtain ⟨⟨superVtName, nxtSt⟩, hs1, hs2⟩ := except_bind_ok hstep
              try dsimp only at hs2
              have hs2' := except_pure_ok_eq hs2; cases hs2'
              exact CoversStep.trans (CoversStep.trans hp (ihVt sVtGid _ p.1 nxtSt superVtName hs1))
                (internSuperVTableGetter?_coversStep superVtName ss.superTraitId nxtSt)
            | none =>
              rw [hvgi] at hstep
              obtain ⟨⟨superVtName, nxtSt⟩, hs1, hs2⟩ := except_bind_ok hstep
              try dsimp only at hs2
              have hs2' := except_pure_ok_eq hs2; cases hs2'
              exact CoversStep.trans (CoversStep.trans hp (ihSynth sImplId _ p.1 nxtSt superVtName hs1))
                (internSuperVTableGetter?_coversStep superVtName ss.superTraitId nxtSt)
          | Builtin sTid _ _ =>
            obtain ⟨⟨superVtName, nxtSt⟩, hs1, hs2⟩ := except_bind_ok hstep
            try dsimp only at hs2
            have hs2' := except_pure_ok_eq hs2; cases hs2'
            exact CoversStep.trans (CoversStep.trans hp
              (internBuiltinSizedVTable?_coversStep T bundle sTid rSelf selfDestructRef? p.1 nxtSt superVtName hs1))
              (internSuperVTableGetter?_coversStep superVtName ss.superTraitId nxtSt)
          | _ =>
            obtain ⟨_, hth, _⟩ := except_bind_ok hstep
            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth)
      hfor2
  exact coversStep_finish_vt st curSt loop2Res.1 _ rfl rfl rfl rfl rfl rfl rfl h2

mutual
  private theorem internVTable?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
      (globalId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (h : internVTable? T bundle globalId vtEnv st fuel = .ok (vtName, st')) :
      CoversStep st st' := by
    cases fuel with
    | zero =>
      unfold internVTable? at h
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | succ fuel' =>
      unfold internVTable? at h; dsimp only at h
      cases hfind : st.vtableAssigned.find? (fun p => p.1 == ({ globalId, env := vtEnv } : VTableMonoKey))
      · rw [hfind] at h; try dsimp only at h
        obtain ⟨vt, _, h⟩ := except_bind_ok h
        obtain ⟨rSelf, _, h⟩ := except_bind_ok h
        try dsimp only at h
        cases hlay : rSelf.pointee.layout
        all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
        rw [hlay] at h; try dsimp only at h
        cases hcell : rSelf.pointee.unsafe_cells
        all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
        rw [hcell] at h; try dsimp only at h
        cases htimpl : bundle.traitImpls.find? (fun ti =>
          ti.vtableGlobalId == some globalId && ti.numTypeVars == vt.numTypeVars &&
          ti.numConstVars == vt.numConstVars && ti.numTraitClauses == vt.numTraitClauses) <;>
          (rw [htimpl] at h; try dsimp only at h)
        rotate_left 1
        rename_i timpl
        obtain ⟨td, _, h⟩ := except_bind_ok h
        try dsimp only at h
        cases hsd : td.selfDestructClauseIdx? <;> (rw [hsd] at h; try dsimp only at h)
        rotate_left 1
        rename_i dIdx
        cases himp : timpl.impliedTraitRefs[dIdx]? <;> (rw [himp] at h; try dsimp only at h)
        rotate_left 1
        obtain ⟨_, _, h⟩ := except_bind_ok h
        all_goals
          obtain ⟨selfDestructRef?, _, h⟩ := except_bind_ok h
          exact internVTable_tail_coversStep T bundle globalId vtEnv vt rSelf _ _ _
            selfDestructRef? st st' vtName fuel'
            (fun gid env s0 s1 vn h1 => internVTable?_coversStep T bundle gid env s0 s1 vn fuel' h1)
            (fun iid env s0 s1 vn h1 => internSynthesizedVTable?_coversStep T bundle iid env s0 s1 vn fuel' h1)
            h
      · rw [hfind] at h; have h' := except_pure_ok_eq h; cases h'; exact CoversStep.refl st
  termination_by fuel
  decreasing_by all_goals omega

  private theorem internSynthesizedVTable?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
      (implId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (h : internSynthesizedVTable? T bundle implId vtEnv st fuel = .ok (vtName, st')) :
      CoversStep st st' := by
    cases fuel with
    | zero =>
      unfold internSynthesizedVTable? at h
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | succ fuel' =>
      unfold internSynthesizedVTable? at h; dsimp only at h
      cases hfind : st.synthVTables.find? (fun p => p.1 == (implId, vtEnv))
      · rw [hfind] at h; try dsimp only at h
        obtain ⟨timpl, _, h⟩ := except_bind_ok h
        obtain ⟨td, _, h⟩ := except_bind_ok h
        try dsimp only at h
        cases hsp : timpl.implTypeArgs[0]?
        · rw [hsp] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · rw [hsp] at h; try dsimp only at h
          obtain ⟨rSelf, _, h⟩ := except_bind_ok h
          try dsimp only at h
          cases hlay : rSelf.pointee.layout
          all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
          rw [hlay] at h; try dsimp only at h
          cases hcell : rSelf.pointee.unsafe_cells
          all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
          rw [hcell] at h; try dsimp only at h
          cases hsd : td.selfDestructClauseIdx? <;> (rw [hsd] at h; try dsimp only at h)
          rotate_left 1
          rename_i dIdx
          cases himp : timpl.impliedTraitRefs[dIdx]? <;> (rw [himp] at h; try dsimp only at h)
          · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
          obtain ⟨_, _, h⟩ := except_bind_ok h
          all_goals
            obtain ⟨selfDestructRef?, _, h⟩ := except_bind_ok h
            let curSt : MonoState := {
              st with
                synthVTables := ((implId, vtEnv), ⟨mkName st.nextVTableId⟩) :: st.synthVTables
                nextVTableId := st.nextVTableId + 1
            }
            obtain ⟨loopRes, hforIn, hret⟩ := except_bind_ok h
            try dsimp only at hret
            have hret' := except_pure_ok_eq hret; cases hret'
            have h1 : CoversStep curSt loopRes.1 :=
              list_forIn_except_inv _ (curSt, SpecMap.empty) loopRes _
                (fun p => CoversStep curSt p.1) (CoversStep.refl curSt)
                (fun slotIdx _ p hp step hstep => by
                  try dsimp only at hstep
                  cases hvm : td.vtableMethodMap.find? (fun q => q.2 == slotIdx) with
                  | some mp =>
                    rw [hvm] at hstep; try dsimp only at hstep
                    cases hm : timpl.methods.find? (fun q => q.1 == mp.1) with
                    | none =>
                      rw [hm] at hstep
                      simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep
                      cases hstep
                    | some mf =>
                      rw [hm] at hstep; try dsimp only at hstep
                      obtain ⟨⟨fnName, nxtSt⟩, hs1, hrest⟩ := except_bind_ok hstep
                      try dsimp only at hrest
                      obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
                      have hrest' := except_pure_ok_eq hrest; cases hrest'
                      exact CoversStep.trans hp
                        (internVTableMethodShim?_coversStep T bundle td mp.1 vtEnv mf.2 p.1 nxtSt fnName hs1)
                  | none =>
                    rw [hvm] at hstep; try dsimp only at hstep
                    by_cases hnone : td.vtableMethodSlots.isNone = true
                    · simp only [hnone, ↓reduceIte] at hstep
                      cases hm : timpl.methods.find? (fun q => q.1 == slotIdx) with
                      | none =>
                        rw [hm] at hstep
                        simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep
                        cases hstep
                      | some mf =>
                        rw [hm] at hstep; try dsimp only at hstep
                        obtain ⟨⟨fnName, nxtSt⟩, hs1, hrest⟩ := except_bind_ok hstep
                        try dsimp only at hrest
                        obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
                        have hrest' := except_pure_ok_eq hrest; cases hrest'
                        exact CoversStep.trans hp
                          (internVTableMethodShim?_coversStep T bundle td slotIdx vtEnv mf.2 p.1 nxtSt fnName hs1)
                    · simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hstep
                      by_cases hdrop : (td.dropSlot? == some slotIdx) = true
                      · simp only [hdrop, ↓reduceIte] at hstep
                        cases hsdRef : selfDestructRef? with
                        | none =>
                          rw [hsdRef] at hstep
                          simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep
                          cases hstep
                        | some dRef =>
                          rw [hsdRef] at hstep; try dsimp only at hstep
                          obtain ⟨⟨fnName, nxtSt⟩, hs1, hrest⟩ := except_bind_ok hstep
                          try dsimp only at hrest
                          obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
                          have hrest' := except_pure_ok_eq hrest; cases hrest'
                          exact CoversStep.trans hp
                            (internDropShimForDestruct?_coversStep T bundle td.id rSelf dRef p.1 nxtSt fnName hs1)
                      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hstep
                        cases hsup : td.superTraitSlots.find? (fun q => q.1 == slotIdx) with
                        | none =>
                          rw [hsup] at hstep
                          simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep
                          cases hstep
                        | some sup =>
                          rw [hsup] at hstep; try dsimp only at hstep
                          cases himp2 : timpl.impliedTraitRefs[sup.2.1]? with
                          | none =>
                            rw [himp2] at hstep
                            simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep
                            cases hstep
                          | some superTrId =>
                            rw [himp2] at hstep; try dsimp only at hstep
                            obtain ⟨tr, _, hstep⟩ := except_bind_ok hstep
                            try dsimp only at hstep
                            cases tr with
                            | Impl sImplId sImplTys sImplConsts sImplTrs =>
                              obtain ⟨sTimpl, _, hstep⟩ := except_bind_ok hstep
                              try dsimp only at hstep
                              cases hvgi : sTimpl.vtableGlobalId with
                              | some sVtGid =>
                                rw [hvgi] at hstep
                                obtain ⟨⟨superVtName, nxtSt⟩, hs1, hrest⟩ := except_bind_ok hstep
                                try dsimp only at hrest
                                obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
                                have hrest' := except_pure_ok_eq hrest; cases hrest'
                                exact CoversStep.trans (CoversStep.trans hp
                                  (internVTable?_coversStep T bundle sVtGid
                                    { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                                    p.1 nxtSt superVtName fuel' hs1))
                                  (internSuperVTableGetter?_coversStep superVtName sup.2.2 nxtSt)
                              | none =>
                                rw [hvgi] at hstep
                                obtain ⟨⟨superVtName, nxtSt⟩, hs1, hrest⟩ := except_bind_ok hstep
                                try dsimp only at hrest
                                obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
                                have hrest' := except_pure_ok_eq hrest; cases hrest'
                                exact CoversStep.trans (CoversStep.trans hp
                                  (internSynthesizedVTable?_coversStep T bundle sImplId
                                    { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                                    p.1 nxtSt superVtName fuel' hs1))
                                  (internSuperVTableGetter?_coversStep superVtName sup.2.2 nxtSt)
                            | Builtin sTid _ _ =>
                              obtain ⟨⟨superVtName, nxtSt⟩, hs1, hrest⟩ := except_bind_ok hstep
                              try dsimp only at hrest
                              obtain ⟨_, _, hrest⟩ := except_bind_ok hrest
                              have hrest' := except_pure_ok_eq hrest; cases hrest'
                              exact CoversStep.trans (CoversStep.trans hp
                                (internBuiltinSizedVTable?_coversStep T bundle sTid rSelf selfDestructRef? p.1 nxtSt superVtName hs1))
                                (internSuperVTableGetter?_coversStep superVtName sup.2.2 nxtSt)
                            | _ =>
                              obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth
                              cases hth)
                hforIn
            exact coversStep_finish_vt st curSt loopRes.1 _ rfl rfl rfl rfl rfl rfl rfl h1
      · rw [hfind] at h; have h' := except_pure_ok_eq h; cases h'; exact CoversStep.refl st
  termination_by fuel
  decreasing_by all_goals omega
end

private theorem lowerConst?_coversStep (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (c : PolyConst) (expectedTy : Ty) (st st' : MonoState) (mv : ValueExpr)
    (h : lowerConst? T bundle env c expectedTy st = .ok (mv, st')) :
    CoversStep st st' := by
  cases c with
  | Bool _ | PtrNoProvenance _ =>
    unfold lowerConst? at h; cases h; exact CoversStep.refl st
  | Unsupported _ | TypeId _ =>
    unfold lowerConst? at h; cases h
  | GlobalRef declId _ _ =>
    unfold lowerConst? at h; dsimp only at h
    split at h
    · split at h
      · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · try dsimp only at h
        split at h
        · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          cases h
        · have h' := except_pure_ok_eq h; cases h'; exact markGlobalUsed_coversStep st declId
    · try dsimp only at h
      split at h
      · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · have h' := except_pure_ok_eq h; cases h'; exact markGlobalUsed_coversStep st declId
  | Int _ _ =>
    unfold lowerConst? at h
    dsimp only at h
    split at h <;> (cases h; exact CoversStep.refl st)
  | Var _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    · try dsimp only at h
      split at h <;> try (cases h; done)
      split at h <;> (cases h; exact CoversStep.refl st)
  | SizeOf _ | AlignOf _ | OffsetOf _ _ _ =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    cases h; exact CoversStep.refl st
  | FnPtr funId tArgs cArgs trArgs =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨fnName, st1⟩, hr, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact resolveCallee?_coversStep T bundle env _ st st1 fnName hr
  | TraitFnPtr tr mid tArgs cArgs trArgs =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨fnName, st1⟩, hr, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact resolveCallee?_coversStep T bundle env _ st st1 fnName hr
  | VTablePtr globalId _ tArgs cArgs trArgs =>
    unfold lowerConst? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨⟨vtName, st1⟩, hv, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact internVTable?_coversStep T bundle globalId _ st st1 vtName 32 hv
  | TraitVTablePtr trId _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    obtain ⟨tr, _, h⟩ := except_bind_ok h
    cases tr with
    | Impl implId implTys implConsts implTrs =>
      try dsimp only at h
      obtain ⟨timpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      cases hvgi : timpl.vtableGlobalId with
      | some vtGid =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, st1⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h
        cases h'; exact internVTable?_coversStep T bundle vtGid _ st st1 vtName 32 hv
      | none =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, st1⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h
        cases h'; exact internSynthesizedVTable?_coversStep T bundle implId _ st st1 vtName 32 hv
    | UnknownDestruct | UnsupportedDynAssocBound _ | NoopDestruct | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ => cases h
  | TraitConst trId cid =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    obtain ⟨tr, _, h⟩ := except_bind_ok h
    cases tr with
    | Impl implId implTys _ _ =>
      try dsimp only at h
      obtain ⟨timpl, _, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · split at h <;> try (cases h; done)
        split at h <;> (cases h; exact CoversStep.refl st)
      · split at h
        · cases h
        · have h' := except_pure_ok_eq h
          cases h'; exact markGlobalUsed_coversStep st _
    | UnknownDestruct | UnsupportedDynAssocBound _ | NoopDestruct | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ => cases h

mutual
  private theorem lowerPlaceCore?_coversStep (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (st st' : MonoState) (mp : PlaceExpr) (pt : PointeeOnlyTree)
      (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
      (allowPointeeOnly : Bool) (localTrees : List (Nat × PointeeOnlyTree))
      (h : lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals allowPointeeOnly localTrees = .ok (mp, pt, st')) :
      CoversStep st st' := by
    cases p with
    | Local _ =>
      unfold lowerPlaceCore? at h; dsimp only at h
      split at h <;> (cases h; exact CoversStep.refl st)
    | Global declId _ _ =>
      unfold lowerPlaceCore? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      obtain ⟨gRes, _, h⟩ := except_bind_ok h
      try dsimp only at h
      cases hmk : gRes.ty.metaKind with
      | None =>
        rw [hmk] at h
        have h' := except_pure_ok_eq h
        cases h'; exact markGlobalUsed_coversStep st declId
      | ElementCount =>
        rw [hmk] at h; dsimp only at h
        split at h <;> try (cases h; done)
        obtain ⟨⟨metaVal, st1⟩, hc, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        exact CoversStep.trans (lowerConst?_coversStep T bundle _ _ _ st st1 metaVal hc)
          (markGlobalUsed_coversStep st1 declId)
      | VTablePointer _ =>
        rw [hmk] at h; dsimp only at h
        split at h <;> try (cases h; done)
        obtain ⟨⟨metaVal, st1⟩, hc, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        exact CoversStep.trans (lowerConst?_coversStep T bundle _ _ _ st st1 metaVal hc)
          (markGlobalUsed_coversStep st1 declId)
    | Deref operand _ =>
      unfold lowerPlaceCore? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨opExpr, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'; exact lowerValue?_coversStep T bundle env operand st st1 opExpr promotedSubs noRetagLocals localTrees hl
    | Field root _ =>
      unfold lowerPlaceCore? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl, h⟩ := except_bind_ok h
      repeat' (split at h <;> try (cases h; done))
      all_goals
        (cases h
         exact lowerPlaceCore?_coversStep T bundle env root st st1 mRoot rootTree promotedSubs noRetagLocals allowPointeeOnly localTrees hl)
    | Index root index =>
      unfold lowerPlaceCore? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mIdx, st2⟩, hl2, h⟩ := except_bind_ok h
      repeat' (split at h <;> try (cases h; done))
      all_goals
        (cases h
         exact CoversStep.trans
           (lowerPlaceCore?_coversStep T bundle env root st st1 mRoot rootTree promotedSubs noRetagLocals allowPointeeOnly localTrees hl1)
           (lowerValue?_coversStep T bundle env index st1 st2 mIdx promotedSubs noRetagLocals localTrees hl2))
    | Downcast root _ _ =>
      unfold lowerPlaceCore? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      repeat' (split at h <;> try (cases h; done))
      all_goals
        (cases h
         exact lowerPlaceCore?_coversStep T bundle env root st st1 mRoot rootTree promotedSubs noRetagLocals allowPointeeOnly localTrees hl)
  termination_by structural p

  private theorem lowerValueList?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (vs : List PolyValueExpr) (st st' : MonoState) (mvs : List ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
      (localTrees : List (Nat × PointeeOnlyTree))
      (h : lowerValueList? T bundle env vs st promotedSubs noRetagLocals localTrees = .ok (mvs, st')) :
      CoversStep st st' := by
    cases vs with
    | nil => unfold lowerValueList? at h; cases h; exact CoversStep.refl st
    | cons v rest =>
      unfold lowerValueList? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨mv, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mRest, st2⟩, hl2, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'
      exact CoversStep.trans
        (lowerValue?_coversStep T bundle env v st st1 mv promotedSubs noRetagLocals localTrees hl1)
        (lowerValueList?_coversStep T bundle env rest st1 st2 mRest promotedSubs noRetagLocals localTrees hl2)
  termination_by structural vs

  private theorem lowerValue?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (v : PolyValueExpr) (st st' : MonoState) (mv : ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
      (localTrees : List (Nat × PointeeOnlyTree))
      (h : lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees = .ok (mv, st')) :
      CoversStep st st' := by
    cases v with
    | Constant c pty =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨mTy, _, h⟩ := except_bind_ok h
      split at h
      · split at h <;> (cases h; try exact CoversStep.refl st)
      · split at h
        · cases h
        · try dsimp only at h
          split at h <;> try (cases h; done)
          split at h <;> (cases h; try exact CoversStep.refl st)
      · cases h; exact CoversStep.refl st
      · cases h; exact CoversStep.refl st
      · exact lowerConst?_coversStep T bundle env c mTy st st' mv h
    | Tuple elems _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨⟨mElems, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'; exact lowerValueList?_coversStep T bundle env elems st st1 mElems promotedSubs noRetagLocals localTrees hl
    | Repeat val _ _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨n, _, h⟩ := except_bind_ok h
      split at h
      · cases h
      · try dsimp only at h
        obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h
        cases h'; exact lowerValue?_coversStep T bundle env val st st1 mVal promotedSubs noRetagLocals localTrees hl
    | Union _ expr _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨⟨mExpr, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'; exact lowerValue?_coversStep T bundle env expr st st1 mExpr promotedSubs noRetagLocals localTrees hl
    | Variant _ _ data _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      cases data with
      | Tuple elems _ =>
        dsimp only at h
        obtain ⟨⟨mElems, st1⟩, hl, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h
        cases h'; exact lowerValueList?_coversStep T bundle env elems st st1 mElems promotedSubs noRetagLocals localTrees hl
      | _ =>
        try dsimp only at h
        obtain ⟨⟨mData, st1⟩, hl, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h
        cases h'; exact lowerValue?_coversStep T bundle env _ st st1 mData promotedSubs noRetagLocals localTrees hl
    | GetDiscriminant place _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨mPlace, pt, st1⟩, hl, h⟩ := except_bind_ok h
      repeat' (split at h <;> try (cases h; done))
      all_goals
        (cases h
         exact lowerPlaceCore?_coversStep T bundle env place st st1 mPlace pt promotedSubs noRetagLocals false localTrees hl)
    | Load place =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨mPlace, pt, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'; exact lowerPlaceCore?_coversStep T bundle env place st st1 mPlace pt promotedSubs noRetagLocals false localTrees hl
    | AddrOf target _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨⟨mTarget, pt, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨mPtrTy, _, h⟩ := except_bind_ok h
      cases mPtrTy <;> try (cases h; done)
      dsimp only at h
      split at h
      · have h' := except_pure_ok_eq h
        cases h'; exact lowerPlaceCore?_coversStep T bundle env target st _ mTarget pt promotedSubs noRetagLocals true localTrees hl
      · have h' := except_pure_ok_eq h
        cases h'; exact lowerPlaceCore?_coversStep T bundle env target st _ mTarget pt promotedSubs noRetagLocals true localTrees hl
    | UnOp _ operand =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨mOp, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'; exact lowerValue?_coversStep T bundle env operand st st1 mOp promotedSubs noRetagLocals localTrees hl
    | BinOp _ left right =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨mL, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mR, st2⟩, hl2, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h
      cases h'
      exact CoversStep.trans
        (lowerValue?_coversStep T bundle env left st st1 mL promotedSubs noRetagLocals localTrees hl1)
        (lowerValue?_coversStep T bundle env right st1 st2 mR promotedSubs noRetagLocals localTrees hl2)
    | SizeOf _ | AlignOf _ =>
      unfold lowerValue? at h; simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      cases h; exact CoversStep.refl st
  termination_by structural v
end

private theorem lowerPlace?_coversStep (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (p : PolyPlaceExpr) (st st' : MonoState) (mp : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (h : lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees = .ok (mp, st')) :
    CoversStep st st' := by
  unfold lowerPlace? at h; simp only [bind, Except.bind, pure, Except.pure] at h
  obtain ⟨⟨mp', pt', st''⟩, hl, h'⟩ := except_bind_ok h
  have h'' := except_pure_ok_eq h'; cases h''
  exact lowerPlaceCore?_coversStep T bundle env p st st'' mp' pt' promotedSubs noRetagLocals false localTrees hl

private theorem lowerStmt?_coversStep (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (stmt : PolyStatement) (st st' : MonoState) (ms : Statement)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (h : lowerStmt? T bundle env stmt st promotedSubs noRetagLocals localTrees = .ok (ms, st')) :
    CoversStep st st' := by
  cases stmt with
  | Assign dest src =>
    unfold lowerStmt? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mDest, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mSrc, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'
    exact CoversStep.trans
      (lowerPlace?_coversStep T bundle env dest st st1 mDest promotedSubs noRetagLocals localTrees hl1)
      (lowerValue?_coversStep T bundle env src st1 st2 mSrc promotedSubs noRetagLocals localTrees hl2)
  | PlaceMention p | Validate p _ | Deinit p =>
    unfold lowerStmt? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mP, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact lowerPlace?_coversStep T bundle env p st st1 mP promotedSubs noRetagLocals localTrees hl
  | SetDiscriminant dest _ _ =>
    unfold lowerStmt? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mDest, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact lowerPlace?_coversStep T bundle env dest st st1 mDest promotedSubs noRetagLocals localTrees hl
  | StorageLive _ | StorageDead _ =>
    unfold lowerStmt? at h; cases h; exact CoversStep.refl st

private theorem lowerArg?_coversStep (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (arg : PolyArgumentExpr) (st st' : MonoState) (ma : ArgumentExpr)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (h : lowerArg? T bundle env arg st promotedSubs noRetagLocals localTrees = .ok (ma, st')) :
    CoversStep st st' := by
  cases arg with
  | ByValue v =>
    unfold lowerArg? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mv, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact lowerValue?_coversStep T bundle env v st st1 mv promotedSubs noRetagLocals localTrees hl
  | InPlace p =>
    unfold lowerArg? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mp, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact lowerPlace?_coversStep T bundle env p st st1 mp promotedSubs noRetagLocals localTrees hl

private theorem lowerArgsAndRet?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
    (st st' : MonoState) (mArgs : List ArgumentExpr) (mRet : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (h : lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localTrees = .ok (mArgs, mRet, st')) :
    CoversStep st st' := by
  unfold lowerArgsAndRet? at h; simp only [bind, Except.bind, pure, Except.pure] at h
  obtain ⟨res, hfor, h⟩ := except_bind_ok h
  obtain ⟨⟨mR, st1⟩, hl, h⟩ := except_bind_ok h
  have h' := except_pure_ok_eq h
  cases h'
  have h1 : CoversStep st res.1 :=
    list_forIn_except_inv _ _ res _ (fun p => CoversStep st p.1) (CoversStep.refl st)
      (fun a _ p hp step hstep => by
        try dsimp only at hstep
        obtain ⟨⟨ma, nxtSt⟩, ha, hs⟩ := except_bind_ok hstep
        have hs' := except_pure_ok_eq hs; cases hs'
        exact CoversStep.trans hp (lowerArg?_coversStep T bundle env a p.1 nxtSt ma promotedSubs noRetagLocals localTrees ha))
      hfor
  exact CoversStep.trans h1 (lowerPlace?_coversStep T bundle env ret res.1 st1 mR promotedSubs noRetagLocals localTrees hl)

private theorem lowerResolvedCall?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (rc : ResolvedCallee) (cc : CallingConvention) (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt unwindOpt : Option BbName) (st st' : MonoState)
    (inStaticInit : Bool) (calleeCyclicArgs cyclicGids : List Nat) (cyclicGraph? : Option StaticDepGraph)
    (mt : Terminator)
    (h : lowerResolvedCall? T bundle rc cc mArgs0 mRet nextOpt unwindOpt st inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st')) :
    CoversStep st st' := by
  unfold lowerResolvedCall? at h
  cases rc with
  | noopDestruct =>
    dsimp only at h
    cases nextOpt <;> (cases h; exact CoversStep.refl st)
  | mono key =>
    dsimp only at h
    cases h; exact internInst_coversStep st _
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    dsimp only at h
    obtain ⟨⟨calleeName, byValRawRecvTy?, st1⟩, hd, h⟩ := except_bind_ok h
    split at h
    · have h' := except_pure_ok_eq h; cases h'
      exact internDynDispatchTrampoline?_coversStep T bundle tid dynTys dynConsts
        methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st1 calleeName byValRawRecvTy? hd
    · split at h
      · have h' := except_pure_ok_eq h; cases h'
        exact internDynDispatchTrampoline?_coversStep T bundle tid dynTys dynConsts
          methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st1 calleeName byValRawRecvTy? hd
      · cases h
  | builtinCopyClone isCloneFrom rSelf =>
    dsimp only at h; cases h
    exact internBuiltinCopyClone?_coversStep isCloneFrom rSelf st
  | staticGlobalGetter gid gTy =>
    dsimp only at h; cases h
    exact internStaticGlobalGetter?_coversStep gid gTy st
  | staticInitAddr gid =>
    dsimp only at h
    obtain ⟨⟨calleeName, st1⟩, hi, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact internStaticInitAddr?_coversStep T bundle gid inStaticInit st st1 calleeName hi

private theorem lowerTerm?_coversStep (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (term : PolyTerminator) (st st' : MonoState) (mt : Terminator)
    (promotedSubs : List (Nat × GlobalName × Ty)) (inStaticInit : Bool)
    (noRetagLocals : Std.HashSet Nat) (cyclicGids : List Nat) {cyclicGraph?}
    (localTrees : List (Nat × PointeeOnlyTree))
    (h : lowerTerm? T bundle env term st promotedSubs inStaticInit noRetagLocals cyclicGids cyclicGraph? localTrees = .ok (mt, st')) :
    CoversStep st st' := by
  cases term with
  | Goto _ | Return | Unreachable | StopUnwind _ | ResumeUnwind =>
    unfold lowerTerm? at h; cases h; exact CoversStep.refl st
  | Drop _ _ _ _ _ _ _ _ =>
    unfold lowerTerm? at h; cases h
  | Switch val _ _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact lowerValue?_coversStep T bundle env val st st1 mVal promotedSubs noRetagLocals localTrees hl
  | Intrinsic _ args ret _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mArgs, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'
    exact CoversStep.trans
      (lowerValueList?_coversStep T bundle env args st st1 mArgs promotedSubs noRetagLocals localTrees hl1)
      (lowerPlace?_coversStep T bundle env ret st1 st2 mRet promotedSubs noRetagLocals localTrees hl2)
  | Call callee cc args ret nextOpt unwindOpt =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rc, _, h⟩ := except_bind_ok h
    cases rc with
    | noopDestruct =>
      dsimp only at h
      cases nextOpt <;> (cases h; exact CoversStep.refl st)
    | mono key =>
      dsimp only at h
      obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      exact CoversStep.trans
        (lowerArgsAndRet?_coversStep T bundle env args ret st st1 mArgs0 mRet promotedSubs noRetagLocals localTrees hl)
        (lowerResolvedCall?_coversStep T bundle (.mono key) cc mArgs0 mRet _ _ st1 st' _ _ _ _ mt h)
    | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
      dsimp only at h
      obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      exact CoversStep.trans
        (lowerArgsAndRet?_coversStep T bundle env args ret st st1 mArgs0 mRet promotedSubs noRetagLocals localTrees hl)
        (lowerResolvedCall?_coversStep T bundle
          (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
            dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)
          cc mArgs0 mRet _ _ st1 st' _ _ _ _ mt h)
    | builtinCopyClone isCloneFrom rSelf =>
      dsimp only at h
      obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      exact CoversStep.trans
        (lowerArgsAndRet?_coversStep T bundle env args ret st st1 mArgs0 mRet promotedSubs noRetagLocals localTrees hl)
        (lowerResolvedCall?_coversStep T bundle (.builtinCopyClone isCloneFrom rSelf) cc mArgs0 mRet _ _ st1 st' _ _ _ _ mt h)
    | staticGlobalGetter gid gTy =>
      dsimp only at h
      obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      exact CoversStep.trans
        (lowerArgsAndRet?_coversStep T bundle env args ret st st1 mArgs0 mRet promotedSubs noRetagLocals localTrees hl)
        (lowerResolvedCall?_coversStep T bundle (.staticGlobalGetter gid gTy) cc mArgs0 mRet _ _ st1 st' _ _ _ _ mt h)
    | staticInitAddr gid =>
      dsimp only at h
      obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      exact CoversStep.trans
        (lowerArgsAndRet?_coversStep T bundle env args ret st st1 mArgs0 mRet promotedSubs noRetagLocals localTrees hl)
        (lowerResolvedCall?_coversStep T bundle (.staticInitAddr gid) cc mArgs0 mRet _ _ st1 st' _ _ _ _ mt h)
  | CallIndirect fnVal _ args ret _ _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mFnVal, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mArgs, mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'
    exact CoversStep.trans
      (lowerValue?_coversStep T bundle env fnVal st st1 mFnVal promotedSubs noRetagLocals localTrees hl1)
      (lowerArgsAndRet?_coversStep T bundle env args ret st1 st2 mArgs mRet promotedSubs noRetagLocals localTrees hl2)
  | StartUnwind payload _ =>
    unfold lowerTerm? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨⟨mPay, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h
    cases h'; exact lowerValue?_coversStep T bundle env payload st st1 mPay promotedSubs noRetagLocals localTrees hl

private theorem instantiateSpecialOp?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (st st' : MonoState) (fn : Function)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    CoversStep st st' := by
  unfold instantiateSpecialOp? at h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  obtain ⟨argTys, _, h⟩ := except_bind_ok h
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none =>
    simp only [hret] at h
    cases h
  | some retTy =>
    simp only [hret] at h
    by_cases hisv : (sop == "is_val_statically_known") = true
    · simp only [hisv, ↓reduceIte, pure, Except.pure] at h
      cases h
      exact addWarning_coversStep st _
    · simp only [hisv, Bool.false_eq_true, ↓reduceIte] at h
      try dsimp only at h
      by_cases hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true
      · simp only [hnd, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw,
          MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases hta : key.env.tyArgs.head? with
        | none => simp only [hta] at h; cases h
        | some tyArg =>
          simp only [hta] at h
          split at h
          · split at h
            · cases h; exact CoversStep.refl st
            · split at h
              · split at h <;> (cases h; try exact CoversStep.refl st)
              · cases h
          · split at h <;> (cases h; try exact CoversStep.refl st)
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        all_goals
          simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
            MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          repeat' (first
            | (cases h; done)
            | (have hst := (congrArg Prod.snd (Except.ok.inj h)).symm
               dsimp only at hst
               rw [hst]
               repeat' (first
                 | exact CoversStep.refl st
                 | refine addWarning_coversStep_step _ ?_
                 | split)
               done)
            | (split at h <;> try (cases h; done)))

private theorem ensureConstInitCache?_coversStep (T : Type) [Target T]
    (pfun : PolyFunction) (key : MonoKey) (retTy : Ty) (st st' : MonoState)
    (retBufName flagName lockName : GlobalName)
    (h : ensureConstInitCache? T pfun key retTy st = .ok (retBufName, flagName, lockName, st')) :
    CoversStep st st' := by
  unfold ensureConstInitCache? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  have hfinish : ∀ {sz : Size} {al : Align},
      (match (ensureStaticInitLock st).2.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) with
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
        })) = .ok (retBufName, flagName, lockName, st') →
      CoversStep st st' := by
    intro sz al h0
    have hlock := ensureStaticInitLock_coversStep st
    split at h0
    · cases h0; exact hlock
    · cases h0
      refine CoversStep.trans hlock {
        CoversStep.refl (ensureStaticInitLock st).2 with
        nextProm_le := by dsimp only; omega
        prom_mem := fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
        new_prom := fun n hlo hhi => by
          dsimp only at hhi
          by_cases hn : n = (ensureStaticInitLock st).2.nextPromotedGlobalId
          · subst hn; exact ⟨_, List.mem_cons_self ..⟩
          · have hn1 : n = (ensureStaticInitLock st).2.nextPromotedGlobalId + 1 := by omega
            subst hn1; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      }
  split at h
  · split at h
    · split at h
      · cases h
      · exact hfinish h
    · exact hfinish h
  · exact hfinish h

private theorem list_foldl_coversStep {α : Type} (xs : List α)
    (f : MonoState → α → MonoState) (hf : ∀ s a, CoversStep s (f s a)) (init : MonoState) :
    CoversStep init (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact CoversStep.refl init
  | cons x xs ih => exact CoversStep.trans (hf init x) (ih (f init x))

private theorem list_foldl_coversStep_step {α : Type} (xs : List α)
    (f : MonoState → α → MonoState) (hf : ∀ s a, CoversStep s (f s a))
    {s0 init : MonoState} (h1 : CoversStep s0 init) :
    CoversStep s0 (xs.foldl f init) :=
  CoversStep.trans h1 (list_foldl_coversStep xs f hf init)

local macro "prove_poly_fn_locals_coversStep" st:term "," resLocals:term "," hforLocals:ident : tactic => `(tactic| (
  exact list_forIn_except_inv _ _ $resLocals _
    (fun p => CoversStep $st p.2.2)
    (CoversStep.refl $st)
    (fun x _hx p hp step hstep => by
      try dsimp only at hstep
      obtain ⟨mTy, _, hstep⟩ := except_bind_ok hstep
      split at hstep <;> ·
        cases hstep
        dsimp only
        suffices hstep' : CoversStep p.2.2 _ from CoversStep.trans hp hstep'
        generalize (8 : Nat) = fuel
        generalize x.snd = pid
        generalize p.2.2 = s0
        revert pid s0
        induction fuel with
        | zero =>
          intro pid s0
          conv => rhs; whnf
          exact CoversStep.refl s0
        | succ fuel' ih =>
          intro pid s0
          conv => rhs; whnf
          split
          · exact CoversStep.refl s0
          · split
            all_goals try exact CoversStep.refl s0
            all_goals try exact ih _ s0
            · rename_i pt alloc? _
              have h1 := ih pt s0
              cases alloc? with
              | none => exact h1
              | some a => exact CoversStep.trans h1 (ih a _)
            · rename_i declId tArgs _ _ _
              refine list_foldl_coversStep_step tArgs _ (fun s t => ih t s) ?_
              split
              · split
                · exact addWarning_coversStep s0 _
                · exact CoversStep.refl s0
              · exact CoversStep.refl s0)
    $hforLocals))

private theorem coversStep_dp_loop {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × Ty)} {noRetagLocals : Std.HashSet Nat}
    {localTrees : List (Nat × PointeeOnlyTree)}
    {dps : List PolyPlaceExpr} {st st0 : MonoState} {stmts0 : List Statement}
    {resDp : MonoState × List Statement}
    (hbase : CoversStep st st0)
    (hforDp : forIn dps (st0, stmts0) (fun dp __s => do
      let __x ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      pure (ForInStep.yield (__x.2, __s.2 ++ [Statement.PlaceMention __x.1]))) = .ok resDp) :
    CoversStep st resDp.1 :=
  list_forIn_except_inv dps (st0, stmts0) resDp _ (fun q => CoversStep st q.1) hbase
    (fun dp _ q hq step hs => by
      obtain ⟨⟨mDp, stD⟩, hlp, hs'⟩ := except_bind_ok hs
      have hs'' := except_pure_ok_eq hs'; cases hs''
      exact CoversStep.trans hq (lowerPlace?_coversStep T bundle env dp q.1 stD mDp promotedSubs noRetagLocals localTrees hlp))
    hforDp

local macro "poly_fn_blk_loop_coversStep" T:term "," bundle:term "," pfun:term "," key:term "," _localsMap:term "," localTrees:term "," st:term "," hcur0:term : tactic => `(tactic| (
  intro h
  obtain ⟨resOuter, hforOuter, hret⟩ := except_bind_ok h
  have hloop : CoversStep $st resOuter.2.1 :=
    list_forIn_except_inv ($pfun).blocks _ resOuter _
      (fun b => CoversStep $st b.2.1) $hcur0
      (fun x _ b hb step hstep => by
        obtain ⟨resIn, hforIn, hterm⟩ := except_bind_ok hstep
        have hIn : CoversStep $st resIn.1 :=
          list_forIn_except_inv x.2.statements (b.2.1, []) resIn _
            (fun q => CoversStep $st q.1) hb
            (fun _ _ q hq sstep hsstep => by
              rcases ite_except_elim hsstep with hs | hs
              · obtain ⟨_, _, hs⟩ := except_bind_ok hs
                obtain ⟨resDp, hforDp, hs⟩ := except_bind_ok hs
                have hdp : CoversStep $st resDp.1 := coversStep_dp_loop hq hforDp
                split at hs
                · obtain ⟨mPt, _, hs⟩ := except_bind_ok hs
                  split at hs
                  · obtain ⟨⟨mDest, st1⟩, hlp1, hs⟩ := except_bind_ok hs
                    split at hs
                    · rcases ite_except_elim hs with hs | hs
                      · obtain ⟨⟨mPlace, st2⟩, hlp2, hs⟩ := except_bind_ok hs
                        have hs' := except_pure_ok_eq hs; cases hs'
                        exact CoversStep.trans (CoversStep.trans hdp
                          (lowerPlace?_coversStep $T $bundle ($key).env _ resDp.1 st1 mDest _ _ $localTrees hlp1))
                          (lowerPlace?_coversStep $T $bundle ($key).env _ st1 st2 mPlace _ _ $localTrees hlp2)
                      · obtain ⟨⟨ms, st'⟩, hls, hs⟩ := except_bind_ok hs
                        cases hs
                        exact CoversStep.trans hdp (lowerStmt?_coversStep $T $bundle ($key).env _ resDp.1 st' ms _ _ $localTrees hls)
                    · obtain ⟨⟨ms, st'⟩, hls, hs⟩ := except_bind_ok hs
                      cases hs
                      exact CoversStep.trans hdp (lowerStmt?_coversStep $T $bundle ($key).env _ resDp.1 st' ms _ _ $localTrees hls)
                  · obtain ⟨⟨mDest, st1⟩, hlp, hs⟩ := except_bind_ok hs
                    split at hs <;> ·
                      have hs' := except_pure_ok_eq hs; cases hs'
                      exact CoversStep.trans hdp (lowerPlace?_coversStep $T $bundle ($key).env _ resDp.1 st1 mDest _ _ $localTrees hlp)
                · obtain ⟨⟨ms, st1⟩, hls, hs⟩ := except_bind_ok hs
                  cases hs
                  exact CoversStep.trans hdp (lowerStmt?_coversStep $T $bundle ($key).env _ resDp.1 st1 ms _ _ $localTrees hls)
              · cases hs; exact hq)
            hforIn
        cases hxt : x.2.terminator with
        | Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads =>
          rw [hxt] at hterm; try dsimp only at hterm
          obtain ⟨rc, _, hterm⟩ := except_bind_ok hterm
          obtain ⟨needsDrop, _, hterm⟩ := except_bind_ok hterm
          rcases ite_except_elim hterm with hdropNoop | hdrop
          · obtain ⟨_, _, hdn1⟩ := except_bind_ok hdropNoop
            obtain ⟨resDp, hforDp, hdn2⟩ := except_bind_ok hdn1
            obtain ⟨⟨mPlace, tree, st1⟩, hlp, hdn3⟩ := except_bind_ok hdn2
            have hfin := except_pure_ok_eq hdn3
            rw [← hfin]
            exact CoversStep.trans (coversStep_dp_loop hIn hforDp)
              (lowerPlaceCore?_coversStep $T $bundle ($key).env place resDp.1 st1 mPlace tree _ _ true $localTrees hlp)
          · cases hpa : packAlign? with
            | none =>
              rw [hpa] at hdrop; try dsimp only at hdrop
              obtain ⟨needStage, hns, hdrop⟩ := except_bind_ok hdrop
              have hns' := except_pure_ok_eq hns; cases hns'
              rw [ite_eq_right (by decide)] at hdrop
              obtain ⟨_, _, hdrop⟩ := except_bind_ok hdrop
              obtain ⟨resDp, hforDp, hdrop⟩ := except_bind_ok hdrop
              obtain ⟨mk, _, hdrop⟩ := except_bind_ok hdrop
              obtain ⟨⟨mPlace, tree, st1⟩, hlp, hdrop⟩ := except_bind_ok hdrop
              split at hdrop <;>
                (obtain ⟨uwBb?, _, hd1⟩ := except_bind_ok hdrop
                 obtain ⟨⟨dropTerm, st2⟩, hlrc, hd2⟩ := except_bind_ok hd1
                 obtain ⟨mTerm, _, hd3⟩ := except_bind_ok hd2
                 have hfin := except_pure_ok_eq hd3
                 rw [← hfin]
                 exact CoversStep.trans (CoversStep.trans (coversStep_dp_loop hIn hforDp)
                   (lowerPlaceCore?_coversStep $T $bundle ($key).env place resDp.1 st1 mPlace tree _ _ true $localTrees hlp))
                   (lowerResolvedCall?_coversStep $T $bundle rc .Rust _ _ _ uwBb? st1 st2 _ _ _ _ dropTerm hlrc))
            | some packN =>
              rw [hpa] at hdrop; try dsimp only at hdrop
              obtain ⟨r, _, hdrop⟩ := except_bind_ok hdrop
              cases hrl : r.pointee.layout with
              | Slice _ | TraitObject _ | Tuple _ _ =>
                rw [hrl] at hdrop; (conv at hdrop => lhs; whnf); cases hdrop
              | Sized _ al =>
                rw [hrl] at hdrop; try dsimp only at hdrop
                obtain ⟨needStage, hns, hdrop⟩ := except_bind_ok hdrop
                cases hns
                rcases ite_except_elim hdrop with hdropStage | hdropNoStage
                · obtain ⟨mTy, _, hdropStage⟩ := except_bind_ok hdropStage
                  cases hml : mTy.layout? $T with
                  | none => rw [hml] at hdropStage; (conv at hdropStage => lhs; whnf); cases hdropStage
                  | some lay =>
                    cases lay with
                    | Slice _ | TraitObject _ | Tuple _ _ =>
                      rw [hml] at hdropStage; (conv at hdropStage => lhs; whnf); cases hdropStage
                    | Sized _ _ =>
                      rw [hml] at hdropStage; try dsimp only at hdropStage
                      cases hpsub : packedSub? with
                      | none =>
                        rw [hpsub] at hdropStage; try dsimp only at hdropStage
                        obtain ⟨_, _, hdropStage⟩ := except_bind_ok hdropStage
                        obtain ⟨resDp, hforDp, hdropStage⟩ := except_bind_ok hdropStage
                        obtain ⟨⟨mPlace, st1⟩, hlp, hdropStage⟩ := except_bind_ok hdropStage
                        obtain ⟨_, _, hdropStage⟩ := except_bind_ok hdropStage
                        split at hdropStage <;>
                          (obtain ⟨uwBb?, _, hs1⟩ := except_bind_ok hdropStage
                           obtain ⟨⟨dropTerm, st2⟩, hlrc, hs2⟩ := except_bind_ok hs1
                           obtain ⟨mTerm, _, hs3⟩ := except_bind_ok hs2
                           have hfin := except_pure_ok_eq hs3
                           rw [← hfin]
                           exact CoversStep.trans (CoversStep.trans (coversStep_dp_loop hIn hforDp)
                             (lowerPlace?_coversStep $T $bundle ($key).env place resDp.1 st1 mPlace _ _ $localTrees hlp))
                             (lowerResolvedCall?_coversStep $T $bundle rc .Rust _ _ _ uwBb? st1 st2 _ _ _ _ dropTerm hlrc))
                      | some psub3 =>
                        rcases psub3 with ⟨base, fromIdx, count⟩
                        rw [hpsub] at hdropStage; try dsimp only at hdropStage
                        obtain ⟨_, _, hdropStage⟩ := except_bind_ok hdropStage
                        obtain ⟨resDp, hforDp, hdropStage⟩ := except_bind_ok hdropStage
                        obtain ⟨⟨mBase, st1⟩, hlp, hdropStage⟩ := except_bind_ok hdropStage
                        obtain ⟨_, _, hdropStage⟩ := except_bind_ok hdropStage
                        split at hdropStage <;>
                          (obtain ⟨uwBb?, _, hs1⟩ := except_bind_ok hdropStage
                           obtain ⟨⟨dropTerm, st2⟩, hlrc, hs2⟩ := except_bind_ok hs1
                           obtain ⟨mTerm, _, hs3⟩ := except_bind_ok hs2
                           have hfin := except_pure_ok_eq hs3
                           rw [← hfin]
                           exact CoversStep.trans (CoversStep.trans (coversStep_dp_loop hIn hforDp)
                             (lowerPlace?_coversStep $T $bundle ($key).env base resDp.1 st1 mBase _ _ $localTrees hlp))
                             (lowerResolvedCall?_coversStep $T $bundle rc .Rust _ _ _ uwBb? st1 st2 _ _ _ _ dropTerm hlrc))
                · obtain ⟨_, _, hdropNoStage⟩ := except_bind_ok hdropNoStage
                  obtain ⟨resDp, hforDp, hdropNoStage⟩ := except_bind_ok hdropNoStage
                  obtain ⟨mk, _, hdropNoStage⟩ := except_bind_ok hdropNoStage
                  obtain ⟨⟨mPlace, tree, st1⟩, hlp, hdropNoStage⟩ := except_bind_ok hdropNoStage
                  split at hdropNoStage <;>
                    (obtain ⟨uwBb?, _, hn1⟩ := except_bind_ok hdropNoStage
                     obtain ⟨⟨dropTerm, st2⟩, hlrc, hn2⟩ := except_bind_ok hn1
                     obtain ⟨mTerm, _, hn3⟩ := except_bind_ok hn2
                     have hfin := except_pure_ok_eq hn3
                     rw [← hfin]
                     exact CoversStep.trans (CoversStep.trans (coversStep_dp_loop hIn hforDp)
                       (lowerPlaceCore?_coversStep $T $bundle ($key).env place resDp.1 st1 mPlace tree _ _ true $localTrees hlp))
                       (lowerResolvedCall?_coversStep $T $bundle rc .Rust _ _ _ uwBb? st1 st2 _ _ _ _ dropTerm hlrc))
        | Call callee cc args ret nextOpt unwindOpt =>
          rw [hxt] at hterm; try dsimp only at hterm
          obtain ⟨rc, _, hterm⟩ := except_bind_ok hterm
          split at hterm
          · split at hterm
            · obtain ⟨_, _, hterm⟩ := except_bind_ok hterm
              obtain ⟨resDp, hforDp, hterm⟩ := except_bind_ok hterm
              obtain ⟨⟨mP, tree, st1⟩, hlp, hterm⟩ := except_bind_ok hterm
              obtain ⟨_, _, hterm⟩ := except_bind_ok hterm
              obtain ⟨resRetDp, hforRetDp, hterm⟩ := except_bind_ok hterm
              obtain ⟨⟨mRet, stR⟩, hlpR, hterm⟩ := except_bind_ok hterm
              have hSt1 := CoversStep.trans (coversStep_dp_loop hIn hforDp)
                (lowerPlaceCore?_coversStep $T $bundle ($key).env _ resDp.1 st1 mP tree _ _ true $localTrees hlp)
              have hStR := CoversStep.trans (coversStep_dp_loop hSt1 hforRetDp)
                (lowerPlace?_coversStep $T $bundle ($key).env _ resRetDp.1 stR mRet _ _ $localTrees hlpR)
              split at hterm <;> ·
                try dsimp only [pure, Except.pure, bind, Except.bind] at hterm
                have hfin := except_pure_ok_eq hterm; rw [← hfin]; exact hStR
            · obtain ⟨_, _, hterm⟩ := except_bind_ok hterm
              obtain ⟨resRetDp, hforRetDp, hterm⟩ := except_bind_ok hterm
              obtain ⟨⟨mRet, stR⟩, hlpR, hterm⟩ := except_bind_ok hterm
              have hStR := CoversStep.trans (coversStep_dp_loop hIn hforRetDp)
                (lowerPlace?_coversStep $T $bundle ($key).env _ resRetDp.1 stR mRet _ _ $localTrees hlpR)
              split at hterm <;> ·
                try dsimp only [pure, Except.pure, bind, Except.bind] at hterm
                have hfin := except_pure_ok_eq hterm; rw [← hfin]; exact hStR
          · obtain ⟨_, _, hterm⟩ := except_bind_ok hterm
            obtain ⟨resDp, hforDp, hterm⟩ := except_bind_ok hterm
            obtain ⟨⟨mt, st''⟩, hlt, hterm⟩ := except_bind_ok hterm
            have hfin := except_pure_ok_eq hterm; cases hfin
            exact CoversStep.trans (coversStep_dp_loop hIn hforDp)
              (lowerTerm?_coversStep $T $bundle ($key).env _ resDp.1 st'' mt _ _ _ _ $localTrees hlt)
        | Goto _ | Switch _ _ _ | Unreachable | Intrinsic _ _ _ _ | CallIndirect _ _ _ _ _ _ | Return | StartUnwind _ _ | StopUnwind _ | ResumeUnwind =>
          rw [hxt] at hterm; try dsimp only at hterm
          obtain ⟨_, _, hterm⟩ := except_bind_ok hterm
          obtain ⟨resDp, hforDp, hterm⟩ := except_bind_ok hterm
          obtain ⟨⟨mt, st''⟩, hlt, hterm⟩ := except_bind_ok hterm
          have hfin := except_pure_ok_eq hterm; cases hfin
          exact CoversStep.trans (coversStep_dp_loop hIn hforDp)
            (lowerTerm?_coversStep $T $bundle ($key).env _ resDp.1 st'' mt _ _ _ _ $localTrees hlt))
      hforOuter
  cases hck : (($pfun).constInitKind == .ConstOrPromoted)
  · rw [ite_eq_right (Bool.eq_false_iff.mp hck)] at hret
    have hret' := except_pure_ok_eq hret
    exact Eq.mp (congrArg (CoversStep $st) (congrArg Prod.snd hret')) hloop
  · rw [ite_eq_left hck] at hret
    (conv at hret => lhs; whnf)
    cases hget : resOuter.1.get ⟨mkName ($pfun).ret⟩ with
    | none =>
      rw [hget] at hret; (conv at hret => lhs; whnf); cases hret
    | some retTy =>
      rw [hget] at hret; (conv at hret => lhs; whnf)
      obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hc, hfin⟩ := except_bind_ok hret
      have hfin' := except_pure_ok_eq hfin
      exact Eq.mp (congrArg (CoversStep $st) (congrArg Prod.snd hfin'))
        (CoversStep.trans hloop
          (ensureConstInitCache?_coversStep $T $pfun $key _ resOuter.2.1 cur1 retBufName flagName lockName hc))))

local macro "poly_fn_taint_body_coversStep" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," localTrees:term "," st:term "," hcur0:term : tactic => `(tactic| (
  intro h
  cases hCyc : (!($key).cyclicGids.isEmpty || !($key).cyclicNoRetagArgs.isEmpty) with
  | true =>
    rw [hCyc] at h
    (conv at h => lhs; whnf)
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨resLoc, _, h⟩ := except_bind_ok h
    cases hlc : resLoc.2 with
    | false =>
      rw [hlc] at h; (conv at h => lhs; whnf); cases h
    | true =>
      rw [hlc] at h
      try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
      cases hne : resLoc.1.isEmpty with
      | false =>
        rw [hne, Bool.not_false, ite_eq_left rfl] at h
        try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
        revert h
        poly_fn_blk_loop_coversStep $T, $bundle, $pfun, $key, $localsMap, $localTrees, $st, addWarning_coversStep_step _ $hcur0
      | true =>
        rw [hne, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
        try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
        revert h
        poly_fn_blk_loop_coversStep $T, $bundle, $pfun, $key, $localsMap, $localTrees, $st, $hcur0
  | false =>
    rw [hCyc] at h
    try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
    rw [ite_eq_right Bool.false_ne_true] at h
    try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
    revert h
    poly_fn_blk_loop_coversStep $T, $bundle, $pfun, $key, $localsMap, $localTrees, $st, $hcur0))

private theorem ite_bind_elim_single {α β : Type} {c : Bool}
    {eTrue eFalse : Except String α} {k : α → Except String β} {res : β}
    (h : (if (c = true) then (do let cg ← eTrue; k cg) else (do let cg ← eFalse; k cg)) = .ok res) :
    ∃ cg, k cg = .ok res := by
  cases c
  · rw [ite_eq_right (by decide)] at h
    obtain ⟨cg, _, hk⟩ := except_bind_ok h; exact ⟨cg, hk⟩
  · rw [ite_eq_left (by decide)] at h
    obtain ⟨cg, _, hk⟩ := except_bind_ok h; exact ⟨cg, hk⟩

local macro "poly_fn_taint_and_blk_loop_coversStep" T:term "," bundle:term "," pfun:term "," key:term "," localsMap:term "," localTrees:term "," st:term "," hcur0:term : tactic => `(tactic| (
  intro h
  try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
  obtain ⟨cyclicGraph?, h⟩ := ite_bind_elim_single h
  try dsimp +zetaHave (config := { iota := false, proj := false }) only at h
  revert h
  poly_fn_taint_body_coversStep $T, $bundle, $pfun, $key, $localsMap, $localTrees, $st, $hcur0))

private theorem instantiatePolyFunction?_const_outer_coversStep (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    CoversStep st st' := by
  unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; try dsimp (config := { zeta := false }) only at h
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  have hloc : CoversStep st resLocals.2.2 := by
    prove_poly_fn_locals_coversStep st, resLocals, hforLocals
  try dsimp (config := { zeta := false }) only at h
  simp only [houter, ↓reduceIte] at h
  cases hget : resLocals.fst.get ⟨mkName pfun.ret⟩
  · rw [hget] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  · rw [hget] at h; try dsimp (config := { zeta := false }) only at h
    obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hc, h⟩ := except_bind_ok h
    obtain ⟨graph, _, h⟩ := except_bind_ok h
    obtain ⟨orderedAll, _, h⟩ := except_bind_ok h
    obtain ⟨resPre, hforPre, h⟩ := except_bind_ok h
    obtain ⟨resPost, hforPost, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hs1 := ensureConstInitCache?_coversStep T pfun key _ resLocals.2.2 cur1 retBufName flagName lockName hc
    have hPre : CoversStep cur1 resPre.1 :=
      list_forIn_except_inv _ (cur1, []) resPre _ (fun p => CoversStep cur1 p.1) (CoversStep.refl cur1)
        (fun x _ p hp step hstep => by
          try simp only [bind, Except.bind, pure, Except.pure] at hstep
          split at hstep <;> try (cases hstep; done)
          rename_i resEntry hEntry
          cases hstep
          refine CoversStep.trans hp ?_
          revert hEntry; close_static_init_entry_coversStep p.1)
        hforPre
    have hPost : CoversStep resPre.1 resPost.1 :=
      list_forIn_except_inv _ (resPre.1, []) resPost _ (fun p => CoversStep resPre.1 p.1) (CoversStep.refl resPre.1)
        (fun x _ p hp step hstep => by
          try simp only [bind, Except.bind, pure, Except.pure] at hstep
          split at hstep <;> try (cases hstep; done)
          rename_i resEntry hEntry
          cases hstep
          refine CoversStep.trans hp ?_
          revert hEntry; close_static_init_entry_coversStep p.1)
        hforPost
    exact CoversStep.trans hloc (CoversStep.trans hs1
      (CoversStep.trans hPre (CoversStep.trans hPost (internInst_coversStep resPost.1 _))))

private theorem instantiatePolyFunction?_none_body_coversStep (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = false)
    (hprom : (pfun.constInitKind != .None) = false)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    CoversStep st st' := by
  unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; try dsimp (config := { zeta := false }) only at h
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  have hloc : CoversStep st resLocals.2.2 := by
    prove_poly_fn_locals_coversStep st, resLocals, hforLocals
  try dsimp (config := { zeta := false }) only at h
  rw [ite_eq_right (Bool.eq_false_iff.mp houter)] at h
  rw [ite_eq_right (Bool.eq_false_iff.mp hprom)] at h
  try dsimp (config := { zeta := false }) only at h
  revert h
  poly_fn_taint_and_blk_loop_coversStep T, bundle, pfun, key, resLocals.fst, resLocals.2.1, st, hloc

private theorem instantiatePolyFunction?_prom_body_coversStep (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = false)
    (hprom : (pfun.constInitKind != .None) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    CoversStep st st' := by
  unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; try dsimp (config := { zeta := false }) only at h
  obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
  have hloc : CoversStep st resLocals.2.2 := by
    prove_poly_fn_locals_coversStep st, resLocals, hforLocals
  try dsimp (config := { zeta := false }) only at h
  rw [ite_eq_right (Bool.eq_false_iff.mp houter)] at h
  rw [ite_eq_left hprom] at h
  try dsimp (config := { zeta := false }) only at h
  obtain ⟨resProm, hforProm, h⟩ := except_bind_ok h
  have hcurProm : CoversStep st resProm.1 :=
    list_forIn_except_inv pfun.promotedLocals (resLocals.2.2, []) resProm _
      (fun b => CoversStep st b.1)
      hloc
      (fun x _ b hb step hstep => by
        try dsimp only at hstep
        obtain ⟨rPt, _, hstep⟩ := except_bind_ok hstep
        try dsimp only at hstep
        cases hlay : rPt.ty.layout? T
        · rw [hlay] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
        · rw [hlay] at hstep; try dsimp only at hstep
          cases (‹LayoutStrategy›) <;>
            (try (simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep; done))
          have hstep' := except_pure_ok_eq hstep; cases hstep'
          let bufName : GlobalName := ⟨mkName b.1.nextPromotedGlobalId⟩
          let bufG : Global := { bytes := List.replicate (‹Size›).bytes.toNat none, relocations := [], align := ‹Align› }
          have hstepCov : CoversStep b.1 { b.1 with
              nextPromotedGlobalId := b.1.nextPromotedGlobalId + 1
              promotedGlobals := (bufName, bufG) :: b.1.promotedGlobals } := {
            CoversStep.refl b.1 with
            nextProm_le := Nat.le_succ _
            prom_mem := fun _ hp => List.mem_cons_of_mem _ hp
            new_prom := fun n hlo hhi => by
              dsimp only at hhi
              have hn : n = b.1.nextPromotedGlobalId := by omega
              subst hn
              exact ⟨bufG, List.mem_cons_self ..⟩
          }
          exact CoversStep.trans hb hstepCov)
      hforProm
  revert h
  poly_fn_taint_and_blk_loop_coversStep T, bundle, pfun, key, resLocals.fst, resLocals.2.1, st, hcurProm

private theorem instantiatePolyFunction?_coversStep (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (st st' : MonoState) (fn : Function)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    CoversStep st st' := by
  cases hsp : pfun.specialOp? with
  | some sop =>
    unfold instantiatePolyFunction? at h; try dsimp (config := { zeta := false }) only at h
    replace h := ite_error_bind_elim h
    rw [hsp] at h; try dsimp (config := { zeta := false }) only at h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨resLocals, hforLocals, h⟩ := except_bind_ok h
    have hloc : CoversStep st resLocals.2.2 := by
      prove_poly_fn_locals_coversStep st, resLocals, hforLocals
    try dsimp only at h
    exact CoversStep.trans hloc (instantiateSpecialOp?_coversStep T bundle pfun key resLocals.fst sop resLocals.2.2 st' fn h)
  | none =>
    cases houter : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) with
    | true => exact instantiatePolyFunction?_const_outer_coversStep T bundle pfun key st st' fn hsp houter h
    | false =>
      cases hprom : (pfun.constInitKind != .None) with
      | false => exact instantiatePolyFunction?_none_body_coversStep T bundle pfun key st st' fn hsp houter hprom h
      | true => exact instantiatePolyFunction?_prom_body_coversStep T bundle pfun key st st' fn hsp houter hprom h

private theorem instantiateFunction?_coversStep (T : Type) [Target T] (bundle : PolyBundle)
    (key : MonoKey) (st st' : MonoState) (fn : Function)
    (h : instantiateFunction? T bundle key st = .ok (fn, st')) :
    CoversStep st st' := by
  unfold instantiateFunction? at h
  obtain ⟨pfun, _, h⟩ := except_bind_ok h
  exact instantiatePolyFunction?_coversStep T bundle pfun key st st' fn h

private structure CoversIds (basePromId : Nat) (st : MonoState) : Prop where
  fn_cover   : ∀ n < st.nextFnId,
    (∃ p ∈ st.worklist, p.2 = ⟨mkName n⟩) ∨ (st.functions.get ⟨mkName n⟩).isSome = true
  vt_cover   : ∀ n < st.nextVTableId,
    (st.vtables.get ⟨mkName n⟩).isSome = true
  prom_cover : ∀ n, basePromId ≤ n → n < st.nextPromotedGlobalId →
    ∃ g, (⟨mkName n⟩, g) ∈ st.promotedGlobals

private theorem coversIds_worklist_step {T : Type} [Target T] {bundle : PolyBundle}
    {basePromId : Nat} {st stNext : MonoState} {key : MonoKey} {fname : FnName}
    {rest : List (MonoKey × FnName)} {fn : Function} {st' : MonoState}
    (hcov : CoversIds basePromId st)
    (hwl : st.worklist = (key, fname) :: rest)
    (hinst : instantiateFunction? T bundle key { st with worklist := rest } = .ok (fn, st'))
    (hstNext : stNext = { st' with functions := (st'.functions.insert fname fn).2 }) :
    CoversIds basePromId stNext := by
  subst hstNext
  have hstep := instantiateFunction?_coversStep T bundle key { st with worklist := rest } st' fn hinst
  refine ⟨fun n hn => ?_, fun v hv => ?_, fun n hlo hhi => ?_⟩
  · by_cases hlt : n < st.nextFnId
    · rcases hcov.fn_cover n hlt with ⟨p, hp, heq⟩ | hfn
      · rw [hwl] at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · right; dsimp only at heq; rw [← heq]; exact specMap_get_insert_self_isSome st'.functions (key, fname).2 fn
        · left; exact ⟨p, hstep.wl_ext p hrest, heq⟩
      · right
        exact specMap_get_insert_isSome_of_isSome _ _ _ _ (hstep.funs_some _ hfn)
    · have hle : ({ st with worklist := rest } : MonoState).nextFnId ≤ n := Nat.le_of_not_lt hlt
      rcases hstep.new_fn n hle hn with ⟨p, hp, heq⟩ | hfn
      · exact Or.inl ⟨p, hp, heq⟩
      · exact Or.inr (specMap_get_insert_isSome_of_isSome _ _ _ _ hfn)
  · by_cases hlt : v < st.nextVTableId
    · exact hstep.vts_some _ (hcov.vt_cover v hlt)
    · exact hstep.new_vt v (Nat.le_of_not_lt hlt) hv
  · by_cases hlt : n < st.nextPromotedGlobalId
    · rcases hcov.prom_cover n hlo hlt with ⟨g, hg⟩
      exact ⟨g, hstep.prom_mem _ hg⟩
    · have hle : ({ st with worklist := rest } : MonoState).nextPromotedGlobalId ≤ n := Nat.le_of_not_lt hlt
      exact hstep.new_prom n hle hhi

private theorem nextFnId_lt_of_coversIds {basePromId : Nat} {stFinal : MonoState}
    {progFns : SpecMap FnName Function} {startName : FnName} {startFn : Function}
    (hcov : CoversIds basePromId stFinal) (hwl : stFinal.worklist = [])
    (hprog : progFns = (stFinal.functions.insert startName startFn).2)
    (hfit : progFns.entries.length < UInt32.size) :
    stFinal.nextFnId < UInt32.size := by
  refine Nat.lt_of_not_le fun hge' => ?_
  let keys : List FnName := (List.range UInt32.size).map (fun n => (⟨mkName n⟩ : FnName))
  have hnodup : keys.Nodup := by
    apply list_nodup_map_inj_on _ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    exact mkName_inj ha hb (congrArg FnName.raw hab)
  have hsub : ∀ k ∈ keys, k ∈ progFns.entries.map Prod.fst := by
    intro k hk
    simp only [keys, List.mem_map, List.mem_range] at hk
    rcases hk with ⟨n, hn, rfl⟩
    have hn' : n < stFinal.nextFnId := Nat.lt_of_lt_of_le hn hge'
    have hsome : (stFinal.functions.get ⟨mkName n⟩).isSome = true := by
      rcases hcov.fn_cover n hn' with ⟨p, hp, _⟩ | hs
      · rw [hwl] at hp; cases hp
      · exact hs
    have hpsome : (progFns.get ⟨mkName n⟩).isSome = true := by
      rw [hprog]; exact specMap_get_insert_isSome_of_isSome _ _ _ _ hsome
    cases hget : progFns.get ⟨mkName n⟩ with
    | none => rw [hget] at hpsome; cases hpsome
    | some fn => exact List.mem_map_of_mem (f := Prod.fst) (specMap_get_mem_entries progFns ⟨mkName n⟩ fn hget)
  have hlen := list_nodup_subset_length hnodup hsub
  simp only [keys, List.length_map, List.length_range] at hlen
  have hmaplen : (progFns.entries.map Prod.fst).length = progFns.entries.length := List.length_map ..
  omega

private theorem nextVtId_lt_of_coversIds {basePromId : Nat} {stFinal : MonoState}
    (hcov : CoversIds basePromId stFinal) (hfit : stFinal.vtables.entries.length < UInt32.size) :
    stFinal.nextVTableId < UInt32.size := by
  refine Nat.lt_of_not_le fun hge' => ?_
  let keys : List VTableName := (List.range UInt32.size).map (fun n => (⟨mkName n⟩ : VTableName))
  have hnodup : keys.Nodup := by
    apply list_nodup_map_inj_on _ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    exact mkName_inj ha hb (congrArg VTableName.raw hab)
  have hsub : ∀ k ∈ keys, k ∈ stFinal.vtables.entries.map Prod.fst := by
    intro k hk
    simp only [keys, List.mem_map, List.mem_range] at hk
    rcases hk with ⟨n, hn, rfl⟩
    have hsome := hcov.vt_cover n (Nat.lt_of_lt_of_le hn hge')
    cases hget : stFinal.vtables.get ⟨mkName n⟩ with
    | none => rw [hget] at hsome; cases hsome
    | some vt => exact List.mem_map_of_mem (f := Prod.fst) (specMap_get_mem_entries stFinal.vtables ⟨mkName n⟩ vt hget)
  have hlen := list_nodup_subset_length hnodup hsub
  simp only [keys, List.length_map, List.length_range] at hlen
  have hmaplen : (stFinal.vtables.entries.map Prod.fst).length = stFinal.vtables.entries.length := List.length_map ..
  omega

private theorem nextPromId_lt_of_coversIds {basePromId : Nat} {stFinal : MonoState}
    {progGlobals : SpecMap GlobalName Global}
    (hcov : CoversIds basePromId stFinal)
    (hprom_in_prog : ∀ p ∈ stFinal.promotedGlobals, (progGlobals.get p.1).isSome = true)
    (hfit : basePromId + progGlobals.entries.length < UInt32.size) :
    stFinal.nextPromotedGlobalId < UInt32.size := by
  refine Nat.lt_of_not_le fun hge' => ?_
  let k : Nat := progGlobals.entries.length + 1
  let keys : List GlobalName := (List.range' basePromId k).map (fun n => (⟨mkName n⟩ : GlobalName))
  have hnodup : keys.Nodup := by
    apply list_nodup_map_inj_on _ List.nodup_range'
    intro a ha b hb hab
    rw [List.mem_range'_1] at ha hb
    have ha' : a < UInt32.size := by omega
    have hb' : b < UInt32.size := by omega
    exact mkName_inj ha' hb' (congrArg GlobalName.raw hab)
  have hsub : ∀ g ∈ keys, g ∈ progGlobals.entries.map Prod.fst := by
    intro g hg
    simp only [keys, List.mem_map, List.mem_range'_1] at hg
    rcases hg with ⟨n, ⟨hlo, hhi⟩, rfl⟩
    have hn_lt : n < stFinal.nextPromotedGlobalId := by omega
    obtain ⟨mg0, hmem⟩ := hcov.prom_cover n hlo hn_lt
    have hsome := hprom_in_prog (⟨mkName n⟩, mg0) hmem
    cases hget : progGlobals.get ⟨mkName n⟩ with
    | none => rw [hget] at hsome; cases hsome
    | some mg => exact List.mem_map_of_mem (f := Prod.fst) (specMap_get_mem_entries progGlobals ⟨mkName n⟩ mg hget)
  have hlen := list_nodup_subset_length hnodup hsub
  simp only [keys, List.length_map, List.length_range'] at hlen
  have hmaplen : (progGlobals.entries.map Prod.fst).length = progGlobals.entries.length := List.length_map ..
  omega

end CounterCoverage

/-! ## Section 3: `PolyBundle.IdsWf`, `MonoBundleSoundSpec`, and `MonoBundleSound` -/

section BundleAndProgramSpecs

/-- Identifier well-formedness for a `PolyBundle`: local/basic-block IDs per function
    and global declaration IDs are unique and fit in `UInt32`. -/
structure PolyBundle.IdsWf (bundle : PolyBundle) : Prop where
  locals_nodup  : ∀ pf ∈ bundle.functions.toList, (pf.locals.map Prod.fst).Nodup
  locals_lt     : ∀ pf ∈ bundle.functions.toList, ∀ p ∈ pf.locals, p.1 < UInt32.size
  blocks_nodup  : ∀ pf ∈ bundle.functions.toList, (pf.blocks.map Prod.fst).Nodup
  blocks_lt     : ∀ pf ∈ bundle.functions.toList, ∀ p ∈ pf.blocks, p.1 < UInt32.size
  globals_lt    : ∀ g ∈ bundle.globals.toList, g.id < UInt32.size
  globals_nodup : (bundle.globals.toList.map (·.id)).Nodup
  localIds_fit  : BundleLocalIdsFit bundle := by unfold BundleLocalIdsFit; decide

theorem PolyBundle.IdsWf.withFreshClosures {bundle : PolyBundle} (h : PolyBundle.IdsWf bundle) :
    PolyBundle.IdsWf bundle.withFreshClosures where
  locals_nodup := h.locals_nodup
  locals_lt := h.locals_lt
  blocks_nodup := h.blocks_nodup
  blocks_lt := h.blocks_lt
  globals_lt := h.globals_lt
  globals_nodup := h.globals_nodup
  localIds_fit := h.localIds_fit

/-- Soundness certificate structure for a monomorphized `(bundle, prog)` pair
    with explicit `(tbl, mainId, mainName)` witnesses so downstream Wave 3/4 modules
    can project fields directly. -/
structure MonoBundleSoundSpec (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (mainId : Nat) (mainName : FnName) : Prop where
  hstart            : bundle.startFn = some mainId
  hmain_assigned    : tbl.fnOfKey { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } = some mainName
  hstart_fn         : prog.functions.get prog.start = some (makeStartFunction mainName)
  hfns_defined      : MonoTables.FnsDefined prog tbl
  hfun_inst         : ∀ key fname,
    key.inStaticInit = false → key.cyclicGids = [] → key.cyclicNoRetagArgs = [] →
    EnvNoCycleStubs key.env → EnvDynKeysNorm key.env →
    tbl.fnOfKey key = some fname →
    ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      FunInstFull T bundle prog tbl pf key.env fn
  hfun_inst_raw     : ∀ key fname,
    EnvNoCycleStubs key.env →
    EnvDynKeysNorm key.env →
    tbl.fnOfKey key = some fname →
    ∃ pf fn s0 s1,
      findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      MonoState.Wf T bundle s0 ∧
      PromGlobalsBounded (bundleBasePromId bundle) s0 ∧
      MonoState.Sub s0 s1 ∧
      MonoIdsFit s1 ∧
      MonoTables.Embedded s1 prog tbl ∧
      instantiatePolyFunction? T bundle pf key s0 = .ok (fn, s1)
  htraits           : prog.traits = buildTraitsMap bundle
  hglobals_used     : ∀ gid gName, tbl.globalOfId gid = some gName →
    ∃ g mg, g ∈ bundle.globals.toList ∧ g.id = gid ∧ gName = ⟨mkName gid⟩ ∧
      materializeGlobal? T bundle g true = .ok (some mg) ∧
      prog.globals.get gName = some mg
  hglobals_reloc_closed : ∀ gid gName g rel,
    tbl.globalOfId gid = some gName →
    g ∈ bundle.globals.toList →
    g.id = gid →
    rel ∈ g.relocations →
    tbl.globalOfId rel.globalId = some ⟨mkName rel.globalId⟩
  /-- Existence-only vtable certificate (`VTableCacheWf` / content correspondence deferred). -/
  hvtables_assigned : ∀ k vn, tbl.vtOfKey k = some vn → ∃ vt, prog.vtables.get vn = some vt
  /-- Existence-only synthesized vtable certificate (`VTableCacheWf` / content correspondence deferred). -/
  hvtables_synth    : ∀ implId env vn, tbl.synthVtOf implId env = some vn → ∃ vt, prog.vtables.get vn = some vt
  /-- Existence-only builtin sized vtable certificate (`VTableCacheWf` / content correspondence deferred). -/
  hvtables_builtin  : ∀ tid pi dRef? vn, tbl.builtinVtOf tid pi dRef? = some vn → ∃ vt, prog.vtables.get vn = some vt

/-- Existentially packaged bundle-level monomorphization soundness predicate (`Prop`). -/
def MonoBundleSound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) : Prop :=
  ∃ tbl mainId mainName, MonoBundleSoundSpec T bundle prog tbl mainId mainName

end BundleAndProgramSpecs

/-! ## Section 4: Worklist-Drain Soundness & Top-Level Theorems -/

section WorklistAndComplete

private def MonoWlEntryOk (T : Type) [Target T] (bundle : PolyBundle) (basePromId : Nat)
    (st : MonoState) (p : MonoKey × FnName) : Prop :=
  p ∈ st.worklist ∨
  ∃ pf fn st0 st1,
    findFun? bundle p.1.funId = .ok pf ∧
    st.functions.get p.2 = some fn ∧
    MonoState.Wf T bundle st0 ∧
    PromGlobalsBounded basePromId st0 ∧
    MonoState.Sub st0 st1 ∧
    MonoState.Sub st1 st ∧
    instantiatePolyFunction? T bundle pf p.1 st0 = .ok (fn, st1)

private structure LoopInv (T : Type) [Target T] (bundle : PolyBundle) (basePromId : Nat)
    (st : MonoState) : Prop where
  wf      : MonoState.Wf T bundle st
  prom_bd : PromGlobalsBounded basePromId st
  wl_ok   : ∀ p ∈ st.assigned, MonoWlEntryOk T bundle basePromId st p

private theorem init_loopInv (T : Type) [Target T] (bundle : PolyBundle) (mainId : Nat) :
    let mainKey : MonoKey := { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
    let mainName : FnName := ⟨mkName 0⟩
    let basePromId := 1 + bundle.globals.foldl (fun m g => max m g.id) 0
    let stInit : MonoState := {
      worklist := [(mainKey, mainName)]
      assigned := [(mainKey, mainName)]
      assignedByFun := ({} : Std.HashMap Nat (List (MonoKey × FnName))).insert mainKey.funId [(mainKey, mainName)]
      functions := SpecMap.empty
      nextFnId := 1
      nextPromotedGlobalId := basePromId
    }
    LoopInv T bundle basePromId stInit := by
  intro mainKey mainName basePromId stInit
  have hwf : MonoState.Wf T bundle stInit := {
    assigned_nodup := by simp [stInit]
    assigned_beq_pw := by simp [stInit]
    assigned_ids := fun p hp => by
      simp only [stInit, List.mem_singleton] at hp
      subst hp; exact ⟨0, Nat.zero_lt_one, rfl⟩
    assignedByFun_sub := fun fid p hp => by
      dsimp only [stInit] at hp
      rw [Std.HashMap.getD_insert] at hp
      split at hp
      · rename_i heq
        simp only [beq_iff_eq] at heq
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨List.mem_singleton.mpr rfl, heq⟩
      · simp at hp
    assignedByFun_compl := fun p hp => by
      simp only [stInit, List.mem_singleton] at hp
      subst hp
      dsimp only [stInit]
      rw [Std.HashMap.getD_insert]
      simp
    worklist_sub := fun p hp => hp
    worklist_nodup := by simp [stInit]
    worklist_notin_funs := fun _ _ => rfl
    funs_ids := fun _ _ h => by simp [stInit, SpecMap.empty, SpecMap.get] at h
    assigned_compl := fun p hp => Or.inl hp
    dropShims_nodup := List.nodup_nil
    dropShims_beq_pw := List.Pairwise.nil
    dropShims_funs := fun _ h => by cases h
    vtableMethodShims_nodup := List.nodup_nil
    vtableMethodShims_funs := fun _ h => by cases h
    superGetters_nodup := List.nodup_nil
    superGetters_funs := fun _ h => by cases h
    dynTramp_nodup := List.nodup_nil
    dynTramp_funs := fun _ h => by cases h
    staticGetters_nodup := List.nodup_nil
    staticGetters_funs := fun _ h => by cases h
    staticGetters_globals := fun _ h => by cases h
    staticInitAddrs_funs := fun _ h => by cases h
    staticInitAddrs_nodup := List.nodup_nil
    builtinCopyClones_funs := fun _ h => by cases h
    builtinCopyClones_beq_pw := List.Pairwise.nil
    constInitCaches_beq_pw := List.Pairwise.nil
    staticInitData_nodup := List.nodup_nil
    promoted_ids := fun _ h => by cases h
    promoted_nodup := List.nodup_nil
    staticInitLock_prom := fun _ h => by cases h
    staticInitData_prom := fun _ _ _ h => by cases h
    constInitCaches_prom := fun _ _ _ _ h => by cases h
    promoted_cache_disj := by simp [stInit]
    assigned_env_noCycle := fun p hp => by
      simp only [stInit, List.mem_singleton] at hp
      subst hp; exact EnvNoCycleStubs.empty
    assigned_env_norm := fun p hp => by
      simp only [stInit, List.mem_singleton] at hp
      subst hp; exact EnvDynKeysNorm.empty
    vtAssigned_nodup := List.nodup_nil
    vtAssigned_beq_pw := List.Pairwise.nil
    vtAssigned_ids := fun _ h => by cases h
    synthVt_nodup := List.nodup_nil
    synthVt_beq_pw := List.Pairwise.nil
    synthVt_ids := fun _ h => by cases h
    builtinVt_nodup := List.nodup_nil
    builtinVt_beq_pw := List.Pairwise.nil
    builtinVt_ids := fun _ h => by cases h
    vtables_ids := fun _ _ h => by simp [stInit, SpecMap.empty, SpecMap.get] at h
    pending_ids := fun _ h => by cases h
    vtAssigned_compl := fun _ h => by cases h
    synthVt_compl := fun _ h => by cases h
    builtinVt_compl := fun _ h => by cases h
  }
  exact ⟨hwf, ⟨Nat.le_refl _, fun _ h => by cases h⟩, fun p hp => Or.inl hp⟩

private theorem sub_insert_popped_fn {T : Type} [Target T] {bundle : PolyBundle}
    {st' stNext : MonoState} {hd : MonoKey × FnName}
    {fn : Function}
    (hwfWith : MonoState.Wf T bundle (withWlHead hd st'))
    (hstNext : stNext = { st' with functions := (st'.functions.insert hd.2 fn).2 }) :
    MonoState.Sub (withWlHead hd st') stNext := by
  subst hstNext
  have hnone : st'.functions.get hd.2 = none :=
    hwfWith.worklist_notin_funs hd (List.mem_cons_self ..)
  exact {
    MonoState.RawSub.refl (withWlHead hd st') with
    funs_ext := fun fnName fn0 h => by
      have hne : hd.2 ≠ fnName := fun heq => by
        dsimp only [withWlHead] at h
        rw [heq, h] at hnone; cases hnone
      dsimp only
      rw [specMap_get_insert_ne st'.functions hne fn]
      exact h
    vtables_ext := fun _ _ h => h
  }

private theorem wf_insert_popped_fn {T : Type} [Target T] {bundle : PolyBundle}
    {st st' stNext : MonoState}
    {hd : MonoKey × FnName} {fn : Function}
    (hsub : MonoState.Sub st (withWlHead hd st'))
    (hwfWith : MonoState.Wf T bundle (withWlHead hd st'))
    (hmem_hd : hd ∈ st.assigned)
    (hstNext : stNext = { st' with functions := (st'.functions.insert hd.2 fn).2 }) :
    MonoState.Wf T bundle stNext := by
  subst hstNext
  have hnone : st'.functions.get hd.2 = none :=
    hwfWith.worklist_notin_funs hd (List.mem_cons_self ..)
  have hnodup_wl := hwfWith.worklist_nodup
  simp only [List.map_cons, List.nodup_cons] at hnodup_wl
  have hhd_ass : hd ∈ (withWlHead hd st').assigned := by
    rcases hsub.assigned_ext with ⟨pref, hp⟩
    rw [hp]; exact List.mem_append.mpr (Or.inr hmem_hd)
  have hhd_id : ∃ n < st'.nextFnId, hd.2 = ⟨mkName n⟩ :=
    hwfWith.assigned_ids hd hhd_ass
  have fun_pres : ∀ fnName fn0, st'.functions.get fnName = some fn0 →
      (st'.functions.insert hd.2 fn).2.get fnName = some fn0 := by
    intro fnName fn0 h
    have hne : hd.2 ≠ fnName := fun heq => by rw [heq, h] at hnone; cases hnone
    rw [specMap_get_insert_ne st'.functions hne fn]
    exact h
  exact {
    assigned_nodup := hwfWith.assigned_nodup
    assigned_beq_pw := hwfWith.assigned_beq_pw
    assigned_ids := hwfWith.assigned_ids
    assignedByFun_sub := hwfWith.assignedByFun_sub
    assignedByFun_compl := hwfWith.assignedByFun_compl
    worklist_sub := fun p hp => hwfWith.worklist_sub p (List.mem_cons_of_mem _ hp)
    worklist_nodup := hnodup_wl.2
    worklist_notin_funs := fun p hp => by
      have hne : hd.2 ≠ p.2 := fun heq => hnodup_wl.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) hp)
      dsimp only
      rw [specMap_get_insert_ne st'.functions hne fn]
      exact hwfWith.worklist_notin_funs p (List.mem_cons_of_mem _ hp)
    funs_ids := fun fnName fn0 h => by
      by_cases heq : hd.2 = fnName
      · subst heq; exact hhd_id
      · rw [specMap_get_insert_ne st'.functions heq fn] at h
        exact hwfWith.funs_ids fnName fn0 h
    assigned_compl := fun p hp => by
      rcases hwfWith.assigned_compl p hp with hwl | ⟨fn0, hfn0⟩
      · rcases List.mem_cons.mp hwl with rfl | hrest
        · exact Or.inr ⟨fn, specMap_get_insert_self st'.functions p.2 fn⟩
        · exact Or.inl hrest
      · exact Or.inr ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    dropShims_nodup := hwfWith.dropShims_nodup
    dropShims_beq_pw := hwfWith.dropShims_beq_pw
    dropShims_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.dropShims_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    vtableMethodShims_nodup := hwfWith.vtableMethodShims_nodup
    vtableMethodShims_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.vtableMethodShims_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    superGetters_nodup := hwfWith.superGetters_nodup
    superGetters_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.superGetters_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    dynTramp_nodup := hwfWith.dynTramp_nodup
    dynTramp_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.dynTramp_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    staticGetters_nodup := hwfWith.staticGetters_nodup
    staticGetters_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.staticGetters_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    staticGetters_globals := hwfWith.staticGetters_globals
    staticInitAddrs_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.staticInitAddrs_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    staticInitAddrs_nodup := hwfWith.staticInitAddrs_nodup
    builtinCopyClones_funs := fun p hp =>
      let ⟨fn0, hfn0⟩ := hwfWith.builtinCopyClones_funs p hp
      ⟨fn0, fun_pres p.2 fn0 hfn0⟩
    builtinCopyClones_beq_pw := hwfWith.builtinCopyClones_beq_pw
    constInitCaches_beq_pw := hwfWith.constInitCaches_beq_pw
    staticInitData_nodup := hwfWith.staticInitData_nodup
    promoted_ids := hwfWith.promoted_ids
    promoted_nodup := hwfWith.promoted_nodup
    staticInitLock_prom := hwfWith.staticInitLock_prom
    staticInitData_prom := hwfWith.staticInitData_prom
    constInitCaches_prom := hwfWith.constInitCaches_prom
    promoted_cache_disj := hwfWith.promoted_cache_disj
    assigned_env_noCycle := hwfWith.assigned_env_noCycle
    assigned_env_norm := hwfWith.assigned_env_norm
    vtAssigned_nodup := hwfWith.vtAssigned_nodup
    vtAssigned_beq_pw := hwfWith.vtAssigned_beq_pw
    vtAssigned_ids := hwfWith.vtAssigned_ids
    synthVt_nodup := hwfWith.synthVt_nodup
    synthVt_beq_pw := hwfWith.synthVt_beq_pw
    synthVt_ids := hwfWith.synthVt_ids
    builtinVt_nodup := hwfWith.builtinVt_nodup
    builtinVt_beq_pw := hwfWith.builtinVt_beq_pw
    builtinVt_ids := hwfWith.builtinVt_ids
    vtables_ids := hwfWith.vtables_ids
    pending_ids := hwfWith.pending_ids
    vtAssigned_compl := hwfWith.vtAssigned_compl
    synthVt_compl := hwfWith.synthVt_compl
    builtinVt_compl := hwfWith.builtinVt_compl
  }

private theorem worklist_loop_step_inv {T : Type} [Target T] {bundle : PolyBundle}
    {basePromId : Nat} {st : MonoState} {step : ForInStep MonoState}
    (hOracle : OracleNoCycleStubs bundle)
    (hLocFit : BundleLocalIdsFit bundle)
    (hinv : LoopInv T bundle basePromId st)
    (hstep : (match st.worklist with
      | [] => pure (ForInStep.done st)
      | (key, fname) :: rest => do
        let st_pop := { st with worklist := rest }
        let (fn, st') ← instantiateFunction? T bundle key st_pop
        pure (ForInStep.yield { st' with functions := (st'.functions.insert fname fn).2 })) = .ok step) :
    match step with
    | .done b' => MonoState.RawSub st b' ∧ (MonoIdsFit b' → LoopInv T bundle basePromId b')
    | .yield b' => MonoState.RawSub st b' ∧ (MonoIdsFit b' → LoopInv T bundle basePromId b') := by
  have hsplit : st.worklist = [] ∨ ∃ key fname rest, st.worklist = (key, fname) :: rest := by
    cases st.worklist with
    | nil => exact Or.inl rfl
    | cons hd rest => exact Or.inr ⟨hd.1, hd.2, rest, rfl⟩
  rcases hsplit with hwl | ⟨key, fname, rest, hwl⟩
  · rw [hwl] at hstep
    have heq := except_pure_ok_eq hstep; cases heq
    exact ⟨MonoState.RawSub.refl st, fun _ => hinv⟩
  · rw [hwl] at hstep; dsimp only at hstep
    obtain ⟨⟨fn, st'⟩, hinst, hyield⟩ := except_bind_ok hstep
    have heq := except_pure_ok_eq hyield; cases heq
    let st_pop : MonoState := { st with worklist := rest }
    let stNext : MonoState := { st' with functions := (st'.functions.insert fname fn).2 }
    have hraw_pop : MonoState.RawSub st st_pop := { MonoState.RawSub.refl st with }
    have hraw_inst := instantiateFunction?_rawSub T bundle key st_pop st' fn hinst
    have hraw_ins : MonoState.RawSub st' stNext := { MonoState.RawSub.refl st' with }
    have hraw := MonoState.RawSub.trans hraw_pop (MonoState.RawSub.trans hraw_inst hraw_ins)
    refine ⟨hraw, fun hfitNext => ?_⟩
    have hfitWith : MonoIdsFit (withWlHead (key, fname) st') := {
      fn_lt := hfitNext.fn_lt
      vt_lt := hfitNext.vt_lt
      prom_lt := hfitNext.prom_lt
    }
    obtain ⟨hwStep, hwith⟩ := instantiateFunction?_worklist_step T bundle key st_pop st' fn (key, fname) hinst
    have hpop_eq : withWlHead (key, fname) st_pop = st := by
      cases st; simp only [withWlHead, st_pop] at hwl ⊢; simp [hwl]
    rw [hpop_eq] at hwith
    have hhd_mem : (key, fname) ∈ st.assigned :=
      hinv.wf.worklist_sub (key, fname) (by rw [hwl]; exact List.mem_cons_self ..)
    have hEnvCyc : EnvNoCycleStubs key.env := hinv.wf.assigned_env_noCycle (key, fname) hhd_mem
    have hEnvNorm : EnvDynKeysNorm key.env := hinv.wf.assigned_env_norm (key, fname) hhd_mem
    obtain ⟨hsub, hwfWith⟩ := instantiateFunction?_sub_wf T bundle key st (withWlHead (key, fname) st') fn
      hinv.wf hfitWith hOracle hEnvCyc hEnvNorm hwith hLocFit
    have hsubNext := sub_insert_popped_fn (st' := st') (stNext := stNext) (hd := (key, fname)) (fn := fn) hwfWith rfl
    have hsubFull := MonoState.Sub.trans hsub hsubNext
    have hwfNext := wf_insert_popped_fn (st' := st') (stNext := stNext) (hd := (key, fname)) (fn := fn) hsub hwfWith hhd_mem rfl
    have hpromNext := promGlobalsBounded_mono hinv.prom_bd hraw
    have hwlOk : ∀ p ∈ stNext.assigned, MonoWlEntryOk T bundle basePromId stNext p := by
      intro p hp
      rcases hwStep.ass_new p hp with hOld | hNewWl
      · rcases hinv.wl_ok p hOld with hOldWl | ⟨pf, fn0, s0, s1, hpf, hfn0, hs0wf, hsprom, hs01, hs1st, hpoly⟩
        · rw [hwl] at hOldWl
          rcases List.mem_cons.mp hOldWl with rfl | hRest
          · right
            have hinst' := hwith
            unfold instantiateFunction? at hinst'
            obtain ⟨pf, hpf, hpoly⟩ := except_bind_ok hinst'
            exact ⟨pf, fn, st, withWlHead (key, fname) st', hpf,
              specMap_get_insert_self st'.functions fname fn,
              hinv.wf, hinv.prom_bd, hsub, hsubNext, hpoly⟩
          · exact Or.inl (hwStep.wl_ext p hRest)
        · exact Or.inr ⟨pf, fn0, s0, s1, hpf, hsubFull.funs_ext p.2 fn0 hfn0,
            hs0wf, hsprom, hs01, MonoState.Sub.trans hs1st hsubFull, hpoly⟩
      · exact Or.inl hNewWl
    exact ⟨hwfNext, hpromNext, hwlOk⟩

private theorem globalMap_forIn_wf (bundle : PolyBundle) (globalMap : Std.HashMap Nat PolyGlobalDecl)
    (hRun : ForIn.forIn bundle.globals ({} : Std.HashMap Nat PolyGlobalDecl)
      (fun g m => (pure (ForInStep.yield (m.insert g.id g)) : Except String (ForInStep (Std.HashMap Nat PolyGlobalDecl)))) = .ok globalMap) :
    ∀ gid g, globalMap.get? gid = some g → g ∈ bundle.globals.toList ∧ g.id = gid := by
  exact array_forIn_except_inv bundle.globals {} globalMap _
    (fun m => ∀ gid g, m.get? gid = some g → g ∈ bundle.globals.toList ∧ g.id = gid)
    (fun gid g h => by simp at h)
    (fun g0 hg0 m hm step hstep => by
      have hs := except_pure_ok_eq hstep; cases hs
      intro gid g h
      simp only [Std.HashMap.get?_eq_getElem?] at h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        cases h
        exact ⟨hg0, heq⟩
      · exact hm gid g h)
    hRun

private theorem reachSet_used_loop (xs : List Nat) (init res : Std.HashSet Nat × List Nat × List Nat)
    (hinv : ∀ x, init.1.contains x = true → x ∈ init.2.1)
    (hRun : ForIn.forIn xs init (fun gid (s : Std.HashSet Nat × List Nat × List Nat) =>
      if !s.1.contains gid then (pure (ForInStep.yield (s.1.insert gid, gid :: s.2.1, gid :: s.2.2)) : Except String _)
      else pure (ForInStep.yield s)) = .ok res) :
    (∀ x, res.1.contains x = true → x ∈ res.2.1) ∧
    (∀ x, init.1.contains x = true → res.1.contains x = true) ∧
    (∀ x ∈ xs, res.1.contains x = true) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨hinv, (fun _ h => h), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    cases hc : init.1.contains hd with
    | false =>
      rw [hc] at hstep; simp only [Bool.not_false, ↓reduceIte] at hstep
      have hs := except_pure_ok_eq hstep; cases hs
      have hinv' : ∀ x, (init.1.insert hd).contains x = true → x ∈ hd :: init.2.1 := by
        intro x hx
        rw [Std.HashSet.contains_insert] at hx
        rcases Bool.or_eq_true_iff.mp hx with hbeq | hprev
        · rw [beq_iff_eq] at hbeq; exact hbeq ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hinv x hprev)
      have hres := ih (init.1.insert hd, hd :: init.2.1, hd :: init.2.2) hinv' hrest
      refine ⟨hres.1, (fun x hx => hres.2.1 x (by rw [Std.HashSet.contains_insert]; simp [hx])), (fun x hx => ?_)⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · apply hres.2.1
        rw [Std.HashSet.contains_insert]; simp
      · exact hres.2.2 x htl
    | true =>
      rw [hc] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have hs := except_pure_ok_eq hstep; cases hs
      have hres := ih init hinv hrest
      refine ⟨hres.1, hres.2.1, (fun x hx => ?_)⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hres.2.1 x hc
      · exact hres.2.2 x htl

private theorem reachGlobals_mono_loop3 (n : Nat) (globalMap : Std.HashMap Nat PolyGlobalDecl)
    (init res : Std.HashSet Nat × List Nat × List Nat)
    (hRun : ForIn.forIn [0:n] init (fun (_ : Nat) (s : Std.HashSet Nat × List Nat × List Nat) => (do
      match s.2.2 with
      | [] => return ForInStep.done s
      | gid :: rest =>
        let mut s' := (s.1, s.2.1, rest)
        if let some g := globalMap.get? gid then
          for r in g.relocations do
            if !s'.1.contains r.globalId then
              s' := (s'.1.insert r.globalId, r.globalId :: s'.2.1, r.globalId :: s'.2.2)
        return ForInStep.yield s' : Except String (ForInStep (Std.HashSet Nat × List Nat × List Nat)))) = .ok res) :
    ∀ x ∈ init.2.1, x ∈ res.2.1 := by
  intro x hx
  exact range_forIn_except_inv [0:n] init res _ (fun s => x ∈ s.2.1) hx
    (fun _ _ s hs step hstep => by
      dsimp only at hstep
      cases hq : s.2.2 with
      | nil =>
        rw [hq] at hstep; have hs' := except_pure_ok_eq hstep; cases hs'; exact hs
      | cons gid rest =>
        rw [hq] at hstep; dsimp only at hstep
        cases hgm : (globalMap.get? gid : Option PolyGlobalDecl) with
        | none =>
          rw [hgm] at hstep; dsimp only at hstep
          have hs' := except_pure_ok_eq hstep; cases hs'; exact hs
        | some g =>
          rw [hgm] at hstep; dsimp only at hstep
          obtain ⟨sFinal, hfor, hret⟩ := except_bind_ok hstep
          have hret' := except_pure_ok_eq hret; cases hret'
          exact list_forIn_except_inv g.relocations (s.1, s.2.1, rest) sFinal _
            (fun q => x ∈ q.2.1) hs
            (fun (r : PolyGlobalReloc) _ q hq' step2 hstep2 => by
              try dsimp only at hstep2
              split at hstep2
              · have hs' := except_pure_ok_eq hstep2; cases hs'; exact List.mem_cons_of_mem _ hq'
              · have hs' := except_pure_ok_eq hstep2; cases hs'; exact hq')
            hfor)
    hRun

private theorem list_nodup_map_eq_of_mem {α β : Type} {f : α → β} {l : List α}
    (hnodup : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact hnodup.1 (heq ▸ List.mem_map_of_mem (f := f) hb')
    · exfalso; exact hnodup.1 (heq.symm ▸ List.mem_map_of_mem (f := f) ha')
    · exact ih hnodup.2 ha' hb'

private theorem globalMap_forIn_mem_list (xs : List PolyGlobalDecl)
    (init res : Std.HashMap Nat PolyGlobalDecl)
    (hRun : ForIn.forIn xs init
      (fun g m => (pure (ForInStep.yield (m.insert g.id g)) : Except String (ForInStep (Std.HashMap Nat PolyGlobalDecl)))) = .ok res) :
    (∀ gid, (init.get? gid).isSome = true → (res.get? gid).isSome = true) ∧
    (∀ g ∈ xs, (res.get? g.id).isSome = true) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨(fun _ h => h), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    have hs := except_pure_ok_eq hstep; cases hs; dsimp only at hrest
    have hih := ih (init.insert hd.id hd) hrest
    constructor
    · intro gid hgid
      apply hih.1 gid
      simp only [Std.HashMap.get?_eq_getElem?] at hgid ⊢
      rw [Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact hgid
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | htl
      · apply hih.1 g.id
        simp only [Std.HashMap.get?_eq_getElem?]
        rw [Std.HashMap.getElem?_insert]
        simp
      · exact hih.2 g htl

private theorem globalMap_forIn_mem (bundle : PolyBundle) (globalMap : Std.HashMap Nat PolyGlobalDecl)
    (hRun : ForIn.forIn bundle.globals ({} : Std.HashMap Nat PolyGlobalDecl)
      (fun g m => (pure (ForInStep.yield (m.insert g.id g)) : Except String (ForInStep (Std.HashMap Nat PolyGlobalDecl)))) = .ok globalMap) :
    ∀ g ∈ bundle.globals.toList, (globalMap.get? g.id).isSome = true := by
  rw [← Array.forIn_toList] at hRun
  exact (globalMap_forIn_mem_list bundle.globals.toList {} globalMap hRun).2

private structure ReachBfsInv (globalMap : Std.HashMap Nat PolyGlobalDecl)
    (s : Std.HashSet Nat × List Nat × List Nat) : Prop where
  seen_to_reach : ∀ x, s.1.contains x = true → x ∈ s.2.1
  reach_to_seen : ∀ x ∈ s.2.1, s.1.contains x = true
  reach_nodup   : s.2.1.Nodup
  queue_le      : s.2.2.length ≤ s.2.1.length
  reloc_closed  : ∀ gid ∈ s.2.1, gid ∉ s.2.2 →
    ∀ g, globalMap.get? gid = some g →
    ∀ r ∈ g.relocations, s.1.contains r.globalId = true

private theorem reachSet_used_loop_bfs (xs : List Nat) (init res : Std.HashSet Nat × List Nat × List Nat)
    (h1 : ∀ x, init.1.contains x = true → x ∈ init.2.1)
    (h2 : ∀ x ∈ init.2.1, init.1.contains x = true)
    (h3 : init.2.1.Nodup)
    (h4 : init.2.2.length = init.2.1.length)
    (h5 : ∀ x ∈ init.2.1, x ∈ init.2.2)
    (hRun : ForIn.forIn xs init (fun gid (s : Std.HashSet Nat × List Nat × List Nat) =>
      if !s.1.contains gid then (pure (ForInStep.yield (s.1.insert gid, gid :: s.2.1, gid :: s.2.2)) : Except String _)
      else pure (ForInStep.yield s)) = .ok res) :
    (∀ x, res.1.contains x = true → x ∈ res.2.1) ∧
    (∀ x ∈ res.2.1, res.1.contains x = true) ∧
    res.2.1.Nodup ∧
    res.2.2.length = res.2.1.length ∧
    (∀ x ∈ res.2.1, x ∈ res.2.2) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨h1, h2, h3, h4, h5⟩
  | cons hd tl ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    cases hc : init.1.contains hd with
    | false =>
      rw [hc] at hstep; simp only [Bool.not_false, ↓reduceIte] at hstep
      have hs := except_pure_ok_eq hstep; cases hs
      have h1' : ∀ x, (init.1.insert hd).contains x = true → x ∈ hd :: init.2.1 := by
        intro x hx
        rw [Std.HashSet.contains_insert] at hx
        rcases Bool.or_eq_true_iff.mp hx with hbeq | hprev
        · rw [beq_iff_eq] at hbeq; exact hbeq ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h1 x hprev)
      have h2' : ∀ x ∈ hd :: init.2.1, (init.1.insert hd).contains x = true := by
        intro x hx
        rw [Std.HashSet.contains_insert]
        rcases List.mem_cons.mp hx with rfl | htl
        · simp
        · simp [h2 x htl]
      have h3' : (hd :: init.2.1).Nodup := by
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, h3⟩
        have ht := h2 hd hmem
        rw [hc] at ht; cases ht
      have h4' : (hd :: init.2.2).length = (hd :: init.2.1).length := by simp [h4]
      have h5' : ∀ x ∈ hd :: init.2.1, x ∈ hd :: init.2.2 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h5 x htl)
      exact ih (init.1.insert hd, hd :: init.2.1, hd :: init.2.2) h1' h2' h3' h4' h5' hrest
    | true =>
      rw [hc] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have hs := except_pure_ok_eq hstep; cases hs
      exact ih init h1 h2 h3 h4 h5 hrest

private theorem reachSet_reloc_loop (xs : List PolyGlobalReloc)
    (init res : Std.HashSet Nat × List Nat × List Nat)
    (h1 : ∀ x, init.1.contains x = true → x ∈ init.2.1)
    (h2 : ∀ x ∈ init.2.1, init.1.contains x = true)
    (h3 : init.2.1.Nodup)
    (h4 : init.2.2.length ≤ init.2.1.length)
    (hRun : ForIn.forIn xs init (fun (r : PolyGlobalReloc) (s : Std.HashSet Nat × List Nat × List Nat) =>
      if !s.1.contains r.globalId then
        (pure (ForInStep.yield (s.1.insert r.globalId, r.globalId :: s.2.1, r.globalId :: s.2.2)) : Except String _)
      else pure (ForInStep.yield s)) = .ok res) :
    (∀ x, res.1.contains x = true → x ∈ res.2.1) ∧
    (∀ x ∈ res.2.1, res.1.contains x = true) ∧
    res.2.1.Nodup ∧
    res.2.2.length ≤ res.2.1.length ∧
    res.2.1.length - res.2.2.length = init.2.1.length - init.2.2.length ∧
    (∀ x, init.1.contains x = true → res.1.contains x = true) ∧
    (∀ x ∈ init.2.2, x ∈ res.2.2) ∧
    (∀ x ∈ res.2.1, x ∉ res.2.2 → x ∈ init.2.1) ∧
    (∀ r ∈ xs, res.1.contains r.globalId = true) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨h1, h2, h3, h4, rfl, (fun _ h => h), (fun _ h => h), (fun _ hx _ => hx), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    cases hc : init.1.contains hd.globalId with
    | false =>
      rw [hc] at hstep; simp only [Bool.not_false, ↓reduceIte] at hstep
      have hs := except_pure_ok_eq hstep; cases hs
      let next := (init.1.insert hd.globalId, hd.globalId :: init.2.1, hd.globalId :: init.2.2)
      have h1' : ∀ x, next.1.contains x = true → x ∈ next.2.1 := by
        intro x hx
        dsimp only [next] at hx ⊢
        rw [Std.HashSet.contains_insert] at hx
        rcases Bool.or_eq_true_iff.mp hx with hbeq | hprev
        · rw [beq_iff_eq] at hbeq; exact hbeq ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h1 x hprev)
      have h2' : ∀ x ∈ next.2.1, next.1.contains x = true := by
        intro x hx
        dsimp only [next] at hx ⊢
        rw [Std.HashSet.contains_insert]
        rcases List.mem_cons.mp hx with rfl | htl
        · simp
        · simp [h2 x htl]
      have h3' : next.2.1.Nodup := by
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, h3⟩
        have ht := h2 hd.globalId hmem
        rw [hc] at ht; cases ht
      have h4' : next.2.2.length ≤ next.2.1.length := by
        dsimp only [next]; simp only [List.length_cons]; omega
      have hih := ih next h1' h2' h3' h4' hrest
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · have hdiff : next.2.1.length - next.2.2.length = init.2.1.length - init.2.2.length := by
          dsimp only [next]; simp only [List.length_cons]; omega
        omega
      · intro x hx
        apply hih.2.2.2.2.2.1 x
        dsimp only [next]; rw [Std.HashSet.contains_insert]; simp [hx]
      · intro x hx
        exact hih.2.2.2.2.2.2.1 x (List.mem_cons_of_mem _ hx)
      · intro x hx hnot
        have hx' := hih.2.2.2.2.2.2.2.1 x hx hnot
        rcases List.mem_cons.mp hx' with rfl | htl
        · exfalso; exact hnot (hih.2.2.2.2.2.2.1 _ (List.mem_cons_self ..))
        · exact htl
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · apply hih.2.2.2.2.2.1 r.globalId
          dsimp only [next]; rw [Std.HashSet.contains_insert]; simp
        · exact hih.2.2.2.2.2.2.2.2 r htl
    | true =>
      rw [hc] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have hs := except_pure_ok_eq hstep; cases hs
      have hih := ih init h1 h2 h3 h4 hrest
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | htl
      · exact hih.2.2.2.2.2.1 r.globalId hc
      · exact hih.2.2.2.2.2.2.2.2 r htl

private theorem list_forIn_except_inv_bfs {α : Type} (xs : List α)
    (init bFinal : Std.HashSet Nat × List Nat × List Nat)
    (f : α → Std.HashSet Nat × List Nat × List Nat → Except String (ForInStep (Std.HashSet Nat × List Nat × List Nat)))
    (P : Std.HashSet Nat × List Nat × List Nat → Prop)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∀ step, f a b = .ok step →
      match step with
      | .done b' => P b' ∧ b'.2.2 = []
      | .yield b' => P b' ∧ b.2.1.length - b.2.2.length + 1 ≤ b'.2.1.length - b'.2.2.length)
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    P bFinal ∧ (bFinal.2.2 = [] ∨ init.2.1.length - init.2.2.length + xs.length ≤ bFinal.2.1.length - bFinal.2.2.length) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨hInit, Or.inr (by simp)⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at hRun
    | ok step =>
      have hP := hStep x (List.mem_cons_self ..) init hInit step hf
      simp only [hf, bind, Except.bind] at hRun
      cases step with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hRun
        subst hRun
        exact ⟨hP.1, Or.inl hP.2⟩
      | yield b' =>
        have hih := ih b' hP.1 (fun a ha b hb s hs => hStep a (List.mem_cons_of_mem _ ha) b hb s hs) hRun
        refine ⟨hih.1, ?_⟩
        rcases hih.2 with hnil | hlen
        · exact Or.inl hnil
        · exact Or.inr (by simp only [List.length_cons]; omega)

private theorem reachGlobals_bfs_closed (n : Nat) (globalMap : Std.HashMap Nat PolyGlobalDecl)
    (init res : Std.HashSet Nat × List Nat × List Nat)
    (hInit : ReachBfsInv globalMap init)
    (hRun : ForIn.forIn [0:n] init (fun (_ : Nat) (s : Std.HashSet Nat × List Nat × List Nat) => (do
      match s.2.2 with
      | [] => return ForInStep.done s
      | gid :: rest =>
        let mut s' := (s.1, s.2.1, rest)
        if let some g := globalMap.get? gid then
          for r in g.relocations do
            if !s'.1.contains r.globalId then
              s' := (s'.1.insert r.globalId, r.globalId :: s'.2.1, r.globalId :: s'.2.2)
        return ForInStep.yield s' : Except String (ForInStep (Std.HashSet Nat × List Nat × List Nat)))) = .ok res) :
    ReachBfsInv globalMap res ∧ (res.2.2 = [] ∨ init.2.1.length - init.2.2.length + n ≤ res.2.1.length - res.2.2.length) := by
  have hRun' : (ForIn.forIn [0:n] init _ : Except String (Std.HashSet Nat × List Nat × List Nat)) = .ok res := hRun
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hRun'
  have hlen : (List.range' ([0:n] : Std.Legacy.Range).start ([0:n] : Std.Legacy.Range).size ([0:n] : Std.Legacy.Range).step).length = n := by
    simp [Std.Legacy.Range.size]
  rw [← hlen]
  refine list_forIn_except_inv_bfs _ init res _ (ReachBfsInv globalMap) hInit (fun _ _ s hs step hstep => ?_) hRun'
  dsimp only at hstep
  cases hq : s.2.2 with
  | nil =>
    rw [hq] at hstep; have hs' := except_pure_ok_eq hstep; cases hs'
    exact ⟨hs, hq⟩
  | cons gid rest =>
    rw [hq] at hstep; dsimp only at hstep
    have hq_le : rest.length ≤ s.2.1.length := by
      have := hs.queue_le; rw [hq] at this; simp only [List.length_cons] at this; omega
    have hdiff_pop : s.2.1.length - (gid :: rest).length + 1 ≤ s.2.1.length - rest.length := by
      have := hs.queue_le; rw [hq] at this; simp only [List.length_cons] at this ⊢; omega
    cases hgm : (globalMap.get? gid : Option PolyGlobalDecl) with
    | none =>
      rw [hgm] at hstep; dsimp only at hstep
      have hs' := except_pure_ok_eq hstep; cases hs'
      refine ⟨{
        seen_to_reach := hs.seen_to_reach
        reach_to_seen := hs.reach_to_seen
        reach_nodup := hs.reach_nodup
        queue_le := hq_le
        reloc_closed := fun x hx hnot g hgx r hr => by
          have hne : x ≠ gid := fun heq => by subst heq; rw [hgm] at hgx; cases hgx
          have hnot' : x ∉ s.2.2 := by
            rw [hq]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact hne rfl
            · exact hnot htl
          exact hs.reloc_closed x hx hnot' g hgx r hr
      }, hdiff_pop⟩
    | some g =>
      rw [hgm] at hstep; dsimp only at hstep
      obtain ⟨sFinal, hfor, hret⟩ := except_bind_ok hstep
      have hret' := except_pure_ok_eq hret; cases hret'
      have hrel := reachSet_reloc_loop g.relocations (s.1, s.2.1, rest) sFinal
        hs.seen_to_reach hs.reach_to_seen hs.reach_nodup hq_le hfor
      refine ⟨{
        seen_to_reach := hrel.1
        reach_to_seen := hrel.2.1
        reach_nodup := hrel.2.2.1
        queue_le := hrel.2.2.2.1
        reloc_closed := fun x hx hnot g' hgx r hr => by
          have hx_old : x ∈ s.2.1 := hrel.2.2.2.2.2.2.2.1 x hx hnot
          by_cases heq : x = gid
          · subst heq
            rw [hgm] at hgx; cases hgx
            exact hrel.2.2.2.2.2.2.2.2 r hr
          · have hnot_rest : x ∉ rest := fun hm => hnot (hrel.2.2.2.2.2.2.1 x hm)
            have hnot_s : x ∉ s.2.2 := by
              rw [hq]; intro hm
              rcases List.mem_cons.mp hm with rfl | htl
              · exact heq rfl
              · exact hnot_rest htl
            exact hrel.2.2.2.2.2.1 r.globalId (hs.reloc_closed x hx_old hnot_s g' hgx r hr)
      }, by dsimp only at hrel; omega⟩

private theorem globalsMap_forIn_get {T : Type} [Target T] (bundle : PolyBundle)
    (globalMap : Std.HashMap Nat PolyGlobalDecl)
    (hgm : ∀ gid g, globalMap.get? gid = some g → g ∈ bundle.globals.toList ∧ g.id = gid)
    (hids : PolyBundle.IdsWf bundle)
    (xs : List Nat) (init mFinal : SpecMap GlobalName Global)
    (hRun : ForIn.forIn xs init (fun gid globalsMap => do
      let some g := globalMap.get? gid
        | throw s!"missing global #{gid}"
      match ← materializeGlobal? T bundle g true with
      | some mg => pure (ForInStep.yield (globalsMap.insert ⟨mkName g.id⟩ mg).2)
      | none => throw s!"missing bytes for global `{g.name}` (#{g.id})") = .ok mFinal) :
    (∀ gid ∈ xs, ∃ g mg, globalMap.get? gid = some g ∧ g ∈ bundle.globals.toList ∧ g.id = gid ∧
      materializeGlobal? T bundle g true = .ok (some mg) ∧ mFinal.get ⟨mkName gid⟩ = some mg) ∧
    (∀ k v, init.get k = some v → (∀ gid ∈ xs, (⟨mkName gid⟩ : GlobalName) ≠ k) →
      mFinal.get k = some v) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨(fun _ h => by cases h), (fun _ _ h _ => h)⟩
  | cons hd tl ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    try dsimp only at hstep
    cases hget : globalMap.get? hd with
    | none => rw [hget] at hstep; cases hstep
    | some g0 =>
      rw [hget] at hstep; dsimp only at hstep
      obtain ⟨mgOpt, hmat, hstep2⟩ := except_bind_ok hstep
      cases mgOpt with
      | none => cases hstep2
      | some mg0 =>
        have hstep3 := except_pure_ok_eq hstep2
        cases hstep3
        obtain ⟨hg0_mem, hg0_id⟩ := hgm hd g0 hget
        have hih := ih (init.insert ⟨mkName g0.id⟩ mg0).2 hrest
        constructor
        · intro gid hmem
          rcases List.mem_cons.mp hmem with rfl | htl
          · by_cases hin : gid ∈ tl
            · exact hih.1 gid hin
            · refine ⟨g0, mg0, hget, hg0_mem, hg0_id, hmat, ?_⟩
              rw [← hg0_id]
              apply hih.2 ⟨mkName g0.id⟩ mg0 (specMap_get_insert_self init ⟨mkName g0.id⟩ mg0)
              intro gid2 hgid2 heq
              obtain ⟨g2, _, _, hg2_mem, hg2_id, _, _⟩ := hih.1 gid2 hgid2
              have hne : gid2 ≠ gid := fun heq2 => hin (heq2 ▸ hgid2)
              have hlt1 : gid < UInt32.size := hg0_id ▸ hids.globals_lt g0 hg0_mem
              have hlt2 : gid2 < UInt32.size := hg2_id ▸ hids.globals_lt g2 hg2_mem
              rw [hg0_id] at heq
              exact globalName_mkName_ne hlt2 hlt1 hne heq
          · exact hih.1 gid htl
        · intro k v hk hne
          apply hih.2 k v _ (fun gid hgid => hne gid (List.mem_cons_of_mem _ hgid))
          have hne0 : (⟨mkName g0.id⟩ : GlobalName) ≠ k := by
            rw [hg0_id]; exact hne hd (List.mem_cons_self ..)
          rw [specMap_get_insert_ne init hne0 mg0]
          exact hk

private theorem promGlobals_insert_pres (xs : List (GlobalName × Global))
    (init mFinal : SpecMap GlobalName Global) (k : GlobalName) (v : Global)
    (hk : init.get k = some v) (hne : ∀ p ∈ xs, p.1 ≠ k)
    (hRun : ForIn.forIn xs init (fun (p : GlobalName × Global) m =>
      (pure (ForInStep.yield (m.insert p.1 p.2).2) : Except String (ForInStep (SpecMap GlobalName Global)))) = .ok mFinal) :
    mFinal.get k = some v :=
  list_forIn_except_inv xs init mFinal _ (fun m => m.get k = some v) hk
    (fun p hp m hm step hstep => by
      have hs := except_pure_ok_eq hstep; cases hs; dsimp only
      rw [specMap_get_insert_ne m (hne p hp) p.2]
      exact hm)
    hRun

private theorem promGlobals_forIn_get (xs : List (GlobalName × Global))
    (hnodup : (xs.map Prod.fst).Nodup)
    (init mFinal : SpecMap GlobalName Global)
    (hRun : ForIn.forIn xs init (fun (p : GlobalName × Global) m =>
      (pure (ForInStep.yield (m.insert p.1 p.2).2) : Except String (ForInStep (SpecMap GlobalName Global)))) = .ok mFinal) :
    (∀ k v, init.get k = some v → (∀ p ∈ xs, p.1 ≠ k) → mFinal.get k = some v) ∧
    (∀ p ∈ xs, mFinal.get p.1 = some p.2) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨(fun _ _ h _ => h), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    have hs := except_pure_ok_eq hstep; cases hs; dsimp only at hrest
    have hih := ih hnodup.2 (init.insert hd.1 hd.2).2 hrest
    constructor
    · intro k v hk hne
      apply hih.1 k v _ (fun p hp => hne p (List.mem_cons_of_mem _ hp))
      rw [specMap_get_insert_ne init (hne hd (List.mem_cons_self ..)) hd.2]
      exact hk
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · refine hih.1 p.1 p.2 (specMap_get_insert_self init p.1 p.2) (fun q hq heq => ?_)
        exact hnodup.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hq)
      · exact hih.2 p htl

private theorem promGlobals_forIn_isSome (xs : List (GlobalName × Global))
    (init mFinal : SpecMap GlobalName Global)
    (hRun : ForIn.forIn xs init (fun (p : GlobalName × Global) m =>
      (pure (ForInStep.yield (m.insert p.1 p.2).2) : Except String (ForInStep (SpecMap GlobalName Global)))) = .ok mFinal) :
    (∀ k, (init.get k).isSome = true → (mFinal.get k).isSome = true) ∧
    (∀ p ∈ xs, (mFinal.get p.1).isSome = true) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨(fun _ h => h), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    have hs := except_pure_ok_eq hstep; cases hs; dsimp only at hrest
    have hih := ih (init.insert hd.1 hd.2).2 hrest
    constructor
    · intro k hk
      exact hih.1 k (specMap_get_insert_isSome_of_isSome init hd.1 k hd.2 hk)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hih.1 p.1 (specMap_get_insert_self_isSome init p.1 p.2)
      · exact hih.2 p htl

/-- `monomorphize?` always produces a `Program` whose `traits` field equals `buildTraitsMap bundle`. -/
theorem monomorphize?_traits_eq {T : Type} [Target T]
    {bundle : PolyBundle} {fuel : Nat} {prog : Program}
    (hmono : monomorphize? T bundle fuel = .ok prog) :
    prog.traits = buildTraitsMap bundle := by
  unfold monomorphize? at hmono
  obtain ⟨⟨prog', warns⟩, hmonoW, hret⟩ := except_bind_ok hmono
  have hret' := except_pure_ok_eq hret
  dsimp only at hret'
  rw [hret'] at hmonoW
  clear hmono hret hret' prog'
  have hmono := hmonoW; clear hmonoW
  unfold monomorphizeWithWarnings? at hmono
  extract_lets bFresh at hmono
  dsimp (config := { zeta := false }) only at hmono
  cases hstart : bFresh.startFn with
  | none => rw [hstart] at hmono; (conv at hmono => lhs; whnf); cases hmono
  | some mainId =>
    rw [hstart] at hmono; dsimp (config := { zeta := false }) only at hmono
    obtain ⟨mainPfun, _, hmono⟩ := except_bind_ok hmono
    repeat' (split at hmono <;> try ((conv at hmono => lhs; whnf); cases hmono; done))
    obtain ⟨stFinal, _, hmono⟩ := except_bind_ok hmono
    dsimp +zetaHave only at hmono
    cases hne : stFinal.worklist.isEmpty with
    | false =>
      rw [hne] at hmono
      (conv at hmono => lhs; whnf); cases hmono
    | true =>
      rw [hne] at hmono
      try dsimp (config := { zeta := false }) only at hmono
      repeat' (split at hmono <;> try ((conv at hmono => lhs; whnf); cases hmono; done))
      obtain ⟨_, _, hmono⟩ := except_bind_ok hmono
      obtain ⟨_, _, hmono⟩ := except_bind_ok hmono
      obtain ⟨_, _, hmono⟩ := except_bind_ok hmono
      obtain ⟨_, _, hmono⟩ := except_bind_ok hmono
      obtain ⟨_, _, hmono⟩ := except_bind_ok hmono
      obtain ⟨_, _, hmono⟩ := except_bind_ok hmono
      have hfst := congrArg Prod.fst (except_pure_ok_eq hmono)
      dsimp only at hfst
      rw [← hfst]; rfl

/-- Complete bundle-level soundness theorem for `monomorphize?`:
    under identifier well-formedness (`PolyBundle.IdsWf`), cycle-stub freedom
    (`OracleNoCycleStubs`), table-size fit in `UInt32`, and the fuel-free bound
    on output globals, any successful `monomorphize?` run yields
    `MonoBundleSound T bundle.withFreshClosures prog`. -/
theorem monomorphize?_sound_full {T : Type} [Target T]
    {bundle : PolyBundle} {fuel : Nat} {prog : Program}
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hids : PolyBundle.IdsWf bundle)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size) :
    MonoBundleSound T bundle.withFreshClosures prog := by
  have hidsFresh : PolyBundle.IdsWf bundle.withFreshClosures := hids.withFreshClosures
  have hOracleFresh : OracleNoCycleStubs bundle.withFreshClosures := hOracle
  have hglob_lt' : 1 + bundle.withFreshClosures.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size :=
    hglob_lt
  unfold monomorphize? at hmono
  obtain ⟨⟨prog', warns⟩, hmonoW, hret⟩ := except_bind_ok hmono
  have hret' := except_pure_ok_eq hret
  dsimp only at hret'
  rw [hret'] at hmonoW
  clear hmono hret hret' prog'
  have hmono := hmonoW; clear hmonoW
  unfold monomorphizeWithWarnings? at hmono
  extract_lets bFresh at hmono
  dsimp (config := { zeta := false }) only at hmono
  cases hstart : bFresh.startFn with
  | none => rw [hstart] at hmono; (conv at hmono => lhs; whnf); cases hmono
  | some mainId =>
    rw [hstart] at hmono; dsimp (config := { zeta := false }) only at hmono
    obtain ⟨mainPfun, _, hmono⟩ := except_bind_ok hmono
    repeat' (split at hmono <;> try ((conv at hmono => lhs; whnf); cases hmono; done))
    let mainKey : MonoKey := { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
    let mainName : FnName := ⟨mkName 0⟩
    let basePromId : Nat := 1 + bFresh.globals.foldl (fun m g => max m g.id) 0
    let stInit : MonoState := {
      worklist := [(mainKey, mainName)]
      assigned := [(mainKey, mainName)]
      assignedByFun := ({} : Std.HashMap Nat (List (MonoKey × FnName))).insert mainKey.funId [(mainKey, mainName)]
      functions := SpecMap.empty
      nextFnId := 1
      nextPromotedGlobalId := basePromId
    }
    let loopFn : Nat → MonoState → Except String (ForInStep MonoState) := fun _ st => do
      match st.worklist with
      | [] => return ForInStep.done st
      | (key, fname) :: rest =>
        let st := { st with worklist := rest }
        let (fn, st') ← instantiateFunction? T bFresh key st
        return ForInStep.yield { st' with functions := (st'.functions.insert fname fn).2 }
    obtain ⟨stFinal, hforWl, hmono⟩ := except_bind_ok hmono
    dsimp +zetaHave only at hmono
    cases hne : stFinal.worklist.isEmpty with
    | false =>
      rw [hne] at hmono
      (conv at hmono => lhs; whnf); cases hmono
    | true =>
      have hwlEmpty : stFinal.worklist = [] := List.isEmpty_iff.mp hne
      rw [hne] at hmono
      try dsimp (config := { zeta := false }) only at hmono
      repeat' (split at hmono <;> try ((conv at hmono => lhs; whnf); cases hmono; done))
      let startName : FnName := ⟨mkName stFinal.nextFnId⟩
      let startFn := makeStartFunction mainName
      let functions := (stFinal.functions.insert startName startFn).2
      obtain ⟨globalMap, hforGm, hmono⟩ := except_bind_ok hmono
      obtain ⟨reach0, hforR0, hmono⟩ := except_bind_ok hmono
      obtain ⟨reach1, hforR1, hmono⟩ := except_bind_ok hmono
      let reachGlobals : List Nat := reach1.2.1
      obtain ⟨globalsMap0, hforGlob, hmono⟩ := except_bind_ok hmono
      obtain ⟨globalsMap, hforProm, hmono⟩ := except_bind_ok hmono
      obtain ⟨stWarn, hforWarn, hmono⟩ := except_bind_ok hmono
      have hwarnVts : stWarn.vtables = stFinal.vtables :=
        list_forIn_except_inv stFinal.assigned.reverse stFinal stWarn _
          (fun s => s.vtables = stFinal.vtables) rfl
          (fun _ _ s hs step hstep => by
            try dsimp only at hstep
            split at hstep
            · split at hstep
              · have hs' := except_pure_ok_eq hstep; cases hs'; dsimp [addWarning]; split <;> exact hs
              · have hs' := except_pure_ok_eq hstep; cases hs'; exact hs
            · have hs' := except_pure_ok_eq hstep; cases hs'; exact hs)
          hforWarn
      have hprog := except_pure_ok_eq hmono
      have hprog' : ({
        functions := functions
        start := startName
        globals := globalsMap
        traits := buildTraitsMap bFresh
        vtables := stWarn.vtables
      } : Program) = prog := congrArg Prod.fst hprog
      clear hprog
      -- 1. Derive CoversIds basePromId stFinal and MonoIdsFit stFinal
      have hcovInit : CoversIds basePromId stInit :=
        ⟨fun n hn => Or.inl ⟨(mainKey, mainName), List.mem_cons_self .., by
          dsimp only [stInit] at hn
          have : n = 0 := by omega
          subst this; rfl⟩,
         fun _ hv => by simp [stInit] at hv,
         fun _ hlo hhi => by dsimp only [stInit] at hhi; omega⟩
      have hcovFinal : CoversIds basePromId stFinal :=
        range_forIn_except_inv [0:fuel] stInit stFinal loopFn (CoversIds basePromId) hcovInit
          (fun _ _ st hcov step hstep => by
            dsimp only [loopFn] at hstep
            cases hwl : st.worklist with
            | nil =>
              rw [hwl] at hstep; have h' := except_pure_ok_eq hstep; cases h'; exact hcov
            | cons hd rest =>
              rcases hd with ⟨key, fname⟩
              rw [hwl] at hstep; dsimp only at hstep
              obtain ⟨⟨fn, st'⟩, hinst, hs⟩ := except_bind_ok hstep
              have hs' := except_pure_ok_eq hs; cases hs'
              exact coversIds_worklist_step hcov hwl hinst rfl)
          hforWl
      have hprogFnsEq : prog.functions = functions := by rw [← hprog']
      have hprogVtsEq : prog.vtables = stFinal.vtables := by rw [← hprog']; exact hwarnVts
      have hprogGlobsEq : prog.globals = globalsMap := by rw [← hprog']
      have hprom_in_prog : ∀ p ∈ stFinal.promotedGlobals, (prog.globals.get p.1).isSome = true := by
        rw [hprogGlobsEq]
        exact (promGlobals_forIn_isSome stFinal.promotedGlobals globalsMap0 globalsMap hforProm).2
      have hfitFinal : MonoIdsFit stFinal := {
        fn_lt := nextFnId_lt_of_coversIds hcovFinal hwlEmpty hprogFnsEq hfn_lt
        vt_lt := nextVtId_lt_of_coversIds hcovFinal (hprogVtsEq ▸ hvt_lt)
        prom_lt := nextPromId_lt_of_coversIds hcovFinal hprom_in_prog (by simpa [basePromId] using hglob_lt')
      }
      -- 2. LoopInv & RawSub stInit stFinal
      have hrawMono : ∀ i ∈ [0:fuel], ∀ b step, loopFn i b = .ok step →
          match step with | .done b' => MonoState.RawSub b b' | .yield b' => MonoState.RawSub b b' := by
        intro i _ b step hstep
        dsimp only [loopFn] at hstep
        cases hwl : b.worklist with
        | nil =>
          rw [hwl] at hstep; have h' := except_pure_ok_eq hstep; cases h'; exact MonoState.RawSub.refl b
        | cons hd rest =>
          rcases hd with ⟨key, fname⟩
          rw [hwl] at hstep; dsimp only at hstep
          obtain ⟨⟨fn, st'⟩, hinst, hs⟩ := except_bind_ok hstep
          have hs' := except_pure_ok_eq hs; cases hs'
          have hrawPop : MonoState.RawSub b { b with worklist := rest } := { MonoState.RawSub.refl b with }
          have hrawInst := instantiateFunction?_rawSub T bFresh key { b with worklist := rest } st' fn hinst
          have hrawIns : MonoState.RawSub st' { st' with functions := (st'.functions.insert fname fn).2 } :=
            { MonoState.RawSub.refl st' with }
          exact MonoState.RawSub.trans hrawPop (MonoState.RawSub.trans hrawInst hrawIns)
      have hrawInitFinal : MonoState.RawSub stInit stFinal := by
        have hforWl' : ForIn.forIn [0:fuel] stInit loopFn = .ok stFinal := hforWl
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hforWl'
        exact list_forIn_except_rel _ stInit stFinal loopFn MonoState.RawSub
          MonoState.RawSub.refl (fun _ _ _ => MonoState.RawSub.trans)
          (fun i hi b step hstep => by
            have hr := hrawMono i (Std.Legacy.Range.mem_of_mem_range' hi) b step hstep
            cases step <;> exact hr) hforWl'
      have hinvFinal : LoopInv T bFresh basePromId stFinal :=
        range_forIn_except_inv_fit [0:fuel] stInit stFinal loopFn
          MonoState.RawSub MonoState.RawSub.refl (fun _ _ _ => MonoState.RawSub.trans)
          MonoIdsFit (fun _ _ hsub hfit => MonoIdsFit.of_rawSub hsub hfit)
          (LoopInv T bFresh basePromId) (init_loopInv T bFresh mainId)
          (fun i hi b step hstep => by
            have hr := hrawMono i hi b step hstep
            cases step <;> exact hr)
          (fun _ _ st hinv step hstep => by
            dsimp only [loopFn] at hstep
            cases step with
            | done b' => exact (worklist_loop_step_inv hOracleFresh hidsFresh.localIds_fit hinv hstep).2
            | yield b' => exact (worklist_loop_step_inv hOracleFresh hidsFresh.localIds_fit hinv hstep).2)
          hfitFinal hforWl
      -- 3. Post-loop properties
      have hfun_pres : ∀ fnName fn, stFinal.functions.get fnName = some fn →
          prog.functions.get fnName = some fn := by
        intro fnName fn hget
        obtain ⟨n, hn, rfl⟩ := hinvFinal.wf.funs_ids fnName fn hget
        have hne_fn : startName ≠ ⟨mkName n⟩ :=
          fnName_mkName_ne hfitFinal.fn_lt (Nat.lt_trans hn hfitFinal.fn_lt) (by omega)
        rw [hprogFnsEq]
        exact (specMap_get_insert_ne stFinal.functions hne_fn startFn).trans hget
      have hgm_wf := globalMap_forIn_wf bFresh globalMap hforGm
      have hgm_mem := globalMap_forIn_mem bFresh globalMap hforGm
      have hglob0 := globalsMap_forIn_get bFresh globalMap hgm_wf hidsFresh reachGlobals SpecMap.empty globalsMap0 hforGlob
      have hbfsReach : ReachBfsInv globalMap reach1 ∧ reach1.2.2 = [] := by
        have hr0_inv := reachSet_used_loop_bfs stFinal.usedGlobals ({}, [], []) reach0
          (fun _ h => by simp at h) (fun _ h => by cases h) List.nodup_nil rfl (fun _ h => by cases h) hforR0
        have hinit_inv : ReachBfsInv globalMap reach0 := {
          seen_to_reach := hr0_inv.1
          reach_to_seen := hr0_inv.2.1
          reach_nodup := hr0_inv.2.2.1
          queue_le := by omega
          reloc_closed := fun gid hmem hnot => absurd (hr0_inv.2.2.2.2 gid hmem) hnot
        }
        have hbfs := reachGlobals_bfs_closed (bFresh.globals.size + stFinal.usedGlobals.length + 1)
          globalMap reach0 reach1 hinit_inv hforR1
        refine ⟨hbfs.1, ?_⟩
        rcases hbfs.2 with hnil | hge
        · exact hnil
        · exfalso
          have hsub_gids : ∀ x ∈ reachGlobals, x ∈ bFresh.globals.toList.map (·.id) := by
            intro x hx
            obtain ⟨g, _, _, hg_mem, hg_id, _, _⟩ := hglob0.1 x hx
            exact hg_id ▸ List.mem_map_of_mem (f := PolyGlobalDecl.id) hg_mem
          have hlen_le := list_nodup_subset_length hbfs.1.reach_nodup hsub_gids
          simp only [List.length_map, Array.length_toList] at hlen_le
          omega
      have hused_reach : ∀ gid ∈ stFinal.usedGlobals, gid ∈ reachGlobals := by
        intro gid hgid
        have hgm0 := reachSet_used_loop stFinal.usedGlobals ({}, [], []) reach0
          (fun _ h => by simp at h) hforR0
        have hr0 : gid ∈ reach0.2.1 := hgm0.1 gid (hgm0.2.2 gid hgid)
        exact reachGlobals_mono_loop3 (bFresh.globals.size + stFinal.usedGlobals.length + 1)
          globalMap reach0 reach1 hforR1 gid hr0
      let tbl : MonoTables := MonoTables.ofState stFinal reachGlobals
      have hembFinal : MonoTables.Embedded stFinal prog tbl := {
        fn_sub := fun _ _ h => h
        vt_sub := fun _ _ h => h
        synth_sub := fun _ _ _ h => h
        builtin_sub := fun _ _ _ _ h => h
        dropShim_sub := fun _ _ _ _ h => h
        vtableMethodShim_sub := fun _ _ _ _ _ _ h => h
        dyn_sub := fun _ _ _ _ _ _ _ h => h
        super_sub := fun _ _ _ h => h
        static_sub := fun _ _ _ h => h
        builtinCopyClone_sub := fun _ _ _ h => h
        staticInitAddr_sub := fun _ _ _ h => h
        staticInitLock_sub := fun _ h => h
        constInitCaches_sub := fun _ _ _ h => h
        staticInitData_sub := fun _ _ h => h
        used_globals_sub := fun gid hgid => by
          refine ⟨⟨mkName gid⟩, ?_, rfl⟩
          have hmem := hused_reach gid hgid
          simp [tbl, MonoTables.ofState, hmem]
        promoted_sub := fun gName g hg => by
          rw [hprogGlobsEq]
          exact (promGlobals_forIn_get stFinal.promotedGlobals hinvFinal.wf.promoted_nodup
            globalsMap0 globalsMap hforProm).2 (gName, g) hg
        funs_sub := hfun_pres
        vtables_sub := fun vn vt h => hprogVtsEq ▸ h
      }
      have hfns_def : MonoTables.FnsDefined prog tbl := by
        intro key fname hfn
        dsimp only [tbl, MonoTables.ofState] at hfn
        cases hfind : stFinal.assigned.reverse.find? (fun p => p.1 == key) with
        | none => rw [hfind] at hfn; cases hfn
        | some p =>
          rw [hfind] at hfn
          simp only [Option.map_some, Option.some.injEq] at hfn
          have hmem : p ∈ stFinal.assigned := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
          rcases hinvFinal.wf.assigned_compl p hmem with hwl | ⟨fn, hget⟩
          · rw [hwlEmpty] at hwl; cases hwl
          · rw [← hfn]; exact ⟨fn, hfun_pres p.2 fn hget⟩
      have hmain_mem : (mainKey, mainName) ∈ stFinal.assigned := by
        rcases hrawInitFinal.assigned_ext with ⟨pref, hp⟩
        rw [hp]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      have hmain_ass : tbl.fnOfKey mainKey = some mainName :=
        list_find?_reverse_map_snd_of_beq_mem stFinal.assigned mainKey mainName hinvFinal.wf.assigned_beq_pw hmain_mem
      have hfun_lookup : ∀ key fname,
          EnvNoCycleStubs key.env → EnvDynKeysNorm key.env →
          tbl.fnOfKey key = some fname →
          ∃ pf fn s0 s1,
            findFun? bFresh key.funId = .ok pf ∧
            prog.functions.get fname = some fn ∧
            MonoState.Wf T bFresh s0 ∧
            PromGlobalsBounded basePromId s0 ∧
            MonoState.Sub s0 s1 ∧
            MonoIdsFit s1 ∧
            MonoTables.Embedded s1 prog tbl ∧
            instantiatePolyFunction? T bFresh pf key s0 = .ok (fn, s1) := by
        intro key fname hKeyCyc hKeyNorm hkey
        dsimp only [tbl, MonoTables.ofState] at hkey
        cases hfind : stFinal.assigned.reverse.find? (fun p => p.1 == key) with
        | none => rw [hfind] at hkey; cases hkey
        | some p =>
          rw [hfind] at hkey
          simp only [Option.map_some, Option.some.injEq] at hkey
          have hmem : p ∈ stFinal.assigned := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
          have hbeq : (p.1 == key) = true := by simpa using List.find?_some hfind
          have hp_eq_key : p.1 = key := by
            cases hp1 : p.1 with | mk f1 e1 s1 cg1 ca1 =>
            cases key with | mk f2 e2 s2 cg2 ca2 =>
            rw [hp1] at hbeq
            change (f1 == f2 && e1 == e2 && s1 == s2 && cg1 == cg2 && ca1 == ca2) = true at hbeq
            simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
            rcases hbeq with ⟨⟨⟨⟨rfl, henv⟩, rfl⟩, rfl⟩, rfl⟩
            have hCyc1 : EnvNoCycleStubs e1 := by
              simpa [hp1] using hinvFinal.wf.assigned_env_noCycle p hmem
            have hNorm1 : EnvDynKeysNorm e1 := by
              simpa [hp1] using hinvFinal.wf.assigned_env_norm p hmem
            have he_eq : e1 = e2 :=
              monoEnv_eq_of_beq_noCycleStubs_norm hCyc1 hKeyCyc hNorm1 hKeyNorm henv
            rw [he_eq]
          rcases hinvFinal.wl_ok p hmem with hwl | ⟨pf, fn, s0, s1, hpf, hget, hs0wf, hsprom, hs01, hs1fin, hpoly⟩
          · rw [hwlEmpty] at hwl; cases hwl
          · rw [hp_eq_key] at hpf hpoly
            have hfit1 : MonoIdsFit s1 := MonoIdsFit.of_rawSub hs1fin.toRawSub hfitFinal
            have hemb1 : MonoTables.Embedded s1 prog tbl := MonoTables.Embedded.of_sub hs1fin hembFinal
            rw [← hkey]
            exact ⟨pf, fn, s0, s1, hpf, hfun_pres p.2 fn hget, hs0wf, hsprom, hs01, hfit1, hemb1, hpoly⟩
      refine ⟨tbl, mainId, mainName, {
        hstart := hstart
        hmain_assigned := hmain_ass
        hstart_fn := by
          rw [← hprog']
          exact specMap_get_insert_self stFinal.functions startName startFn
        hfns_defined := hfns_def
        hfun_inst := fun key fname hIn hCg hNr hKeyCyc hKeyNorm hkey => by
          obtain ⟨pf, fn, s0, s1, hpf, hprogGet, hs0wf, hsprom, _, hfit1, hemb1, hpoly⟩ :=
            hfun_lookup key fname hKeyCyc hKeyNorm hkey
          obtain ⟨hpf_mem, hpf_id⟩ := findFun?_mem hpf
          have hfunIn : findFun? bFresh pf.id = .ok pf := by rw [hpf_id]; exact hpf
          have hkey_eq : key = { funId := pf.id, env := key.env } := by
            cases key; simp only at hpf_id hIn hCg hNr; simp [hpf_id, hIn, hCg, hNr]
          have hpoly' : instantiatePolyFunction? T bFresh pf { funId := pf.id, env := key.env } s0 = .ok (fn, s1) := by
            simpa [← hkey_eq] using hpoly
          exact ⟨pf, fn, hpf, hprogGet,
            instantiatePolyFunction?_funInst hfunIn
              (hidsFresh.locals_nodup pf hpf_mem) (hidsFresh.locals_lt pf hpf_mem)
              (hidsFresh.blocks_nodup pf hpf_mem) (hidsFresh.blocks_lt pf hpf_mem)
              hs0wf hfit1 hemb1 hfns_def hOracleFresh hKeyCyc hKeyNorm hsprom hpoly'⟩
        hfun_inst_raw := fun key fname hKeyCyc hKeyNorm hkey => by
          obtain ⟨pf, fn, s0, s1, hpf, hprogGet, hs0wf, hsprom, hs01, hfit1, hemb1, hpoly⟩ :=
            hfun_lookup key fname hKeyCyc hKeyNorm hkey
          exact ⟨pf, fn, s0, s1, hpf, hprogGet, hs0wf, hsprom, hs01, hfit1, hemb1, hpoly⟩
        htraits := by rw [← hprog']
        hglobals_used := fun gid gName hg => by
          dsimp [tbl, MonoTables.ofState] at hg
          split at hg
          · rename_i hcont
            cases hg
            have hmem : gid ∈ reachGlobals := List.contains_iff_mem.mp hcont
            obtain ⟨g, mg, _, hg_mem, hg_id, hmat, hm0⟩ := hglob0.1 gid hmem
            refine ⟨g, mg, hg_mem, hg_id, rfl, hmat, ?_⟩
            rw [hprogGlobsEq]
            refine promGlobals_insert_pres stFinal.promotedGlobals globalsMap0 globalsMap ⟨mkName gid⟩ mg hm0 ?_ hforProm
            intro p hp heq
            obtain ⟨pid, hlo, hhi, hp_eq⟩ := hinvFinal.prom_bd.2 p hp
            have hgid_le : gid ≤ bFresh.globals.toList.foldl (fun m g => max m g.id) 0 :=
              hg_id ▸ (foldl_max_le bFresh.globals.toList (·.id) 0).2 g hg_mem
            have hbase_eq : basePromId = 1 + bFresh.globals.toList.foldl (fun m g => max m g.id) 0 := by
              simp [basePromId, ← Array.foldl_toList]
            have hne_pid : pid ≠ gid := by omega
            have hlt_gid : gid < UInt32.size := hg_id ▸ hidsFresh.globals_lt g hg_mem
            have hlt_pid : pid < UInt32.size := Nat.lt_trans hhi hfitFinal.prom_lt
            exact globalName_mkName_ne hlt_pid hlt_gid hne_pid (hp_eq.symm.trans heq)
          · cases hg
        hglobals_reloc_closed := fun gid gName g rel hg hg_mem hg_id hrel => by
          dsimp [tbl, MonoTables.ofState] at hg
          split at hg
          · rename_i hcont
            have hmem : gid ∈ reachGlobals := List.contains_iff_mem.mp hcont
            have hnot_q : gid ∉ reach1.2.2 := by rw [hbfsReach.2]; simp
            have hgm_some : (globalMap.get? gid).isSome = true := hg_id ▸ hgm_mem g hg_mem
            cases hgm_gid : globalMap.get? gid with
            | none => rw [hgm_gid] at hgm_some; cases hgm_some
            | some g' =>
              obtain ⟨hg'_mem, hg'_id⟩ := hgm_wf gid g' hgm_gid
              have hg_eq : g' = g :=
                list_nodup_map_eq_of_mem hidsFresh.globals_nodup hg'_mem hg_mem (hg'_id.trans hg_id.symm)
              subst hg_eq
              have hseen := hbfsReach.1.reloc_closed gid hmem hnot_q g' hgm_gid rel hrel
              have htgt_mem : rel.globalId ∈ reachGlobals := hbfsReach.1.seen_to_reach rel.globalId hseen
              dsimp [tbl, MonoTables.ofState]
              simp [htgt_mem]
          · cases hg
        hvtables_assigned := fun k vn hvn => by
          dsimp only [tbl, MonoTables.ofState] at hvn
          cases hfind : stFinal.vtableAssigned.reverse.find? (fun p => p.1 == k) with
          | none => rw [hfind] at hvn; cases hvn
          | some p =>
            rw [hfind] at hvn
            simp only [Option.map_some, Option.some.injEq] at hvn
            have hmem : p ∈ stFinal.vtableAssigned := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
            rcases hinvFinal.wf.vtAssigned_compl p hmem with hp | ⟨vt, hget⟩
            · cases hp
            · rw [← hvn]; exact ⟨vt, hprogVtsEq ▸ hget⟩
        hvtables_synth := fun implId env vn hvn => by
          dsimp only [tbl, MonoTables.ofState] at hvn
          cases hfind : stFinal.synthVTables.reverse.find? (fun p => p.1 == (implId, env)) with
          | none => rw [hfind] at hvn; cases hvn
          | some p =>
            rw [hfind] at hvn
            simp only [Option.map_some, Option.some.injEq] at hvn
            have hmem : p ∈ stFinal.synthVTables := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
            rcases hinvFinal.wf.synthVt_compl p hmem with hp | ⟨vt, hget⟩
            · cases hp
            · rw [← hvn]; exact ⟨vt, hprogVtsEq ▸ hget⟩
        hvtables_builtin := fun tid pi dRef? vn hvn => by
          dsimp only [tbl, MonoTables.ofState] at hvn
          cases hfind : stFinal.builtinSizedVTables.reverse.find?
              (fun p => p.1.1 == tid && p.1.2.1 == pi && optTrBeqExact p.1.2.2 dRef?) with
          | none => rw [hfind] at hvn; cases hvn
          | some p =>
            rw [hfind] at hvn
            simp only [Option.map_some, Option.some.injEq] at hvn
            have hmem : p ∈ stFinal.builtinSizedVTables := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
            rcases hinvFinal.wf.builtinVt_compl p hmem with hp | ⟨vt, hget⟩
            · cases hp
            · rw [← hvn]; exact ⟨vt, hprogVtsEq ▸ hget⟩
      }⟩

/-- Transfer `OracleValid` from `bundle` to `bundle.withFreshClosures` (definitional, since
    `buildEntrySpec?` already evaluates under `bundle.withFreshClosures`). -/
theorem OracleValid.withFreshClosures {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (h : OracleValid T prog bundle) :
    OracleValid T prog bundle.withFreshClosures :=
  h

/-- Specialization of `monomorphize?_sound_full` when `bundle` already has fresh closures. -/
theorem monomorphize?_sound_full_of_fresh {T : Type} [Target T]
    {bundle : PolyBundle} {fuel : Nat} {prog : Program}
    (hf : bundle.withFreshClosures = bundle)
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hids : PolyBundle.IdsWf bundle)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size) :
    MonoBundleSound T bundle prog :=
  hf ▸ monomorphize?_sound_full hmono hids hOracle hfn_lt hvt_lt hglob_lt

/-- Transfer `OracleValid` from `traitsStubProgram bundle` to any program produced by `monomorphize?`. -/
theorem OracleValid.of_monomorphize? {T : Type} [Target T]
    {bundle : PolyBundle} {fuel : Nat} {prog : Program}
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (horacle : OracleValid T (traitsStubProgram bundle) bundle) :
    OracleValid T prog bundle := by
  have htraits : (traitsStubProgram bundle).traits = prog.traits := by
    rw [monomorphize?_traits_eq hmono]
    rfl
  exact OracleValid.of_traits_eq htraits horacle

/-- Complete bundle-level soundness theorem for `monomorphizeWithOracle?`. -/
theorem monomorphizeWithOracle?_sound_full {T : Type} [Target T]
    {bundle : PolyBundle} {oracle : LayoutOracle} {prog : Program}
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (hids : PolyBundle.IdsWf bundle)
    (hOracle : OracleNoCycleStubs { bundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size) :
    MonoBundleSound T { bundle with oracle }.withFreshClosures prog :=
  monomorphize?_sound_full (bundle := { bundle with oracle }) (fuel := 1000)
    hmono { hids with } hOracle hfn_lt hvt_lt hglob_lt

/-- Transfer `OracleValid` through `monomorphizeWithOracle?`. -/
theorem OracleValid.of_monomorphizeWithOracle? {T : Type} [Target T]
    {bundle : PolyBundle} {oracle : LayoutOracle} {prog : Program}
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (horacle : OracleValid T (traitsStubProgram bundle) { bundle with oracle }) :
    OracleValid T prog { bundle with oracle } :=
  OracleValid.of_monomorphize? (bundle := { bundle with oracle }) (fuel := 1000) hmono horacle

/-! ### Downstream Helper Corollaries for Wave 3 (`CallWP`) & Wave 4 (`Adequacy`) -/

theorem MonoBundleSoundSpec.lookup_funInstFull {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hs : MonoBundleSoundSpec T bundle prog tbl mainId mainName)
    {key : MonoKey} {fname : FnName}
    (hIn : key.inStaticInit = false) (hCg : key.cyclicGids = []) (hNr : key.cyclicNoRetagArgs = [])
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env)
    (hkey : tbl.fnOfKey key = some fname) :
    ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      FunInstFull T bundle prog tbl pf key.env fn :=
  hs.hfun_inst key fname hIn hCg hNr hKeyCyc hKeyNorm hkey

theorem MonoBundleSoundSpec.main_funInstFull {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hs : MonoBundleSoundSpec T bundle prog tbl mainId mainName) :
    ∃ pf fn, findFun? bundle mainId = .ok pf ∧
      prog.functions.get mainName = some fn ∧
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } fn :=
  hs.hfun_inst { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
    mainName rfl rfl rfl EnvNoCycleStubs.empty EnvDynKeysNorm.empty hs.hmain_assigned

theorem MonoBundleSoundSpec.lookup_funInst {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hs : MonoBundleSoundSpec T bundle prog tbl mainId mainName)
    {key : MonoKey} {fname : FnName}
    (hIn : key.inStaticInit = false) (hCg : key.cyclicGids = []) (hNr : key.cyclicNoRetagArgs = [])
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env)
    (hkey : tbl.fnOfKey key = some fname)
    (hpure : ∀ pf, findFun? bundle key.funId = .ok pf →
      pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None ∨ pf.specialOp?.isSome ∨ pf.isPureStandard = true) :
    ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      FunInst T bundle prog tbl pf key.env fn := by
  obtain ⟨pf, fn, hpf, hget, hf⟩ := hs.hfun_inst key fname hIn hCg hNr hKeyCyc hKeyNorm hkey
  exact ⟨pf, fn, hpf, hget, hf.toFunInst (hpure pf hpf)⟩

theorem MonoBundleSoundSpec.lookup_standardFunInst {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hs : MonoBundleSoundSpec T bundle prog tbl mainId mainName)
    {key : MonoKey} {fname : FnName}
    (hIn : key.inStaticInit = false) (hCg : key.cyclicGids = []) (hNr : key.cyclicNoRetagArgs = [])
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env)
    (hkey : tbl.fnOfKey key = some fname)
    (hsop : ∀ pf, findFun? bundle key.funId = .ok pf → pf.specialOp? = none)
    (hprom : ∀ pf, findFun? bundle key.funId = .ok pf → pf.promotedLocals = [])
    (hcik : ∀ pf, findFun? bundle key.funId = .ok pf → pf.constInitKind = .None)
    (hpure : ∀ pf, findFun? bundle key.funId = .ok pf → pf.isPureStandard = true) :
    ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      StandardFunInst T bundle prog tbl pf key.env fn := by
  obtain ⟨pf, fn, hpf, hget, hf⟩ := hs.hfun_inst key fname hIn hCg hNr hKeyCyc hKeyNorm hkey
  exact ⟨pf, fn, hpf, hget, hf.asStandard (hsop pf hpf) (hprom pf hpf) (hcik pf hpf) (hpure pf hpf)⟩

theorem MonoBundleSoundSpec.main_funInst {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hs : MonoBundleSoundSpec T bundle prog tbl mainId mainName)
    (hpure : ∀ pf, findFun? bundle mainId = .ok pf →
      pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None ∨ pf.specialOp?.isSome ∨ pf.isPureStandard = true) :
    ∃ pf fn, findFun? bundle mainId = .ok pf ∧
      prog.functions.get mainName = some fn ∧
      FunInst T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } fn := by
  obtain ⟨pf, fn, hpf, hget, hf⟩ := hs.main_funInstFull
  exact ⟨pf, fn, hpf, hget, hf.toFunInst (hpure pf hpf)⟩

theorem MonoBundleSound.lookup_funInstFull {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} (hs : MonoBundleSound T bundle prog)
    {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hspec : MonoBundleSoundSpec T bundle prog tbl mainId mainName)
    {key : MonoKey} {fname : FnName}
    (hIn : key.inStaticInit = false) (hCg : key.cyclicGids = []) (hNr : key.cyclicNoRetagArgs = [])
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env)
    (hkey : tbl.fnOfKey key = some fname) :
    ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      FunInstFull T bundle prog tbl pf key.env fn :=
  let _ := hs
  hspec.lookup_funInstFull hIn hCg hNr hKeyCyc hKeyNorm hkey

theorem MonoBundleSound.main_funInstFull {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} (hs : MonoBundleSound T bundle prog) :
    ∃ tbl mainId mainName pf fn,
      bundle.startFn = some mainId ∧
      tbl.fnOfKey { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } = some mainName ∧
      prog.functions.get prog.start = some (makeStartFunction mainName) ∧
      findFun? bundle mainId = .ok pf ∧
      prog.functions.get mainName = some fn ∧
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } fn := by
  rcases hs with ⟨tbl, mainId, mainName, hspec⟩
  obtain ⟨pf, fn, hpf, hget, hinst⟩ := hspec.main_funInstFull
  exact ⟨tbl, mainId, mainName, pf, fn, hspec.hstart, hspec.hmain_assigned, hspec.hstart_fn, hpf, hget, hinst⟩

theorem MonoBundleSound.lookup_funInst {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} (hs : MonoBundleSound T bundle prog)
    {tbl : MonoTables} {mainId : Nat} {mainName : FnName}
    (hspec : MonoBundleSoundSpec T bundle prog tbl mainId mainName)
    {key : MonoKey} {fname : FnName}
    (hIn : key.inStaticInit = false) (hCg : key.cyclicGids = []) (hNr : key.cyclicNoRetagArgs = [])
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env)
    (hkey : tbl.fnOfKey key = some fname)
    (hpure : ∀ pf, findFun? bundle key.funId = .ok pf →
      pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None ∨ pf.specialOp?.isSome ∨ pf.isPureStandard = true) :
    ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
      prog.functions.get fname = some fn ∧
      FunInst T bundle prog tbl pf key.env fn :=
  let _ := hs
  hspec.lookup_funInst hIn hCg hNr hKeyCyc hKeyNorm hkey hpure

theorem MonoBundleSound.main_funInst {T : Type} [Target T]
    {bundle : PolyBundle} {prog : Program} (hs : MonoBundleSound T bundle prog)
    (hpure : ∀ pf, ∀ mainId, bundle.startFn = some mainId → findFun? bundle mainId = .ok pf →
      pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None ∨ pf.specialOp?.isSome ∨ pf.isPureStandard = true) :
    ∃ tbl mainId mainName pf fn,
      bundle.startFn = some mainId ∧
      tbl.fnOfKey { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } = some mainName ∧
      prog.functions.get prog.start = some (makeStartFunction mainName) ∧
      findFun? bundle mainId = .ok pf ∧
      prog.functions.get mainName = some fn ∧
      FunInst T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } fn := by
  rcases hs with ⟨tbl, mainId, mainName, hspec⟩
  obtain ⟨pf, fn, hpf, hget, hinst⟩ := hspec.main_funInst (fun pf' hpf' => hpure pf' mainId hspec.hstart hpf')
  exact ⟨tbl, mainId, mainName, pf, fn, hspec.hstart, hspec.hmain_assigned, hspec.hstart_fn, hpf, hget, hinst⟩

end WorklistAndComplete

end LLBC.Poly
