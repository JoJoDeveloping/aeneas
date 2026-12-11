import Proofs.LLBC.Poly.MonoSound

/-!
# Relational Body & Content Specs for SpecialOps, Dyn Dispatch, and VTables (`LLBC.Poly.MonoSpecialSound`)

Closes existential witness holes left by `FunInst.specialOp`, `CalleeInst.dynDispatch`,
`TermInst.callDynByVal`, and vtable-interning witnesses in `LLBC.Poly.MonoSound`
(the companion Section 4 for `PromotedFunInst` & `FunInst.asPromoted` lives in
`LLBC.Poly.MonoPromotedSound`):

1. **Section 1: `SpecialOpFunInst` & `FunInst.asSpecialOp`** — relational body specs for every
   `instantiateSpecialOp?` case (`isValStaticallyKnown`, `needsDrop`, `assertZeroValid`,
   `assertInhabited`, `atomicFence`, `atomicLoad`, `atomicStore`, `atomicCasLoop`,
   `atomicCompareExchange`), plus `instantiateSpecialOp?_sound` and `FunInst.asSpecialOp`.
2. **Section 2: `DynDispatchTrampolineInst`** — relational body spec for
   `internDynDispatchTrampoline?` (both direct dispatch with `superSlotPath = []` and supertrait
   vtable chain dispatch), plus `DynTrampolineCacheWf`, `DynTrampolineTableWf`, and extraction
   from `internDynDispatchTrampoline?`, `CalleeInst.dynDispatch`, and `TermInst.callDynByVal`.
3. **Section 3: `VTableContentInst` & `VTableContentOk`** — relational content specs for
   `internBuiltinSizedVTable?`, `internVTable?`, and `internSynthesizedVTable?`, exposing
   `trait_name`, `size`, `align`, `cells`, `dom_ok`, and full slot/supertrait provenance, plus
   `SuperGetterCacheWf`, `VTableCacheWf`, and `VTableTableWf`.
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

private theorem mapM_list_rel {α β : Type} (f : α → Except String β)
    (xs : List α) (ys : List β) (h : xs.mapM f = .ok ys) :
    ListRel (fun a b => f a = .ok b) xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ListRel.nil
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨y, hy, h⟩ := except_bind_ok h
    obtain ⟨yrest, hyrest, h⟩ := except_bind_ok h
    have heq := except_pure_ok_eq h
    subst heq
    exact ListRel.cons hy (ih yrest hyrest)

private theorem zipIdx_filterMap_none_filter {α β : Type} (xs : List α) (f : α → β) :
    (xs.zipIdx.filterMap fun (p : α × Nat) =>
      if ([].contains p.2) = true then none else some (f p.1)) = xs.map f := by
  have hgen : ∀ (k : Nat),
      (xs.zipIdx k |>.filterMap fun (p : α × Nat) =>
        if ([].contains p.2) = true then none else some (f p.1)) = xs.map f := by
    intro k
    induction xs generalizing k with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.zipIdx_cons, List.filterMap_cons, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte, List.map_cons]
      exact congrArg (f x :: ·) (ih (k + 1))
  exact hgen 0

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

private theorem specMap_get_empty_none {K V : Type} [Ord K] (k : K) :
    (SpecMap.empty : SpecMap K V).get k = none := by
  rfl

private theorem specMap_get_insert_isSome_bool {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k k' : K) (v : V) (h : (m.get k').isSome = true) :
    ((m.insert k v).2.get k').isSome = true := by
  by_cases hkk' : k' = k
  · subst hkk'
    rw [specMap_get_insert_self]
    rfl
  · rw [specMap_get_insert_ne m (Ne.symm hkk') v]
    exact h

private theorem specMap_forIn_dom_lemma {α S : Type} {K V : Type}
    [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (xs : List α) (keyOf : α → K)
    (step : α → S × SpecMap K V → Except String (ForInStep (S × SpecMap K V)))
    (hstep : ∀ x a b, step x a = .ok b →
      ∃ s' v, b = .yield (s', (a.2.insert (keyOf x) v).2))
    {init res : S × SpecMap K V}
    (hfor : forIn xs init step = .ok res) :
    ∀ x ∈ xs, ∃ v, res.2.get (keyOf x) = some v := by
  have hpres : ∀ (ys : List α) (a0 aF : S × SpecMap K V) (k : K),
      (a0.2.get k).isSome = true →
      forIn ys a0 step = .ok aF →
      (aF.2.get k).isSome = true := by
    intro ys
    induction ys with
    | nil =>
      intro a0 aF k hk hy
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hy
      subst hy; exact hk
    | cons y ys ihy =>
      intro a0 aF k hk hy
      rw [List.forIn_cons] at hy
      simp only [bind, Except.bind, pure, Except.pure] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨s', v, rfl⟩ := hstep y a0 st hst
      exact ihy _ aF k (specMap_get_insert_isSome_bool a0.2 (keyOf y) k v hk) hy
  induction xs generalizing init with
  | nil => intro x hx; cases hx
  | cons x rest ih =>
    rw [List.forIn_cons] at hfor
    simp only [bind, Except.bind, pure, Except.pure] at hfor
    obtain ⟨st, hst, hfor⟩ := except_bind_ok hfor
    obtain ⟨s', v, rfl⟩ := hstep x init st hst
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · have hk0 : (((init.2.insert (keyOf y) v).2).get (keyOf y)).isSome = true := by
        rw [specMap_get_insert_self]; rfl
      exact Option.isSome_iff_exists.mp (hpres rest _ res (keyOf y) hk0 hfor)
    · exact ih hfor y hrest

private theorem specMap_forIn_pres_lemma {α S : Type} {K V : Type}
    [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (xs : List α)
    (step : α → S × SpecMap K V → Except String (ForInStep (S × SpecMap K V)))
    (hstep : ∀ x a b, step x a = .ok b →
      ∃ s' k v, b = .yield (s', (a.2.insert k v).2))
    {init res : S × SpecMap K V} {k : K} {v0 : V}
    (hk : init.2.get k = some v0)
    (hfor : forIn xs init step = .ok res) :
    ∃ v, res.2.get k = some v := by
  have hpres : ∀ (ys : List α) (a0 aF : S × SpecMap K V),
      (a0.2.get k).isSome = true →
      forIn ys a0 step = .ok aF →
      (aF.2.get k).isSome = true := by
    intro ys
    induction ys with
    | nil =>
      intro a0 aF h0 hy
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hy
      subst hy; exact h0
    | cons y ys ihy =>
      intro a0 aF h0 hy
      rw [List.forIn_cons] at hy
      simp only [bind, Except.bind, pure, Except.pure] at hy
      obtain ⟨st, hst, hy⟩ := except_bind_ok hy
      obtain ⟨s', k', v', rfl⟩ := hstep y a0 st hst
      exact ihy _ aF (specMap_get_insert_isSome_bool a0.2 k' k v' h0) hy
  exact Option.isSome_iff_exists.mp (hpres xs init res (by simp [hk]) hfor)

/-- Local map soundness for `pf.locals` resolved under `env`. -/
structure PolyLocalsWf (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (pf : PolyFunction) (lmap : SpecMap LocalName Ty) : Prop where
  dom_ok : ∀ lid pty, (lid, pty) ∈ pf.locals → ∃ ty, lmap.get ⟨mkName lid⟩ = some ty
  entry_ok : ∀ ln ty, lmap.get ln = some ty →
    ∃ lid pty rty, (lid, pty) ∈ pf.locals ∧ ln = ⟨mkName lid⟩ ∧
      resolvePoly? T bundle env pty = .ok rty ∧ rty.ty = ty

/-- `PointeeOnlyTree` metadata map soundness for `pf.locals` resolved under `env`. -/
structure PolyLocalTreesWf (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (pf : PolyFunction) (localTrees : List (Nat × PointeeOnlyTree)) : Prop where
  trees_complete : ∀ lid pty rty, (lid, pty) ∈ pf.locals →
    resolvePoly? T bundle env pty = .ok rty →
    rty.poTree ≠ .plain → (lid, rty.poTree) ∈ localTrees
  trees_sound : ∀ lid tree, (lid, tree) ∈ localTrees →
    ∃ pty rty, (lid, pty) ∈ pf.locals ∧ resolvePoly? T bundle env pty = .ok rty ∧
      rty.poTree = tree ∧ tree ≠ .plain

private def SameNonWarn (s0 s1 : MonoState) : Prop :=
  ∃ w, s1 = { s0 with warnings := w }

private theorem SameNonWarn.refl (s : MonoState) : SameNonWarn s s := ⟨s.warnings, by cases s; rfl⟩

private theorem SameNonWarn.trans {s0 s1 s2 : MonoState}
    (h12 : SameNonWarn s0 s1) (h23 : SameNonWarn s1 s2) : SameNonWarn s0 s2 := by
  rcases h12 with ⟨w1, rfl⟩
  rcases h23 with ⟨w2, rfl⟩
  exact ⟨w2, rfl⟩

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

end SpecialHelpers

/-! ## Section 1: `SpecialOpFunInst` & `FunInst.asSpecialOp` -/

section SpecialOpSection

/-- Relational body specification for each `instantiateSpecialOp?` branch. -/
inductive SpecialOpBody (T : Type) [Target T] (bundle : PolyBundle) (pf : PolyFunction)
    (env : MonoEnv) (baseLocals : SpecMap LocalName Ty) (argTys : List Ty) (retTy : Ty)
    (valStmts : List Statement) : String → SpecMap LocalName Ty → SpecMap BbName BasicBlock → Prop where
  | isValStaticallyKnown :
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts "is_val_statically_known" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool false) .Bool)]
          terminator := .Return
          kind := .Regular
        }).2
  | needsDrop (sop : String) (tyArg : ResolvedTy) (needsDropVal : Bool) :
      (sop == "needs_drop" || sop.startsWith "needs_drop:") = true →
      env.tyArgs.head? = some tyArg →
      (let destructIdx? : Option Nat :=
         if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
       match destructIdx?.bind (env.traitArgs[·]?) with
       | some dRef =>
         destructRefNeedsDrop? T bundle dRef = .ok needsDropVal ∨
         (∃ err tid assocs isCopyClone,
           destructRefNeedsDrop? T bundle dRef = .error err ∧
           dRef = .Builtin tid assocs isCopyClone ∧
           !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false)
       | none =>
         !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false) →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts sop baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool needsDropVal) .Bool)]
          terminator := .Return
          kind := .Regular
        }).2
  | assertZeroValid (tyArg : ResolvedTy) (zeroValid : Bool) :
      env.tyArgs.head? = some tyArg →
      tyArg.isPointeeOnly = false →
      tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree = some zeroValid →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts "assert_zero_valid" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ (
          if zeroValid then
            { statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
              terminator := .Return
              kind := .Regular }
          else
            { statements := valStmts
              terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none
              kind := .Regular })).2
  | assertInhabited (tyArg : ResolvedTy) (inhabited : Bool) :
      env.tyArgs.head? = some tyArg →
      tyArg.isPointeeOnly = false →
      inhabited = tyLayoutInhabited tyArg.ty →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts "assert_inhabited" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ (
          if inhabited then
            { statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
              terminator := .Return
              kind := .Regular }
          else
            { statements := valStmts
              terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none
              kind := .Regular })).2
  | atomicFence :
      (env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ (ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4)) →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts "atomic:fence" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
          terminator := .Return
          kind := .Regular
        }).2
  | atomicLoad (ptrId : Nat) (ptrTy : Ty) :
      pf.args = [ptrId] →
      argTys = [ptrTy] →
      (env.constArgs = [] ∨
        (∃ ord, env.constArgs = [ord] ∧ (ord = 0 ∨ ord = 2 ∨ ord = 4)) ∨
        (∃ ord, env.constArgs = [ord, 0] ∧ (ord = 0 ∨ ord = 2 ∨ ord = 4))) →
      isAtomicScalarOrThinPtrTy retTy = true →
      checkAtomicSize? T retTy "atomic_load" = .ok () →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts "atomic:load" baseLocals
        ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := []
          terminator := .Return
          kind := .Regular
        }).2
  | atomicStore (ptrId valId : Nat) (ptrTy valTy : Ty) :
      pf.args = [ptrId, valId] →
      argTys = [ptrTy, valTy] →
      (env.constArgs = [] ∨
        (∃ ord, env.constArgs = [ord] ∧ (ord = 0 ∨ ord = 1 ∨ ord = 4)) ∨
        (∃ ord, env.constArgs = [ord, 0] ∧ (ord = 0 ∨ ord = 1 ∨ ord = 4))) →
      isAtomicScalarOrThinPtrTy valTy = true →
      checkAtomicSize? T valTy "atomic_store" = .ok () →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts "atomic:store" baseLocals
        ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
            (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := []
          terminator := .Return
          kind := .Regular
        }).2
  | atomicCasLoop (sop : String) (ptrId valId : Nat) (ptrTy : Ty) (it : IntType)
      (maxLid : Nat) (nextVal : ValueExpr) :
      (sop = "atomic:xadd" ∨ sop = "atomic:xsub" ∨ sop = "atomic:xchg" ∨ sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor") →
      pf.args = [ptrId, valId] →
      argTys = [ptrTy, .Int it] →
      retTy = .Int it →
      (env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ 0 ≤ ord ∧ ord ≤ 4) →
      checkAtomicSize? T (.Int it) sop = .ok () →
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 →
      nextVal = (match sop with
        | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:xchg" => .Load (.Local ⟨mkName valId⟩)
        | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | _ => .BinOp (.Int .BitXor) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))) →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts sop
        ((((baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2.insert ⟨mkName (maxLid + 2)⟩ (.Int it)).2.insert
          ⟨mkName (maxLid + 3)⟩ (.Int it)).2)
        (((((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩, .StorageLive ⟨mkName (maxLid + 2)⟩, .StorageLive ⟨mkName (maxLid + 3)⟩]
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) nextVal]
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName (maxLid + 1)⟩), .Load (.Local ⟨mkName (maxLid + 3)⟩)]
            (.Local ⟨mkName (maxLid + 2)⟩) (some ⟨mkName 2⟩)
          kind := .Regular
        }).2.insert ⟨mkName 2⟩ {
          statements := []
          terminator := .Switch
            (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
              (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 2)⟩)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))))
            ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
          kind := .Regular
        }).2.insert ⟨mkName 3⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 1)⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩))]
          terminator := .Goto ⟨mkName 1⟩
          kind := .Regular
        }).2.insert ⟨mkName 4⟩ {
          statements := [
            .Assign (.Local ⟨mkName pf.ret⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩)),
            .StorageDead ⟨mkName (maxLid + 1)⟩, .StorageDead ⟨mkName (maxLid + 2)⟩, .StorageDead ⟨mkName (maxLid + 3)⟩
          ]
          terminator := .Return
          kind := .Regular
        }).2
  | atomicCompareExchange (sop : String) (ptrId oldId newId : Nat) (ptrTy : Ty) (it : IntType) (newTy : Ty)
      (maxLid : Nat) (tupElems : List ValueExpr) :
      (sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak") →
      pf.args = [ptrId, oldId, newId] →
      argTys = [ptrTy, .Int it, newTy] →
      (env.constArgs = [] ∨ ∃ succ fail, env.constArgs = [succ, fail] ∧ 0 ≤ succ ∧ succ ≤ 4 ∧ (fail = 0 ∨ fail = 2 ∨ fail = 4)) →
      checkAtomicSize? T (.Int it) sop = .ok () →
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 →
      (let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName oldId⟩))
       tupElems = match retTy with
         | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local ⟨mkName (maxLid + 1)⟩)]
         | _ => [.Load (.Local ⟨mkName (maxLid + 1)⟩), okExpr]) →
      SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts sop
        (baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2
        ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩]
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName oldId⟩), .Load (.Local ⟨mkName newId⟩)]
            (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := [
            .Assign (.Local ⟨mkName pf.ret⟩) (.Tuple tupElems retTy),
            .StorageDead ⟨mkName (maxLid + 1)⟩
          ]
          terminator := .Return
          kind := .Regular
        }).2

/-- Full relational instantiation specification for `specialOp?` functions. -/
structure SpecialOpFunInst (T : Type) [Target T] (bundle : PolyBundle)
    (pf : PolyFunction) (env : MonoEnv) (fn : Function) (sop : String) : Prop where
  args_eq  : fn.args = pf.args.map (fun l => ⟨mkName l⟩)
  ret_eq   : fn.ret = ⟨mkName pf.ret⟩
  start_eq : fn.start = ⟨mkName 0⟩
  cc_eq    : fn.calling_convention = pf.callingConvention
  iw_eq    : fn.implicit_writes = pf.implicitWrites
  body_ok  : ∃ baseLocals argTys retTy,
    PolyLocalsWf T bundle env pf baseLocals ∧
    baseLocals.get ⟨mkName pf.ret⟩ = some retTy ∧
    ListRel (fun id ty => baseLocals.get ⟨mkName id⟩ = some ty) pf.args argTys ∧
    SpecialOpBody T bundle pf env baseLocals argTys retTy
      (pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)) sop fn.locals fn.blocks

private theorem specialOp_argLocs_rel {args : List Nat} {localsMap : SpecMap LocalName Ty}
    {argTys : List Ty} {sop : String}
    (h : ((args.map (fun l => (⟨mkName l⟩ : LocalName))).mapM fun loc =>
      match localsMap.get loc with
      | some ty => (pure ty : Except String Ty)
      | none => throw s!"missing arg local in specialOp {sop}") = Except.ok argTys) :
    ListRel (fun id ty => localsMap.get ⟨mkName id⟩ = some ty) args argTys := by
  have hrel := mapM_list_rel _ _ _ h
  clear h
  induction args generalizing argTys with
  | nil =>
    simp only [List.map_nil] at hrel
    cases hrel
    exact ListRel.nil
  | cons a rest ih =>
    simp only [List.map_cons] at hrel
    cases hrel with
    | cons ha htl =>
      split at ha
      · rename_i ty hget
        have heq := except_pure_ok_eq ha
        subst heq
        exact ListRel.cons hget (ih htl)
      · cases ha

local macro "close_atomic_load" T:term "," bundle:term "," pf:term "," key:term "," fn:term "," localsMap:term "," hloc:term "," retTy:term "," hret:term : tactic => `(tactic| (
  intro hbaseArgs hvalEq h
  rcases hargs : ($pf).args with _ | ⟨ptrId, _ | _⟩ <;>
    simp only [hargs, List.map_cons, List.map_nil] at h
  · cases h
  · rw [hargs] at hbaseArgs hvalEq
    simp only [List.map_cons, List.map_nil] at hvalEq
    rcases hbaseArgs with _ | ⟨hptr, hnil⟩
    cases hnil
    rename_i ptrTy _
    have finishLoad : ∀
        (hord : ($key).env.constArgs = [] ∨
          (∃ ord, ($key).env.constArgs = [ord] ∧ (ord = 0 ∨ ord = 2 ∨ ord = 4)) ∨
          (∃ ord, ($key).env.constArgs = [ord, 0] ∧ (ord = 0 ∨ ord = 2 ∨ ord = 4)))
        (hty : isAtomicScalarOrThinPtrTy $retTy = true)
        (hsz : checkAtomicSize? $T $retTy "atomic_load" = .ok ())
        (hfn : $fn = ({
          locals := $localsMap
          args := [⟨mkName ptrId⟩]
          ret := ⟨mkName ($pf).ret⟩
          calling_convention := ($pf).callingConvention
          blocks := ((SpecMap.empty.insert ⟨mkName 0⟩ {
            statements := List.filterMap (fun (x : LocalName × Nat) =>
              if ($key).cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
              [(⟨mkName ptrId⟩ : LocalName)].zipIdx
            terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName ($pf).ret⟩) (some ⟨mkName 1⟩)
            kind := .Regular
          }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2
          start := ⟨mkName 0⟩
          implicit_writes := ($pf).implicitWrites
        } : Function)),
        SpecialOpFunInst $T $bundle $pf ($key).env $fn "atomic:load" := by
      intro hord hty hsz hfn
      subst hfn
      refine ⟨by rw [hargs]; rfl, rfl, rfl, rfl, rfl, $localsMap, [ptrTy], $retTy, $hloc, $hret, ?_, ?_⟩
      · rw [hargs]; exact ListRel.cons hptr ListRel.nil
      · rw [hvalEq, hargs]; simp only [List.map_cons, List.map_nil]
        exact SpecialOpBody.atomicLoad ptrId ptrTy hargs rfl hord hty hsz
    rcases hc : ($key).env.constArgs with _ | ⟨ord, _ | ⟨vol, _ | _⟩⟩ <;>
      rw [hc] at h <;> dsimp only at h
    · split at h <;> try (cases h; done)
      rename_i hty; simp only [Bool.not_eq_true, Bool.not_eq_false'] at hty
      split at h <;> try (cases h; done)
      rename_i hsz; cases h
      exact finishLoad (Or.inl hc) hty hsz rfl
    · split at h <;> try (cases h; done)
      rename_i hbad
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hbad
      split at h <;>
      · split at h <;> try (cases h; done)
        rename_i hty; simp only [Bool.not_eq_true, Bool.not_eq_false'] at hty
        split at h <;> try (cases h; done)
        rename_i hsz; cases h
        exact finishLoad (Or.inr (Or.inl ⟨ord, hc, by omega⟩)) hty hsz rfl
    · split at h <;> try (cases h; done)
      rename_i hbad
      split at h <;> try (cases h; done)
      rename_i hv
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq, Decidable.not_not] at hbad hv
      subst hv
      split at h <;>
      · split at h <;> try (cases h; done)
        rename_i hty; simp only [Bool.not_eq_true, Bool.not_eq_false'] at hty
        split at h <;> try (cases h; done)
        rename_i hsz; cases h
        exact finishLoad (Or.inr (Or.inr ⟨ord, hc, by omega⟩)) hty hsz rfl
    · cases h
  · cases h))

local macro "close_atomic_store" T:term "," bundle:term "," pf:term "," key:term "," fn:term "," localsMap:term "," hloc:term "," retTy:term "," hret:term : tactic => `(tactic| (
  intro hbaseArgs hvalEq h
  rcases hargs : ($pf).args with _ | ⟨ptrId, _ | ⟨valId, _ | _⟩⟩ <;>
    simp only [hargs, List.map_cons, List.map_nil] at h
  · cases h
  · cases h
  · rw [hargs] at hbaseArgs hvalEq
    simp only [List.map_cons, List.map_nil] at hvalEq
    rcases hbaseArgs with _ | ⟨hptr, htl⟩
    rcases htl with _ | ⟨hval, hnil⟩
    cases hnil
    rename_i ptrTy valTy _
    have finishStore : ∀
        (hord : ($key).env.constArgs = [] ∨
          (∃ ord, ($key).env.constArgs = [ord] ∧ (ord = 0 ∨ ord = 1 ∨ ord = 4)) ∨
          (∃ ord, ($key).env.constArgs = [ord, 0] ∧ (ord = 0 ∨ ord = 1 ∨ ord = 4)))
        (hty : isAtomicScalarOrThinPtrTy valTy = true)
        (hsz : checkAtomicSize? $T valTy "atomic_store" = .ok ())
        (hfn : $fn = ({
          locals := $localsMap
          args := [⟨mkName ptrId⟩, ⟨mkName valId⟩]
          ret := ⟨mkName ($pf).ret⟩
          calling_convention := ($pf).callingConvention
          blocks := ((SpecMap.empty.insert ⟨mkName 0⟩ {
            statements := List.filterMap (fun (x : LocalName × Nat) =>
              if ($key).cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
              [(⟨mkName ptrId⟩ : LocalName), ⟨mkName valId⟩].zipIdx
            terminator := .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
              (.Local ⟨mkName ($pf).ret⟩) (some ⟨mkName 1⟩)
            kind := .Regular
          }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2
          start := ⟨mkName 0⟩
          implicit_writes := ($pf).implicitWrites
        } : Function)),
        SpecialOpFunInst $T $bundle $pf ($key).env $fn "atomic:store" := by
      intro hord hty hsz hfn
      subst hfn
      refine ⟨by rw [hargs]; rfl, rfl, rfl, rfl, rfl, $localsMap, [ptrTy, valTy], $retTy, $hloc, $hret, ?_, ?_⟩
      · rw [hargs]; exact ListRel.cons hptr (ListRel.cons hval ListRel.nil)
      · rw [hvalEq, hargs]; simp only [List.map_cons, List.map_nil]
        exact SpecialOpBody.atomicStore ptrId valId ptrTy valTy hargs rfl hord hty hsz
    rcases hc : ($key).env.constArgs with _ | ⟨ord, _ | ⟨vol, _ | _⟩⟩ <;>
      rw [hc] at h <;> dsimp only at h
    · split at h <;> try (cases h; done)
      rename_i hty; simp only [Bool.not_eq_true, Bool.not_eq_false'] at hty
      split at h <;> try (cases h; done)
      rename_i hsz; cases h
      exact finishStore (Or.inl hc) hty hsz rfl
    · split at h <;> try (cases h; done)
      rename_i hbad
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hbad
      split at h <;>
      · split at h <;> try (cases h; done)
        rename_i hty; simp only [Bool.not_eq_true, Bool.not_eq_false'] at hty
        split at h <;> try (cases h; done)
        rename_i hsz; cases h
        exact finishStore (Or.inr (Or.inl ⟨ord, hc, by omega⟩)) hty hsz rfl
    · split at h <;> try (cases h; done)
      rename_i hbad
      split at h <;> try (cases h; done)
      rename_i hv
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq, Decidable.not_not] at hbad hv
      subst hv
      split at h <;>
      · split at h <;> try (cases h; done)
        rename_i hty; simp only [Bool.not_eq_true, Bool.not_eq_false'] at hty
        split at h <;> try (cases h; done)
        rename_i hsz; cases h
        exact finishStore (Or.inr (Or.inr ⟨ord, hc, by omega⟩)) hty hsz rfl
    · cases h
  · cases h))

local macro "close_atomic_cas" T:term "," bundle:term "," sopLit:term "," pf:term "," key:term "," fn:term "," localsMap:term "," hloc:term "," retTy:term "," hret:term : tactic => `(tactic| (
  intro hbaseArgs hvalEq h
  rcases hargs : ($pf).args with _ | ⟨ptrId, _ | ⟨valId, _ | _⟩⟩ <;>
    simp only [hargs, List.map_cons, List.map_nil] at h
  · cases h
  · cases h
  · rw [hargs] at hbaseArgs hvalEq
    simp only [List.map_cons, List.map_nil] at hvalEq
    rcases hbaseArgs with _ | ⟨hptr, htl⟩
    rcases htl with _ | ⟨hval, hnil⟩
    cases hnil
    rename_i ptrTy valTy _
    have finishCas : ∀ (it : IntType) (hvalInt : valTy = .Int it)
        (hord : ($key).env.constArgs = [] ∨ ∃ ord, ($key).env.constArgs = [ord] ∧ 0 ≤ ord ∧ ord ≤ 4)
        (hsz : checkAtomicSize? $T (.Int it) $sopLit = .ok ())
        (hretEq : $retTy = .Int it)
        (hfn : $fn = (
          let maxLid := ($pf).locals.foldl (fun m p => max m p.1) 0
          let curLoc : LocalName := ⟨mkName (maxLid + 1)⟩
          let prevLoc : LocalName := ⟨mkName (maxLid + 2)⟩
          let nextLoc : LocalName := ⟨mkName (maxLid + 3)⟩
          let lmap := (((($localsMap).insert curLoc (.Int it)).2.insert prevLoc (.Int it)).2.insert nextLoc (.Int it)).2
          let nextVal : ValueExpr := match ($sopLit : String) with
            | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local curLoc)) (.Load (.Local ⟨mkName valId⟩))
            | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local curLoc)) (.Load (.Local ⟨mkName valId⟩))
            | "atomic:xchg" => .Load (.Local ⟨mkName valId⟩)
            | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local curLoc)) (.Load (.Local ⟨mkName valId⟩))
            | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local curLoc)) (.Load (.Local ⟨mkName valId⟩))
            | _ => .BinOp (.Int .BitXor) (.Load (.Local curLoc)) (.Load (.Local ⟨mkName valId⟩))
          let eqU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))
          let blks : SpecMap BbName BasicBlock := (((((SpecMap.empty.insert ⟨mkName 0⟩ {
            statements := List.filterMap (fun (x : LocalName × Nat) =>
              if ($key).cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
              [(⟨mkName ptrId⟩ : LocalName), ⟨mkName valId⟩].zipIdx ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]
            terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local curLoc) (some ⟨mkName 1⟩)
            kind := .Regular
          }).2.insert ⟨mkName 1⟩ {
            statements := [.Assign (.Local nextLoc) nextVal]
            terminator := .Intrinsic .AtomicCompareExchange
              [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local curLoc), .Load (.Local nextLoc)]
              (.Local prevLoc) (some ⟨mkName 2⟩)
            kind := .Regular
          }).2.insert ⟨mkName 2⟩ {
            statements := []
            terminator := .Switch eqU8 ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
            kind := .Regular
          }).2.insert ⟨mkName 3⟩ {
            statements := [.Assign (.Local curLoc) (.Load (.Local prevLoc))]
            terminator := .Goto ⟨mkName 1⟩
            kind := .Regular
          }).2.insert ⟨mkName 4⟩ {
            statements := [
              .Assign (.Local ⟨mkName ($pf).ret⟩) (.Load (.Local prevLoc)),
              .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc
            ]
            terminator := .Return
            kind := .Regular
          }).2
          ({ locals := lmap
             args := [⟨mkName ptrId⟩, ⟨mkName valId⟩]
             ret := ⟨mkName ($pf).ret⟩
             calling_convention := ($pf).callingConvention
             blocks := blks
             start := ⟨mkName 0⟩
             implicit_writes := ($pf).implicitWrites } : Function))),
        SpecialOpFunInst $T $bundle $pf ($key).env $fn $sopLit := by
      intro it hvalInt hord hsz hretEq hfn
      subst hvalInt; subst hfn
      refine ⟨by rw [hargs]; rfl, rfl, rfl, rfl, rfl, $localsMap, [ptrTy, .Int it], $retTy, $hloc, $hret, ?_, ?_⟩
      · rw [hargs]; exact ListRel.cons hptr (ListRel.cons hval ListRel.nil)
      · rw [hvalEq, hargs]; simp only [List.map_cons, List.map_nil]
        exact SpecialOpBody.atomicCasLoop $sopLit ptrId valId ptrTy it
          (($pf).locals.foldl (fun m p => max m p.1) 0)
          (match ($sopLit : String) with
            | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local ⟨mkName (($pf).locals.foldl (fun m p => max m p.1) 0 + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
            | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local ⟨mkName (($pf).locals.foldl (fun m p => max m p.1) 0 + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
            | "atomic:xchg" => .Load (.Local ⟨mkName valId⟩)
            | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local ⟨mkName (($pf).locals.foldl (fun m p => max m p.1) 0 + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
            | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (($pf).locals.foldl (fun m p => max m p.1) 0 + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
            | _ => .BinOp (.Int .BitXor) (.Load (.Local ⟨mkName (($pf).locals.foldl (fun m p => max m p.1) 0 + 1)⟩)) (.Load (.Local ⟨mkName valId⟩)))
          (by simp only [eq_self_iff_true, true_or, or_true]) hargs rfl hretEq hord hsz rfl rfl
    rcases hc : ($key).env.constArgs with _ | ⟨ord, _ | _⟩ <;>
      rw [hc] at h <;> dsimp only at h
    · split at h <;> try (cases h; done)
      cases hvt : valTy with
      | Int it =>
        rw [hvt] at h; dsimp only at h
        split at h <;> try (cases h; done)
        rename_i hsz
        split at h <;> try (cases h; done)
        rename_i hne; simp only [Bool.not_eq_true, bne_iff_ne, ne_eq, Classical.not_not] at hne
        split at h <;> (cases h; exact finishCas it hvt (Or.inl hc) hsz hne rfl)
      | _ => rw [hvt] at h; cases h
    · split at h <;> try (cases h; done)
      rename_i hbad
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hbad
      split at h <;>
      · split at h <;> try (cases h; done)
        cases hvt : valTy with
        | Int it =>
          rw [hvt] at h; dsimp only at h
          split at h <;> try (cases h; done)
          rename_i hsz
          split at h <;> try (cases h; done)
          rename_i hne; simp only [Bool.not_eq_true, bne_iff_ne, ne_eq, Classical.not_not] at hne
          split at h <;> (cases h; exact finishCas it hvt (Or.inr ⟨ord, hc, hbad⟩) hsz hne rfl)
        | _ => rw [hvt] at h; cases h
    · cases h
  · cases h))

local macro "close_cx_tail" T:term "," valTy:term "," sopLit:term "," finishCx:term "," hord:term : tactic => `(tactic| (
  intro hcx
  cases hvt : $valTy with
  | Int it =>
    rw [hvt] at hcx; dsimp only at hcx
    rcases hsz : checkAtomicSize? $T (.Int it) $sopLit with err | ⟨⟩ <;>
      rw [hsz] at hcx <;> dsimp only at hcx
    · cases hcx
    · exact $finishCx it hvt $hord hsz (Prod.mk.inj (Except.ok.inj hcx)).1.symm
  | _ => rw [hvt] at hcx; cases hcx))

local macro "close_atomic_cx" T:term "," bundle:term "," sopLit:term "," pf:term "," key:term "," fn:term "," localsMap:term "," hloc:term "," retTy:term "," hret:term : tactic => `(tactic| (
  intro hbaseArgs hvalEq h
  rcases hargs : ($pf).args with _ | ⟨ptrId, _ | ⟨oldId, _ | ⟨newId, _ | _⟩⟩⟩ <;>
    simp only [hargs, List.map_cons, List.map_nil] at h
  · cases h
  · cases h
  · cases h
  · rw [hargs] at hbaseArgs hvalEq
    simp only [List.map_cons, List.map_nil] at hvalEq
    rcases hbaseArgs with _ | ⟨hptr, htl⟩
    rcases htl with _ | ⟨hold, htl2⟩
    rcases htl2 with _ | ⟨hnew, hnil⟩
    cases hnil
    rename_i ptrTy valTy newTy _
    have finishCx : ∀ (it : IntType) (hvalInt : valTy = .Int it)
        (hord : ($key).env.constArgs = [] ∨
          ∃ succ fail, ($key).env.constArgs = [succ, fail] ∧ 0 ≤ succ ∧ succ ≤ 4 ∧ (fail = 0 ∨ fail = 2 ∨ fail = 4))
        (hsz : checkAtomicSize? $T (.Int it) $sopLit = .ok ())
        (hfn : $fn = (
          let maxLid := ($pf).locals.foldl (fun m p => max m p.1) 0
          let prevLoc : LocalName := ⟨mkName (maxLid + 1)⟩
          let lmap := (($localsMap).insert prevLoc (.Int it)).2
          let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local ⟨mkName oldId⟩))
          let tupElems : List ValueExpr := (fun (r : Ty) => match r with
            | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local prevLoc)]
            | _ => [.Load (.Local prevLoc), okExpr]) $retTy
          let blks : SpecMap BbName BasicBlock := ((SpecMap.empty.insert ⟨mkName 0⟩ {
            statements := List.filterMap (fun (x : LocalName × Nat) =>
              if ($key).cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
              [(⟨mkName ptrId⟩ : LocalName), ⟨mkName oldId⟩, ⟨mkName newId⟩].zipIdx ++ [.StorageLive prevLoc]
            terminator := .Intrinsic .AtomicCompareExchange
              [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName oldId⟩), .Load (.Local ⟨mkName newId⟩)]
              (.Local prevLoc) (some ⟨mkName 1⟩)
            kind := .Regular
          }).2.insert ⟨mkName 1⟩ {
            statements := [
              .Assign (.Local ⟨mkName ($pf).ret⟩) (.Tuple tupElems $retTy),
              .StorageDead prevLoc
            ]
            terminator := .Return
            kind := .Regular
          }).2
          ({ locals := lmap
             args := [⟨mkName ptrId⟩, ⟨mkName oldId⟩, ⟨mkName newId⟩]
             ret := ⟨mkName ($pf).ret⟩
             calling_convention := ($pf).callingConvention
             blocks := blks
             start := ⟨mkName 0⟩
             implicit_writes := ($pf).implicitWrites } : Function))),
        SpecialOpFunInst $T $bundle $pf ($key).env $fn $sopLit := by
      intro it hvalInt hord hsz hfn
      subst hvalInt; subst hfn
      refine ⟨by rw [hargs]; rfl, rfl, rfl, rfl, rfl, $localsMap, [ptrTy, .Int it, newTy], $retTy, $hloc, $hret, ?_, ?_⟩
      · rw [hargs]; exact ListRel.cons hptr (ListRel.cons hold (ListRel.cons hnew ListRel.nil))
      · rw [hvalEq, hargs]; simp only [List.map_cons, List.map_nil]
        exact SpecialOpBody.atomicCompareExchange $sopLit ptrId oldId newId ptrTy it newTy _ _ (by simp) hargs rfl hord hsz rfl rfl
    rcases hc : ($key).env.constArgs with _ | ⟨succ, _ | ⟨fail, _ | _⟩⟩ <;>
      rw [hc] at h <;> dsimp only at h
    · rw [ite_eq_right_of_eq_false _ _ (by decide)] at h
      by_cases hsopw : ($sopLit == "atomic:cxchgweak") = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsopw)] at h
        revert h; close_cx_tail $T, valTy, $sopLit, finishCx, (Or.inl hc)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsopw)] at h
        revert h; close_cx_tail $T, valTy, $sopLit, finishCx, (Or.inl hc)
    · cases h
    · split at h <;> try (cases h; done)
      rename_i hbad
      have hord1 : 0 ≤ succ ∧ succ ≤ 4 := Classical.byContradiction fun h1 =>
        hbad ((Bool.or_eq_true _ _).mpr (Or.inl ((Bool.not_eq_true' _).mpr
          (Bool.and_eq_false_iff.mpr (by
            rw [decide_eq_false_iff_not, decide_eq_false_iff_not]; omega)))))
      have hord2 : fail = 0 ∨ fail = 2 ∨ fail = 4 := Classical.byContradiction fun h2 => by
        have hf0 : (fail == 0) = false := beq_false_of_ne (fun e => h2 (Or.inl e))
        have hf2 : (fail == 2) = false := beq_false_of_ne (fun e => h2 (Or.inr (Or.inl e)))
        have hf4 : (fail == 4) = false := beq_false_of_ne (fun e => h2 (Or.inr (Or.inr e)))
        exact hbad ((Bool.or_eq_true _ _).mpr
          (Or.inr ((Bool.not_eq_true' _).mpr (Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨hf0, hf2⟩, hf4⟩))))
      have hordOk : ($key).env.constArgs = [] ∨
          ∃ s f, ($key).env.constArgs = [s, f] ∧ 0 ≤ s ∧ s ≤ 4 ∧ (f = 0 ∨ f = 2 ∨ f = 4) :=
        Or.inr ⟨succ, fail, hc, hord1.1, hord1.2, hord2⟩
      by_cases hweak : (succ != 4 || fail != 4) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hweak)] at h
        by_cases hsopw : ($sopLit == "atomic:cxchgweak") = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsopw)] at h
          revert h; close_cx_tail $T, valTy, $sopLit, finishCx, hordOk
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsopw)] at h
          revert h; close_cx_tail $T, valTy, $sopLit, finishCx, hordOk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hweak)] at h
        by_cases hsopw : ($sopLit == "atomic:cxchgweak") = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsopw)] at h
          revert h; close_cx_tail $T, valTy, $sopLit, finishCx, hordOk
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsopw)] at h
          revert h; close_cx_tail $T, valTy, $sopLit, finishCx, hordOk
    · cases h
  · cases h))

private theorem instantiateSpecialOp?_cx_branch {T : Type} [Target T] {bundle : PolyBundle}
    {pf : PolyFunction} {key : MonoKey} {localsMap : SpecMap LocalName Ty}
    {sop : String} {st st' : MonoState} {fn : Function}
    (hcyc : key.cyclicNoRetagArgs = [])
    (hloc : PolyLocalsWf T bundle key.env pf localsMap)
    (hnd : ¬((sop == "needs_drop" || sop.startsWith "needs_drop:") = true))
    (hsop : sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak")
    (h : instantiateSpecialOp? T bundle pf key localsMap sop st = .ok (fn, st')) :
    SpecialOpFunInst T bundle pf key.env fn sop := by
  unfold instantiateSpecialOp? at h
  try dsimp (config := { zeta := false }) only at h
  have htmp1 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := htmp1
  have htmp2 := except_bind_ok h; clear h; obtain ⟨argTys, hargTys, h⟩ := htmp2
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  have hbaseArgs := specialOp_argLocs_rel hargTys
  cases hret : localsMap.get ⟨mkName pf.ret⟩ with
  | none => rw [hret] at h; cases h
  | some retTy =>
    rw [hret] at h; dsimp only at h
    have hvalEq : (List.filterMap (fun (x : LocalName × Nat) =>
        if key.cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
        ((pf.args.map (fun l => (⟨mkName l⟩ : LocalName))).zipIdx)) =
        pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true) := by
      rw [hcyc]
      have hfm := zipIdx_filterMap_none_filter (pf.args.map (fun l => (⟨mkName l⟩ : LocalName)))
        (fun l => Statement.Validate (.Local l) true)
      rw [List.map_map] at hfm
      exact hfm
    have hivsk : ¬((sop == "is_val_statically_known") = true) := by
      rcases hsop with rfl | rfl <;> decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hivsk)] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at h
    rcases hsop with hsop | hsop <;> subst hsop <;> try dsimp only at h
    · revert hbaseArgs hvalEq h; close_atomic_cx T, bundle, "atomic:cxchg", pf, key, fn, localsMap, hloc, retTy, hret
    · revert hbaseArgs hvalEq h; close_atomic_cx T, bundle, "atomic:cxchgweak", pf, key, fn, localsMap, hloc, retTy, hret

private theorem instantiateSpecialOp?_cas_branch {T : Type} [Target T] {bundle : PolyBundle}
    {pf : PolyFunction} {key : MonoKey} {localsMap : SpecMap LocalName Ty}
    {sop : String} {st st' : MonoState} {fn : Function}
    (hcyc : key.cyclicNoRetagArgs = [])
    (hloc : PolyLocalsWf T bundle key.env pf localsMap)
    (hnd : ¬((sop == "needs_drop" || sop.startsWith "needs_drop:") = true))
    (hsop : sop = "atomic:xadd" ∨ sop = "atomic:xsub" ∨ sop = "atomic:xchg" ∨
      sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor")
    (h : instantiateSpecialOp? T bundle pf key localsMap sop st = .ok (fn, st')) :
    SpecialOpFunInst T bundle pf key.env fn sop := by
  unfold instantiateSpecialOp? at h
  try dsimp (config := { zeta := false }) only at h
  have htmp1 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := htmp1
  have htmp2 := except_bind_ok h; clear h; obtain ⟨argTys, hargTys, h⟩ := htmp2
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  have hbaseArgs := specialOp_argLocs_rel hargTys
  cases hret : localsMap.get ⟨mkName pf.ret⟩ with
  | none => rw [hret] at h; cases h
  | some retTy =>
    rw [hret] at h; dsimp only at h
    have hvalEq : (List.filterMap (fun (x : LocalName × Nat) =>
        if key.cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
        ((pf.args.map (fun l => (⟨mkName l⟩ : LocalName))).zipIdx)) =
        pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true) := by
      rw [hcyc]
      have hfm := zipIdx_filterMap_none_filter (pf.args.map (fun l => (⟨mkName l⟩ : LocalName)))
        (fun l => Statement.Validate (.Local l) true)
      rw [List.map_map] at hfm
      exact hfm
    have hivsk : ¬((sop == "is_val_statically_known") = true) := by
      rcases hsop with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hivsk)] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at h
    rcases hsop with hsop | hsop | hsop | hsop | hsop | hsop <;> subst hsop <;> try dsimp only at h
    · revert hbaseArgs hvalEq h; close_atomic_cas T, bundle, "atomic:xadd", pf, key, fn, localsMap, hloc, retTy, hret
    · revert hbaseArgs hvalEq h; close_atomic_cas T, bundle, "atomic:xsub", pf, key, fn, localsMap, hloc, retTy, hret
    · revert hbaseArgs hvalEq h; close_atomic_cas T, bundle, "atomic:xchg", pf, key, fn, localsMap, hloc, retTy, hret
    · revert hbaseArgs hvalEq h; close_atomic_cas T, bundle, "atomic:or", pf, key, fn, localsMap, hloc, retTy, hret
    · revert hbaseArgs hvalEq h; close_atomic_cas T, bundle, "atomic:and", pf, key, fn, localsMap, hloc, retTy, hret
    · revert hbaseArgs hvalEq h; close_atomic_cas T, bundle, "atomic:xor", pf, key, fn, localsMap, hloc, retTy, hret

theorem instantiateSpecialOp?_sound {T : Type} [Target T] {bundle : PolyBundle}
    {pf : PolyFunction} {key : MonoKey} {localsMap : SpecMap LocalName Ty}
    {sop : String} {st st' : MonoState} {fn : Function}
    (hcyc : key.cyclicNoRetagArgs = [])
    (hloc : PolyLocalsWf T bundle key.env pf localsMap)
    (h : instantiateSpecialOp? T bundle pf key localsMap sop st = .ok (fn, st')) :
    SpecialOpFunInst T bundle pf key.env fn sop := by
  have h0 := h
  unfold instantiateSpecialOp? at h
  try dsimp (config := { zeta := false }) only at h
  have htmp1 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := htmp1
  have htmp2 := except_bind_ok h; clear h; obtain ⟨argTys, hargTys, h⟩ := htmp2
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  have hbaseArgs := specialOp_argLocs_rel hargTys
  cases hret : localsMap.get ⟨mkName pf.ret⟩ with
  | none => rw [hret] at h; cases h
  | some retTy =>
    rw [hret] at h; dsimp only at h
    have hvalEq : (List.filterMap (fun (x : LocalName × Nat) =>
        if key.cyclicNoRetagArgs.contains x.2 then none else some (Statement.Validate (.Local x.1) true))
        ((pf.args.map (fun l => (⟨mkName l⟩ : LocalName))).zipIdx)) =
        pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true) := by
      rw [hcyc]
      have hfm := zipIdx_filterMap_none_filter (pf.args.map (fun l => (⟨mkName l⟩ : LocalName)))
        (fun l => Statement.Validate (.Local l) true)
      rw [List.map_map] at hfm
      exact hfm
    by_cases hivsk : (sop == "is_val_statically_known") = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hivsk)] at h
      have hsopEq : sop = "is_val_statically_known" := beq_iff_eq.mp hivsk
      subst hsopEq
      cases h
      refine ⟨rfl, rfl, rfl, rfl, rfl, localsMap, argTys, retTy, hloc, hret, hbaseArgs, ?_⟩
      rw [hvalEq]
      exact SpecialOpBody.isValStaticallyKnown
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hivsk)] at h
      by_cases hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at h
        cases hhd : key.env.tyArgs.head? with
        | none => rw [hhd] at h; cases h
        | some tyArg =>
          rw [hhd] at h; dsimp only at h
          let destructIdx? : Option Nat :=
            if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
          have hndSpec : ∃ needsDropVal,
              fn = {
                locals := localsMap
                args := pf.args.map (fun l => ⟨mkName l⟩)
                ret := ⟨mkName pf.ret⟩
                calling_convention := pf.callingConvention
                blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
                  statements := (pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)) ++
                    [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool needsDropVal) .Bool)]
                  terminator := .Return
                  kind := .Regular
                }).2
                start := ⟨mkName 0⟩
                implicit_writes := pf.implicitWrites
              } ∧
              (match destructIdx?.bind (key.env.traitArgs[·]?) with
               | some dRef =>
                 destructRefNeedsDrop? T bundle dRef = .ok needsDropVal ∨
                 (∃ err tid assocs isCopyClone,
                   destructRefNeedsDrop? T bundle dRef = .error err ∧
                   dRef = .Builtin tid assocs isCopyClone ∧
                   !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false)
               | none =>
                 !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false) := by
            cases hdest : destructIdx?.bind (key.env.traitArgs[·]?) with
            | some dRef =>
              rw [hdest] at h; dsimp only at h
              cases hdr : destructRefNeedsDrop? T bundle dRef with
              | ok b =>
                rw [hdr] at h
                have heq := except_pure_ok_eq h; cases heq
                exact ⟨b, by rw [hvalEq], Or.inl hdr⟩
              | error err =>
                rw [hdr] at h
                cases hd : dRef with
                | Builtin tid assocs isCopyClone =>
                  rw [hd] at h hdr; dsimp only at h
                  by_cases hk : (!tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty) = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at h
                    have heq := except_pure_ok_eq h; cases heq
                    simp only [Bool.and_eq_true] at hk
                    exact ⟨false, by rw [hvalEq], Or.inr ⟨err, tid, assocs, isCopyClone, hdr, rfl, hk.1, hk.2, rfl⟩⟩
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at h; cases h
                | _ => rw [hd] at h; cases h
            | none =>
              rw [hdest] at h; dsimp only at h
              by_cases hk : (!tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at h
                have heq := except_pure_ok_eq h; cases heq
                simp only [Bool.and_eq_true] at hk
                exact ⟨false, by rw [hvalEq], hk.1, hk.2, rfl⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at h; cases h
          rcases hndSpec with ⟨needsDropVal, hfnEq, hndCond⟩
          subst hfnEq
          refine ⟨rfl, rfl, rfl, rfl, rfl, localsMap, argTys, retTy, hloc, hret, hbaseArgs, ?_⟩
          exact SpecialOpBody.needsDrop sop tyArg needsDropVal hnd hhd hndCond
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at h
        by_cases hcx1 : sop = "atomic:cxchg"
        · exact instantiateSpecialOp?_cx_branch hcyc hloc hnd (Or.inl hcx1) h0
        by_cases hcx2 : sop = "atomic:cxchgweak"
        · exact instantiateSpecialOp?_cx_branch hcyc hloc hnd (Or.inr hcx2) h0
        by_cases hcas1 : sop = "atomic:xadd"
        · exact instantiateSpecialOp?_cas_branch hcyc hloc hnd (Or.inl hcas1) h0
        by_cases hcas2 : sop = "atomic:xsub"
        · exact instantiateSpecialOp?_cas_branch hcyc hloc hnd (Or.inr (Or.inl hcas2)) h0
        by_cases hcas3 : sop = "atomic:xchg"
        · exact instantiateSpecialOp?_cas_branch hcyc hloc hnd (Or.inr (Or.inr (Or.inl hcas3))) h0
        by_cases hcas4 : sop = "atomic:or"
        · exact instantiateSpecialOp?_cas_branch hcyc hloc hnd (Or.inr (Or.inr (Or.inr (Or.inl hcas4)))) h0
        by_cases hcas5 : sop = "atomic:and"
        · exact instantiateSpecialOp?_cas_branch hcyc hloc hnd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcas5))))) h0
        by_cases hcas6 : sop = "atomic:xor"
        · exact instantiateSpecialOp?_cas_branch hcyc hloc hnd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcas6))))) h0
        split at h
        · -- assert_zero_valid
          cases hhd : key.env.tyArgs.head? with
          | none => rw [hhd] at h; cases h
          | some tyArg =>
            rw [hhd] at h; dsimp only at h
            by_cases hpo : tyArg.isPointeeOnly = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hpo)] at h; cases h
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hpo)] at h
              have hpoF : tyArg.isPointeeOnly = false := Bool.eq_false_iff.mpr hpo
              cases hzv : tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree with
              | none => rw [hzv] at h; cases h
              | some zeroValid =>
                rw [hzv] at h; dsimp only at h
                have heq := except_pure_ok_eq h; cases heq
                refine ⟨rfl, rfl, rfl, rfl, rfl, localsMap, argTys, retTy, hloc, hret, hbaseArgs, ?_⟩
                rw [hvalEq]
                exact SpecialOpBody.assertZeroValid tyArg zeroValid hhd hpoF hzv
        · -- assert_inhabited
          cases hhd : key.env.tyArgs.head? with
          | none => rw [hhd] at h; cases h
          | some tyArg =>
            rw [hhd] at h; dsimp only at h
            by_cases hpo : tyArg.isPointeeOnly = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hpo)] at h; cases h
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hpo)] at h
              have hpoF : tyArg.isPointeeOnly = false := Bool.eq_false_iff.mpr hpo
              have heq := except_pure_ok_eq h; cases heq
              refine ⟨rfl, rfl, rfl, rfl, rfl, localsMap, argTys, retTy, hloc, hret, hbaseArgs, ?_⟩
              rw [hvalEq]
              exact SpecialOpBody.assertInhabited tyArg _ hhd hpoF rfl
        · -- atomic:fence
          rcases hc : key.env.constArgs with _ | ⟨ord, _ | _⟩ <;> rw [hc] at h <;> dsimp only at h
          · have heq := except_pure_ok_eq h; cases heq
            refine ⟨rfl, rfl, rfl, rfl, rfl, localsMap, argTys, retTy, hloc, hret, hbaseArgs, ?_⟩
            rw [hvalEq]
            exact SpecialOpBody.atomicFence (Or.inl hc)
          · by_cases hbad : (!(ord == 1 || ord == 2 || ord == 3 || ord == 4)) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at h; cases h
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at h
              have heq := except_pure_ok_eq h; cases heq
              simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hbad
              refine ⟨rfl, rfl, rfl, rfl, rfl, localsMap, argTys, retTy, hloc, hret, hbaseArgs, ?_⟩
              rw [hvalEq]
              exact SpecialOpBody.atomicFence (Or.inr ⟨ord, hc, by omega⟩)
          · cases h
        · revert hbaseArgs hvalEq h; close_atomic_load T, bundle, pf, key, fn, localsMap, hloc, retTy, hret
        · revert hbaseArgs hvalEq h; close_atomic_store T, bundle, pf, key, fn, localsMap, hloc, retTy, hret
        · exact absurd rfl hcas1
        · exact absurd rfl hcas2
        · exact absurd rfl hcas3
        · exact absurd rfl hcas4
        · exact absurd rfl hcas5
        · exact absurd rfl hcas6
        · exact absurd rfl hcx1
        · exact absurd rfl hcx2
        · -- default unsupported
          cases h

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
    PolyLocalsWf T bundle env pf resLocals.1 ∧
    PolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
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
    · intro _ _ h; rw [specMap_get_empty_none] at h; cases h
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

local macro "solve_warn_sameNonWarn" pid:term "," s0:term : tactic => `(tactic| (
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

local macro "solve_instantiatePolyLocals?_step" hfor:ident : tactic => `(tactic| (
  refine instantiatePolyLocals?_step_wf _ (fun x a b hs => ?_) $hfor
  try dsimp only at hs
  split at hs <;> try (cases hs; done)
  rename_i r hr
  by_cases hne : (r.poTree != PointeeOnlyTree.plain) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hs
    cases hs
    refine ⟨r, _, hr, ?_, by rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]⟩
    solve_warn_sameNonWarn x.snd, a.snd.snd
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hs
    cases hs
    refine ⟨r, _, hr, ?_, by rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]⟩
    solve_warn_sameNonWarn x.snd, a.snd.snd))

theorem instantiatePolyFunction?_specialOp_sound {T : Type} [Target T] {bundle : PolyBundle}
    {pf : PolyFunction} {env : MonoEnv} {sop : String} {st st' : MonoState} {fn : Function}
    (hsop : pf.specialOp? = some sop)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env } st = .ok (fn, st')) :
    SpecialOpFunInst T bundle pf env fn sop := by
  unfold instantiatePolyFunction? at h
  simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  rw [hsop] at h
  dsimp only at h
  have htmp1 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := htmp1
  have htmp2 := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := htmp2
  simp only [Except.bind] at hforLocals
  have hlocAll : PolyLocalsWf T bundle env pf resLocals.1 ∧
      PolyLocalTreesWf T bundle env pf resLocals.2.1 ∧
      SameNonWarn st resLocals.2.2 := by
    solve_instantiatePolyLocals?_step hforLocals
  exact instantiateSpecialOp?_sound rfl hlocAll.1 h

/-- Extract a full `SpecialOpFunInst` relational body spec from `FunInst.specialOp`. -/
theorem FunInst.asSpecialOp {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function} {sop : String}
    (h : FunInst T bundle prog tbl pf env fn) (hsop : pf.specialOp? = some sop) :
    SpecialOpFunInst T bundle pf env fn sop := by
  cases h with
  | standard hsop' _ _ _ => rw [hsop] at hsop'; cases hsop'
  | promoted hsop' _ _ => rw [hsop] at hsop'; cases hsop'
  | specialOp sop' hsop' hwit =>
    rw [hsop] at hsop'
    cases hsop'
    rcases hwit with ⟨st0, st1, hinst, _⟩
    exact instantiatePolyFunction?_specialOp_sound hsop hinst

end SpecialOpSection

/-! ## Section 2: `DynDispatchTrampolineInst`, `CalleeInst.asDynDispatchTrampoline`, & `TermInst.asCallDynByValTrampoline` -/

section DynDispatchSection

private theorem list_forIn_except_yield_eq_foldl {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    ForIn.forIn (m := Except String) xs init (fun x acc => Except.ok (ForInStep.yield (f acc x))) =
      Except.ok (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f init x)

/-- Cache key for `st.dynTrampolines`: `(vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy)`. -/
abbrev DynTrampolineCacheKey := Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty

/-- Provenance of `(vtableTraitId, slotIdx, superSlotPath)` matching `Monomorphize.lean:2545-2588`. -/
def DynDispatchSlotSpec (bundle : PolyBundle) (tid : Nat) (td : PolyTraitDecl)
    (dynTys : List ResolvedTy) (methodId : Nat) (dynSuperPath : List Nat)
    (vtableTraitId slotIdx : Nat) (superSlotPath : List (Nat × Nat)) : Prop :=
  ((td.langItem == some "Destruct" && methodId == 0) = true ∧
    ∃ dyn0 vtd tn,
      dynTys[0]? = some dyn0 ∧
      dyn0.pointee.layout = .TraitObject tn ∧
      tn = ⟨mkName vtd.id⟩ ∧
      bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) = some vtd ∧
      vtd.dropSlot? = some slotIdx ∧
      (match vtd.vtableMethodSlots with
       | some slots => slots.contains slotIdx = true
       | none => (List.range vtd.methods.length).contains slotIdx = true) ∧
      vtableTraitId = vtd.id ∧
      superSlotPath = []) ∨
  ((td.langItem == some "Destruct" && methodId == 0) = false ∧
    td.vtableMethodMap.find? (fun p => p.1 == methodId) = some (methodId, slotIdx) ∧
    ((vtableTraitId = tid ∧ superSlotPath = [] ∧
      (match dynTys[0]? with
       | some dyn0 =>
         match dyn0.pointee.layout with
         | .TraitObject tn => tn = ⟨mkName tid⟩ ∧ dynSuperPath.isEmpty = true
         | _ => True
       | none => True)) ∨
     (∃ dyn0 tn vtd,
       dynTys[0]? = some dyn0 ∧
       dyn0.pointee.layout = .TraitObject tn ∧
       !(tn == ⟨mkName tid⟩ && dynSuperPath.isEmpty) = true ∧
       bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) = some vtd ∧
       (if !dynSuperPath.isEmpty then
          resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid
        else
          findSuperTraitSlotPath? bundle vtd.id tid) = some superSlotPath ∧
       vtableTraitId = vtd.id)))

/-- Pure structural specification of the trampoline `Function` generated by
    `internDynDispatchTrampoline?` for both direct dispatch (`superSlotPath = []`)
    and supertrait chain dispatch (`superSlotPath ≠ []`), including `findMonoDynLeafPath?`,
    `upcastLeafDynTy?`, and `rebuildMonoSmartPtrExpr` provenance. -/
def DynDispatchTrampolineBody (vtableTraitId tid slotIdx : Nat) (superSlotPath : List (Nat × Nat))
    (effArgTys : List Ty) (retTy : Ty) (abi : CallingConvention) (fn : Function) : Prop :=
  ∃ (baseLocals : SpecMap LocalName Ty) (argLocs : List LocalName),
    (baseLocals, argLocs) = effArgTys.zipIdx.foldl
      (fun (acc : SpecMap LocalName Ty × List LocalName) p =>
        ((acc.1.insert ⟨mkName (p.2 + 1)⟩ p.1).2, acc.2 ++ [⟨mkName (p.2 + 1)⟩]))
      ((SpecMap.empty.insert ⟨mkName 0⟩ retTy).2, []) ∧
    fn.args = argLocs ∧
    fn.ret = ⟨mkName 0⟩ ∧
    fn.calling_convention = abi ∧
    fn.start = ⟨mkName 0⟩ ∧
    fn.implicit_writes = false ∧
    ∃ (recvTy : Ty) (leafPath : List Nat) (leafTy : Ty),
      effArgTys[0]? = some recvTy ∧
      ((recvTy = .Ptr (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧ leafPath = [] ∧ leafTy = recvTy) ∨
       findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) recvTy = some (leafPath, leafTy)) ∧
      let leafPlace := leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (.Local ⟨mkName 1⟩)
      let leafPtrVal : ValueExpr := match leafTy with
        | .Ptr _ => .Load leafPlace
        | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) (.Load leafPlace)
        | _ => .Load leafPlace
      let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
      (superSlotPath = [] →
        fn.locals = baseLocals ∧
        fn.blocks = ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := argLocs.map fun l => .Validate (.Local l) true
          terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) recvMeta)
            abi (argLocs.map fun l => .ByValue (.Load (.Local l))) (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := []
          terminator := .Return
          kind := .Regular
        }).2) ∧
      (superSlotPath ≠ [] →
        ∃ (upcastLeafTy : Ty) (upcastLeafExpr upcastRecvExpr : ValueExpr) (upcastRecvTy : Ty)
          (chainLocals : SpecMap LocalName Ty) (chainBlks : SpecMap BbName BasicBlock)
          (curVtExpr : ValueExpr) (vtLocs : List LocalName),
          (chainLocals, chainBlks, curVtExpr, vtLocs) = superSlotPath.zipIdx.foldl
            (fun (acc : SpecMap LocalName Ty × SpecMap BbName BasicBlock × ValueExpr × List LocalName) step =>
              let stepSlot := step.1.1
              let nextTraitId := step.1.2
              let i := step.2
              let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
              let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
              let lmap' := (acc.1.insert vtLoc vtLocTy).2
              let stepStmts : List Statement :=
                (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++
                [.StorageLive vtLoc]
              let stepBb : BasicBlock := {
                statements := stepStmts
                terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) acc.2.2.1) .Rust []
                  (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
                kind := .Regular
              }
              (lmap', (acc.2.1.insert ⟨mkName i⟩ stepBb).2, .Load (.Local vtLoc), acc.2.2.2 ++ [vtLoc]))
            (baseLocals, SpecMap.empty, recvMeta, []) ∧
          upcastLeafDynTy? ⟨mkName tid⟩ leafTy = some upcastLeafTy ∧
          ((∃ upt, upcastLeafTy = .Ptr upt ∧
              upcastLeafExpr = .BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr) ∨
           (∃ upt pat, upcastLeafTy = .PatternedPrim (.Ptr upt) pat ∧
              upcastLeafExpr = .UnOp (.Cast (.Transmute upcastLeafTy))
                (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))) ∧
          rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩) recvTy leafPath upcastLeafExpr upcastLeafTy =
            .ok (upcastRecvExpr, upcastRecvTy) ∧
          fn.locals = chainLocals ∧
          let callBbIdx := superSlotPath.length
          let retBbIdx := callBbIdx + 1
          let callBb : BasicBlock := {
            statements := []
            terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr) abi
              (.ByValue upcastRecvExpr :: (argLocs.drop 1).map fun l => .ByValue (.Load (.Local l)))
              (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
            kind := .Regular
          }
          let retBb : BasicBlock := {
            statements := vtLocs.map fun l => .StorageDead l
            terminator := .Return
            kind := .Regular
          }
          fn.blocks = ((chainBlks.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2)

/-- Direct-dispatch block and locals lookup extraction from `DynDispatchTrampolineBody`. -/
theorem DynDispatchTrampolineBody.direct_blocks {vtableTraitId tid slotIdx : Nat}
    {effArgTys : List Ty} {retTy : Ty} {abi : CallingConvention} {fn : Function}
    (h : DynDispatchTrampolineBody vtableTraitId tid slotIdx [] effArgTys retTy abi fn) :
    ∃ (baseLocals : SpecMap LocalName Ty) (argLocs : List LocalName)
      (recvTy : Ty) (leafPath : List Nat) (leafTy : Ty),
      (baseLocals, argLocs) = effArgTys.zipIdx.foldl
        (fun (acc : SpecMap LocalName Ty × List LocalName) p =>
          ((acc.1.insert ⟨mkName (p.2 + 1)⟩ p.1).2, acc.2 ++ [⟨mkName (p.2 + 1)⟩]))
        ((SpecMap.empty.insert ⟨mkName 0⟩ retTy).2, []) ∧
      fn.locals = baseLocals ∧
      fn.args = argLocs ∧
      fn.ret = ⟨mkName 0⟩ ∧
      fn.calling_convention = abi ∧
      fn.start = ⟨mkName 0⟩ ∧
      fn.implicit_writes = false ∧
      effArgTys[0]? = some recvTy ∧
      ((recvTy = .Ptr (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧ leafPath = [] ∧ leafTy = recvTy) ∨
       findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) recvTy = some (leafPath, leafTy)) ∧
      (let leafPlace := leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (.Local ⟨mkName 1⟩)
       let leafPtrVal : ValueExpr := match (leafTy : Ty) with
         | Ty.Ptr _ => .Load leafPlace
         | Ty.PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) (.Load leafPlace)
         | _ => .Load leafPlace
       let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
       fn.blocks.get ⟨mkName 0⟩ = some {
         statements := argLocs.map fun l => .Validate (.Local l) true
         terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) recvMeta)
           abi (argLocs.map fun l => .ByValue (.Load (.Local l))) (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
         kind := .Regular
       } ∧
       fn.blocks.get ⟨mkName 1⟩ = some {
         statements := []
         terminator := .Return
         kind := .Regular
       }) := by
  rcases h with ⟨baseLocals, argLocs, hfold, hargs, hret, habi, hstart, himp,
    recvTy, leafPath, leafTy, hrecv, hleaf, hdir, _⟩
  rcases hdir rfl with ⟨hloc, hblks⟩
  refine ⟨baseLocals, argLocs, recvTy, leafPath, leafTy, hfold, hloc, hargs, hret, habi, hstart, himp,
    hrecv, hleaf, ?_, ?_⟩
  · rw [hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ :=
      fun h => (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  · rw [hblks, specMap_get_insert_self]

/-- Supertrait-chain block and locals lookup extraction from `DynDispatchTrampolineBody`
    for `superSlotPath ≠ []`. -/
theorem DynDispatchTrampolineBody.chain_blocks {vtableTraitId tid slotIdx : Nat}
    {superSlotPath : List (Nat × Nat)}
    {effArgTys : List Ty} {retTy : Ty} {abi : CallingConvention} {fn : Function}
    (h : DynDispatchTrampolineBody vtableTraitId tid slotIdx superSlotPath effArgTys retTy abi fn)
    (hne : superSlotPath ≠ []) :
    ∃ (baseLocals : SpecMap LocalName Ty) (argLocs : List LocalName)
      (recvTy : Ty) (leafPath : List Nat) (leafTy : Ty)
      (upcastLeafTy : Ty) (upcastLeafExpr upcastRecvExpr : ValueExpr) (upcastRecvTy : Ty)
      (chainLocals : SpecMap LocalName Ty) (chainBlks : SpecMap BbName BasicBlock)
      (curVtExpr : ValueExpr) (vtLocs : List LocalName),
      (baseLocals, argLocs) = effArgTys.zipIdx.foldl
        (fun (acc : SpecMap LocalName Ty × List LocalName) p =>
          ((acc.1.insert ⟨mkName (p.2 + 1)⟩ p.1).2, acc.2 ++ [⟨mkName (p.2 + 1)⟩]))
        ((SpecMap.empty.insert ⟨mkName 0⟩ retTy).2, []) ∧
      fn.args = argLocs ∧
      fn.ret = ⟨mkName 0⟩ ∧
      fn.calling_convention = abi ∧
      fn.start = ⟨mkName 0⟩ ∧
      fn.implicit_writes = false ∧
      effArgTys[0]? = some recvTy ∧
      ((recvTy = .Ptr (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧ leafPath = [] ∧ leafTy = recvTy) ∨
       findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) recvTy = some (leafPath, leafTy)) ∧
      (let leafPlace := leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (.Local ⟨mkName 1⟩)
       let leafPtrVal : ValueExpr := match (leafTy : Ty) with
         | Ty.Ptr _ => .Load leafPlace
         | Ty.PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) (.Load leafPlace)
         | _ => .Load leafPlace
       let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
       (chainLocals, chainBlks, curVtExpr, vtLocs) = superSlotPath.zipIdx.foldl
         (fun (acc : SpecMap LocalName Ty × SpecMap BbName BasicBlock × ValueExpr × List LocalName) step =>
           let stepSlot := step.1.1
           let nextTraitId := step.1.2
           let i := step.2
           let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
           let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
           let lmap' := (acc.1.insert vtLoc vtLocTy).2
           let stepStmts : List Statement :=
             (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++
             [.StorageLive vtLoc]
           let stepBb : BasicBlock := {
             statements := stepStmts
             terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) acc.2.2.1) .Rust []
               (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
             kind := .Regular
           }
           (lmap', (acc.2.1.insert ⟨mkName i⟩ stepBb).2, .Load (.Local vtLoc), acc.2.2.2 ++ [vtLoc]))
         (baseLocals, SpecMap.empty, recvMeta, []) ∧
       upcastLeafDynTy? ⟨mkName tid⟩ leafTy = some upcastLeafTy ∧
       ((∃ upt, upcastLeafTy = .Ptr upt ∧
           upcastLeafExpr = .BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr) ∨
        (∃ upt pat, upcastLeafTy = .PatternedPrim (.Ptr upt) pat ∧
           upcastLeafExpr = .UnOp (.Cast (.Transmute upcastLeafTy))
             (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))) ∧
       rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩) recvTy leafPath upcastLeafExpr upcastLeafTy =
         .ok (upcastRecvExpr, upcastRecvTy) ∧
       fn.locals = chainLocals ∧
       (let callBbIdx := superSlotPath.length
        let retBbIdx := callBbIdx + 1
        let callBb : BasicBlock := {
          statements := []
          terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr) abi
            (.ByValue upcastRecvExpr :: (argLocs.drop 1).map fun l => .ByValue (.Load (.Local l)))
            (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
          kind := .Regular
        }
        let retBb : BasicBlock := {
          statements := vtLocs.map fun l => .StorageDead l
          terminator := .Return
          kind := .Regular
        }
        fn.blocks = ((chainBlks.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2 ∧
        fn.blocks.get ⟨mkName retBbIdx⟩ = some retBb)) := by
  rcases h with ⟨baseLocals, argLocs, hfold, hargs, hret, habi, hstart, himp,
    recvTy, leafPath, leafTy, hrecv, hleaf, _, hchain⟩
  rcases hchain hne with ⟨upcastLeafTy, upcastLeafExpr, upcastRecvExpr, upcastRecvTy,
    chainLocals, chainBlks, curVtExpr, vtLocs, hcfold, hupTy, hupExpr, hreb, hloc, hblks⟩
  refine ⟨baseLocals, argLocs, recvTy, leafPath, leafTy, upcastLeafTy, upcastLeafExpr, upcastRecvExpr,
    upcastRecvTy, chainLocals, chainBlks, curVtExpr, vtLocs, hfold, hargs, hret, habi, hstart, himp,
    hrecv, hleaf, hcfold, hupTy, hupExpr, hreb, hloc, hblks, ?_⟩
  rw [hblks, specMap_get_insert_self]

/-- Full relational specification of a dynamic-dispatch trampoline produced by
    `internDynDispatchTrampoline?`, preserving slot, receiver leaf, upcast, and ABI provenance. -/
structure DynDispatchTrampolineInst (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (rawRecvTy? : Option PtrType) (fn : Function) : Prop where
  spec :
    ∃ td msig dynSelfTys argTys retTy vtableTraitId slotIdx superSlotPath rawRecvTy effArgTys abi,
      findTraitDecl? bundle tid = .ok td ∧
      td.methodSigs[methodId]? = some (some msig) ∧
      DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtableTraitId slotIdx superSlotPath ∧
      dynSelfTys = (if dynTys.isEmpty then
        [{ ty := .TraitObject ⟨mkName tid⟩
           pointee := {
             layout := .TraitObject ⟨mkName tid⟩
             inhabited := true
             unsafe_cells := .TraitObject
             freeze := td.impliedFreeze
             unpin := td.impliedUnpin
           } }] else dynTys) ∧
      (let dynEnv : MonoEnv := {
        tyArgs := dynSelfTys ++ mCallTys
        constArgs := dynConsts ++ mCallConsts
        traitArgs := mCallTrs
        selfTraitRef? := some (.Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)
      }
      msig.inputs.mapM (resolvePolyTy? T bundle dynEnv) = .ok argTys ∧
      resolvePolyTy? T bundle dynEnv msig.output = .ok retTy) ∧
      argTys[0]? = some rawRecvTy ∧
      (((∃ tn, rawRecvTy = .TraitObject tn) ∧
        rawRecvTy? = some (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧
        effArgTys = .Ptr (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) :: argTys.drop 1) ∨
       ((∀ tn, rawRecvTy ≠ .TraitObject tn) ∧
        rawRecvTy? = none ∧
        effArgTys = argTys ∧
        ∃ lp lt, findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) rawRecvTy = some (lp, lt))) ∧
      (abi = msig.abi ∨
        ∃ methodId' msig',
          td.methodSigs[methodId']? = some (some msig') ∧
          msig'.abi = abi ∧
          ((td.langItem == some "Destruct" && methodId' == 0) = true ∨
           td.vtableMethodMap.find? (fun p => p.1 == methodId') = some (methodId', slotIdx))) ∧
      DynDispatchTrampolineBody vtableTraitId tid slotIdx superSlotPath effArgTys retTy abi fn

/-- Well-formedness invariant on `st.dynTrampolines`: every cached trampoline entry in
    `st.dynTrampolines` resolves in `prog.functions` to a function matching its cache key
    and a method ABI of trait `tid` at `slotIdx`. -/
def DynTrampolineCacheWf (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (st : MonoState) : Prop :=
  ∀ vtTid tid slotIdx superSlotPath effArgTys retTy nm,
    ((vtTid, tid, slotIdx, superSlotPath, effArgTys, retTy), nm) ∈ st.dynTrampolines →
    ∃ fn abi, prog.functions.get nm = some fn ∧
      DynDispatchTrampolineBody vtTid tid slotIdx superSlotPath effArgTys retTy abi fn ∧
      (∃ td methodId msig,
        findTraitDecl? bundle tid = .ok td ∧
        td.methodSigs[methodId]? = some (some msig) ∧
        msig.abi = abi ∧
        ((td.langItem == some "Destruct" && methodId == 0) = true ∨
         td.vtableMethodMap.find? (fun p => p.1 == methodId) = some (methodId, slotIdx)))

/-- Table-level well-formedness invariant on `tbl.dynTrampoline`: every cache key in
    `tbl.dynTrampoline` resolves in `prog.functions` to a function matching its cache key
    and a method ABI of trait `tid` at `slotIdx`. -/
def DynTrampolineTableWf (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) : Prop :=
  ∀ vtTid tid slotIdx superSlotPath effArgTys retTy fnName,
    tbl.dynTrampoline vtTid tid slotIdx superSlotPath effArgTys retTy = some fnName →
    ∃ fn abi, prog.functions.get fnName = some fn ∧
      DynDispatchTrampolineBody vtTid tid slotIdx superSlotPath effArgTys retTy abi fn ∧
      (∃ td methodId msig,
        findTraitDecl? bundle tid = .ok td ∧
        td.methodSigs[methodId]? = some (some msig) ∧
        msig.abi = abi ∧
        ((td.langItem == some "Destruct" && methodId == 0) = true ∨
         td.vtableMethodMap.find? (fun p => p.1 == methodId) = some (methodId, slotIdx)))

theorem DynTrampolineCacheWf.of_empty {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {st : MonoState}
    (h : st.dynTrampolines = []) : DynTrampolineCacheWf T bundle prog st := by
  intro vtTid tid slotIdx superSlotPath effArgTys retTy nm hmem
  rw [h] at hmem
  cases hmem

theorem DynTrampolineTableWf.of_ofState {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {st : MonoState} {reachGlobals : List Nat}
    (hwf : DynTrampolineCacheWf T bundle prog st) :
    DynTrampolineTableWf T bundle prog (MonoTables.ofState st reachGlobals) := by
  intro vtTid tid slotIdx superSlotPath effArgTys retTy fnName htbl
  change (st.dynTrampolines.reverse.find?
    (fun p => p.1 == (vtTid, tid, slotIdx, superSlotPath, effArgTys, retTy))).map Prod.snd = some fnName at htbl
  cases hfind : st.dynTrampolines.reverse.find?
      (fun p => p.1 == (vtTid, tid, slotIdx, superSlotPath, effArgTys, retTy)) with
  | none => rw [hfind] at htbl; cases htbl
  | some p =>
    rw [hfind] at htbl
    simp only [Option.map_some, Option.some.injEq] at htbl
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    rcases p with ⟨k, v⟩
    dsimp only at htbl hpred
    subst hpred
    rw [← htbl]
    exact hwf vtTid tid slotIdx superSlotPath effArgTys retTy v hmem

private theorem list_find?_fst_beq {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {k k0 : α} {v : β} (h : xs.find? (fun p => p.1 == k) = some (k0, v)) :
    (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.find?_cons] at h
    cases hpx : (x.1 == k) with
    | true =>
      rw [hpx] at h; cases h
      have hkeq : k0 = k := beq_iff_eq.mp hpx
      rw [← hkeq]
      exact List.Mem.head _
    | false =>
      rw [hpx] at h
      exact List.Mem.tail _ (ih h)

private def DynTrampolineStepResult (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st0 st1 : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType) : Prop :=
  ∃ td msig dynSelfTys argTys retTy vtableTraitId slotIdx superSlotPath rawRecvTy effArgTys,
    findTraitDecl? bundle tid = .ok td ∧
    td.methodSigs[methodId]? = some (some msig) ∧
    DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtableTraitId slotIdx superSlotPath ∧
    dynSelfTys = (if dynTys.isEmpty then
      [{ ty := .TraitObject ⟨mkName tid⟩
         pointee := {
           layout := .TraitObject ⟨mkName tid⟩
           inhabited := true
           unsafe_cells := .TraitObject
           freeze := td.impliedFreeze
           unpin := td.impliedUnpin
         } }] else dynTys) ∧
    (let dynEnv : MonoEnv := {
      tyArgs := dynSelfTys ++ mCallTys
      constArgs := dynConsts ++ mCallConsts
      traitArgs := mCallTrs
      selfTraitRef? := some (.Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)
    }
    msig.inputs.mapM (resolvePolyTy? T bundle dynEnv) = .ok argTys ∧
    resolvePolyTy? T bundle dynEnv msig.output = .ok retTy) ∧
    argTys[0]? = some rawRecvTy ∧
    (((∃ tn, rawRecvTy = .TraitObject tn) ∧
      rawRecvTy? = some (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧
      effArgTys = .Ptr (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) :: argTys.drop 1) ∨
     ((∀ tn, rawRecvTy ≠ .TraitObject tn) ∧
      rawRecvTy? = none ∧
      effArgTys = argTys ∧
      ∃ lp lt, findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) rawRecvTy = some (lp, lt))) ∧
    let k : DynTrampolineCacheKey := (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy)
    ((st1 = st0 ∧ st0.dynTrampolines.find? (fun p => p.1 == k) = some (k, fnName) ∧ (k, fnName) ∈ st0.dynTrampolines) ∨
     (∃ fn0,
       st0.dynTrampolines.find? (fun p => p.1 == k) = none ∧
       fnName = ⟨mkName st0.nextFnId⟩ ∧
       st1.nextFnId = st0.nextFnId + 1 ∧
       st1.functions = (st0.functions.insert fnName fn0).2 ∧
       st1.dynTrampolines = (k, fnName) :: st0.dynTrampolines ∧
       (st1.vtables = st0.vtables ∧ st1.nextVTableId = st0.nextVTableId ∧
         st1.builtinSizedVTables = st0.builtinSizedVTables ∧
         st1.vtableAssigned = st0.vtableAssigned ∧ st1.synthVTables = st0.synthVTables) ∧
       DynDispatchTrampolineBody vtableTraitId tid slotIdx superSlotPath effArgTys retTy msig.abi fn0))

local macro "dyn_tramp_after_self" st0:term "," tid:term "," vtableTraitId:term "," slotIdx:term "," superSlotPath:term "," msig:term "," hmsigOpt:term "," td:term "," htd:term "," hslotSpec:term "," hdynSelfEq:term : tactic => `(tactic| (
  intro h
  obtain ⟨argTys, hargTys, h⟩ := except_bind_ok h
  obtain ⟨retTy, hretTy, h⟩ := except_bind_ok h
  cases hrecv0 : argTys[0]? with
  | none => rw [hrecv0] at h; cases h
  | some rawRecvTy =>
    rw [hrecv0] at h
    try dsimp (config := { zeta := false }) only at h
    split at h
    · try dsimp (config := { zeta := false }) only at h
      try rw [pure_bind] at h
      cases hfind : ($st0).dynTrampolines.find? (fun p => p.1 ==
          ($vtableTraitId, $tid, $slotIdx, $superSlotPath,
            (.Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)) :: argTys.drop 1), retTy)) with
      | some cached =>
        rw [hfind] at h
        have hpred := List.find?_some hfind
        simp only [beq_iff_eq] at hpred
        rcases cached with ⟨ck, nm⟩
        dsimp only at hpred
        subst hpred
        have heq := Except.ok.inj h
        have hfnEq := (Prod.mk.inj heq).1
        have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
        refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _,
          (.Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)) :: argTys.drop 1),
          $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
          Or.inl ⟨⟨_, rfl⟩, hrvEq.symm, rfl⟩, Or.inl ⟨hstEq.symm, ?_, ?_⟩⟩
        · rw [← hfnEq]; exact hfind
        · rw [← hfnEq]; exact list_find?_fst_beq hfind
      | none =>
        rw [hfind] at h
        obtain ⟨res5, h5, h⟩ := except_bind_ok h
        obtain ⟨res6, h6, h⟩ := except_bind_ok h
        simp (config := { zeta := false }) only [pure, Except.pure] at h5 h6
        rw [list_forIn_except_yield_eq_foldl] at h5 h6
        have h5' : _ = res5 := Except.ok.inj h5
        have h6' : _ = res6 := Except.ok.inj h6
        by_cases hisEmpty : ($superSlotPath).isEmpty = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hisEmpty)] at h
          have hnil : $superSlotPath = [] := List.isEmpty_iff.mp hisEmpty
          have heq := Except.ok.inj h
          have hfnEq := (Prod.mk.inj heq).1
          have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
          try dsimp only at hstEq
          refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _,
            (.Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)) :: argTys.drop 1),
            $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
            Or.inl ⟨⟨_, rfl⟩, hrvEq.symm, rfl⟩,
            Or.inr ⟨_, hfind, hfnEq.symm, by rw [← hstEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
          refine ⟨res5.1, res5.2, ?_, rfl, rfl, rfl, rfl, rfl, _, [],
            .Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)), rfl,
            Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
          · rw [← h5']; try rfl
          · intro _
            try rw [hnil] at h6'
            try rw [hnil]
            try dsimp only at h6'
            cases h6'
            exact ⟨rfl, rfl⟩
          · intro hne; exact absurd hnil hne
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hisEmpty)] at h
          first
          | exact absurd rfl hisEmpty
          | (try dsimp (config := { zeta := false }) only at h
             cases hup : upcastLeafDynTy? ⟨mkName $tid⟩ (.Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩))) with
             | none =>
               rw [hup] at h
               simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
               cases h
             | some upcastLeafTy =>
               rw [hup] at h
               dsimp (config := { zeta := false }) only at h
               cases upcastLeafTy with
               | Ptr upt =>
                 dsimp (config := { zeta := false }) only at h
                 try rw [pure_bind] at h
                 obtain ⟨upPair, hreb, h⟩ := except_bind_ok h
                 try rw [pure_bind] at h
                 have heq := Except.ok.inj h
                 have hfnEq := (Prod.mk.inj heq).1
                 have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
                 have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
                 try dsimp only at hstEq
                 refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _,
                   (.Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)) :: argTys.drop 1),
                   $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
                   Or.inl ⟨⟨_, rfl⟩, hrvEq.symm, rfl⟩,
                   Or.inr ⟨_, hfind, hfnEq.symm, by rw [← hstEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
                 refine ⟨res5.1, res5.2, ?_, rfl, rfl, rfl, rfl, rfl, _, [],
                   .Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)), rfl,
                   Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
                 · rw [← h5']; try rfl
                 · intro hnil; rw [hnil] at hisEmpty; exact absurd rfl hisEmpty
                 · intro _
                   refine ⟨.Ptr upt, _, upPair.1, upPair.2, res6.1, res6.2.1, res6.2.2.1, res6.2.2.2,
                     by rw [← h6']; try rfl, hup, Or.inl ⟨upt, rfl, rfl⟩, hreb, rfl, ?_⟩
                   rw [ite_eq_right_of_eq_false _ _ (eq_false hisEmpty)]; try rfl
               | PatternedPrim inner pat =>
                 cases inner with
                 | Ptr upt =>
                   dsimp (config := { zeta := false }) only at h
                   try rw [pure_bind] at h
                   obtain ⟨upPair, hreb, h⟩ := except_bind_ok h
                   try rw [pure_bind] at h
                   have heq := Except.ok.inj h
                   have hfnEq := (Prod.mk.inj heq).1
                   have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
                   have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
                   try dsimp only at hstEq
                   refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _,
                     (.Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)) :: argTys.drop 1),
                     $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
                     Or.inl ⟨⟨_, rfl⟩, hrvEq.symm, rfl⟩,
                     Or.inr ⟨_, hfind, hfnEq.symm, by rw [← hstEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
                   refine ⟨res5.1, res5.2, ?_, rfl, rfl, rfl, rfl, rfl, _, [],
                     .Ptr (.Raw (.VTablePointer ⟨mkName $vtableTraitId⟩)), rfl,
                     Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
                   · rw [← h5']; try rfl
                   · intro hnil; rw [hnil] at hisEmpty; exact absurd rfl hisEmpty
                   · intro _
                     refine ⟨.PatternedPrim (.Ptr upt) pat, _, upPair.1, upPair.2, res6.1, res6.2.1, res6.2.2.1, res6.2.2.2,
                       by rw [← h6']; try rfl, hup, Or.inr ⟨upt, pat, rfl, rfl⟩, hreb, rfl, ?_⟩
                     rw [ite_eq_right_of_eq_false _ _ (eq_false hisEmpty)]; try rfl
                 | _ =>
                   simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                   cases h
               | _ =>
                 simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                 cases h)
    · rename_i hnotTo
      try dsimp (config := { zeta := false }) only at h
      cases hleaf : findMonoDynLeafPath? (.VTablePointer ⟨mkName $vtableTraitId⟩) rawRecvTy with
      | none =>
        rw [hleaf] at h
        simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        cases h
      | some lpair =>
        rcases lpair with ⟨lp, lt⟩
        rw [hleaf] at h
        try dsimp (config := { zeta := false }) only at h
        try rw [pure_bind] at h
        cases hfind : ($st0).dynTrampolines.find? (fun p => p.1 ==
            ($vtableTraitId, $tid, $slotIdx, $superSlotPath, argTys, retTy)) with
        | some cached =>
          rw [hfind] at h
          have hpred := List.find?_some hfind
          simp only [beq_iff_eq] at hpred
          rcases cached with ⟨ck, nm⟩
          dsimp only at hpred
          subst hpred
          have heq := Except.ok.inj h
          have hfnEq := (Prod.mk.inj heq).1
          have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
          refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _, argTys,
            $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
            Or.inr ⟨hnotTo, hrvEq.symm, rfl, lp, lt, hleaf⟩, Or.inl ⟨hstEq.symm, ?_, ?_⟩⟩
          · rw [← hfnEq]; exact hfind
          · rw [← hfnEq]; exact list_find?_fst_beq hfind
        | none =>
          rw [hfind] at h
          obtain ⟨res5, h5, h⟩ := except_bind_ok h
          obtain ⟨res6, h6, h⟩ := except_bind_ok h
          simp (config := { zeta := false }) only [pure, Except.pure] at h5 h6
          rw [list_forIn_except_yield_eq_foldl] at h5 h6
          have h5' : _ = res5 := Except.ok.inj h5
          have h6' : _ = res6 := Except.ok.inj h6
          by_cases hisEmpty : ($superSlotPath).isEmpty = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hisEmpty)] at h
            have hnil : $superSlotPath = [] := List.isEmpty_iff.mp hisEmpty
            have heq := Except.ok.inj h
            have hfnEq := (Prod.mk.inj heq).1
            have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
            have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
            try dsimp only at hstEq
            refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _, argTys,
              $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
              Or.inr ⟨hnotTo, hrvEq.symm, rfl, lp, lt, hleaf⟩,
              Or.inr ⟨_, hfind, hfnEq.symm, by rw [← hstEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
            refine ⟨res5.1, res5.2, ?_, rfl, rfl, rfl, rfl, rfl, rawRecvTy, lp, lt, hrecv0, Or.inr hleaf, ?_, ?_⟩
            · rw [← h5']; try rfl
            · intro _
              try rw [hnil] at h6'
              try rw [hnil]
              try dsimp only at h6'
              cases h6'
              exact ⟨rfl, rfl⟩
            · intro hne; exact absurd hnil hne
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hisEmpty)] at h
            first
            | exact absurd rfl hisEmpty
            | (try dsimp (config := { zeta := false }) only at h
               cases hup : upcastLeafDynTy? ⟨mkName $tid⟩ lt with
               | none =>
                 rw [hup] at h
                 simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                 cases h
               | some upcastLeafTy =>
                 rw [hup] at h
                 dsimp (config := { zeta := false }) only at h
                 cases upcastLeafTy with
                 | Ptr upt =>
                   dsimp (config := { zeta := false }) only at h
                   try rw [pure_bind] at h
                   obtain ⟨upPair, hreb, h⟩ := except_bind_ok h
                   try rw [pure_bind] at h
                   have heq := Except.ok.inj h
                   have hfnEq := (Prod.mk.inj heq).1
                   have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
                   have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
                   try dsimp only at hstEq
                   refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _, argTys,
                     $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
                     Or.inr ⟨hnotTo, hrvEq.symm, rfl, lp, lt, hleaf⟩,
                     Or.inr ⟨_, hfind, hfnEq.symm, by rw [← hstEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
                   refine ⟨res5.1, res5.2, ?_, rfl, rfl, rfl, rfl, rfl, rawRecvTy, lp, lt, hrecv0, Or.inr hleaf, ?_, ?_⟩
                   · rw [← h5']; try rfl
                   · intro hnil; rw [hnil] at hisEmpty; exact absurd rfl hisEmpty
                   · intro _
                     refine ⟨.Ptr upt, _, upPair.1, upPair.2, res6.1, res6.2.1, res6.2.2.1, res6.2.2.2,
                       by rw [← h6']; try rfl, hup, Or.inl ⟨upt, rfl, rfl⟩, hreb, rfl, ?_⟩
                     rw [ite_eq_right_of_eq_false _ _ (eq_false hisEmpty)]; try rfl
                 | PatternedPrim inner pat =>
                   cases inner with
                   | Ptr upt =>
                     dsimp (config := { zeta := false }) only at h
                     try rw [pure_bind] at h
                     obtain ⟨upPair, hreb, h⟩ := except_bind_ok h
                     try rw [pure_bind] at h
                     have heq := Except.ok.inj h
                     have hfnEq := (Prod.mk.inj heq).1
                     have hrvEq := (Prod.mk.inj (Prod.mk.inj heq).2).1
                     have hstEq := (Prod.mk.inj (Prod.mk.inj heq).2).2
                     try dsimp only at hstEq
                     refine ⟨$td, $msig, _, argTys, retTy, $vtableTraitId, $slotIdx, $superSlotPath, _, argTys,
                       $htd, $hmsigOpt, $hslotSpec, $hdynSelfEq, ⟨hargTys, hretTy⟩, hrecv0,
                       Or.inr ⟨hnotTo, hrvEq.symm, rfl, lp, lt, hleaf⟩,
                       Or.inr ⟨_, hfind, hfnEq.symm, by rw [← hstEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq, ← hfnEq], by rw [← hstEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
                     refine ⟨res5.1, res5.2, ?_, rfl, rfl, rfl, rfl, rfl, rawRecvTy, lp, lt, hrecv0, Or.inr hleaf, ?_, ?_⟩
                     · rw [← h5']; try rfl
                     · intro hnil; rw [hnil] at hisEmpty; exact absurd rfl hisEmpty
                     · intro _
                       refine ⟨.PatternedPrim (.Ptr upt) pat, _, upPair.1, upPair.2, res6.1, res6.2.1, res6.2.2.1, res6.2.2.2,
                         by rw [← h6']; try rfl, hup, Or.inr ⟨upt, pat, rfl, rfl⟩, hreb, rfl, ?_⟩
                       rw [ite_eq_right_of_eq_false _ _ (eq_false hisEmpty)]; try rfl
                   | _ =>
                     simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                     cases h
                 | _ =>
                   simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                   cases h)))

local macro "dyn_tramp_spec_tail_tac" st0:term "," tid:term "," dynTys:term "," methodId:term "," vtableTraitId:term "," slotIdx:term "," superSlotPath:term "," td:term "," htd:term "," hslotSpec:term : tactic => `(tactic| (
  intro h
  try dsimp only at h
  cases hmsigOpt : ($td).methodSigs[$methodId]? with
  | none => rw [hmsigOpt] at h; cases h
  | some msigOpt =>
    cases msigOpt with
    | none => rw [hmsigOpt] at h; cases h
    | some msig =>
      rw [hmsigOpt] at h; try dsimp (config := { zeta := false }) only at h
      by_cases hde : ($dynTys).isEmpty = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hde)] at h
        try rw [pure_bind] at h
        have hdynSelfEq :
            [{ ty := .TraitObject (⟨mkName $tid⟩ : TraitName)
               pointee := {
                 layout := .TraitObject ⟨mkName $tid⟩
                 inhabited := true
                 unsafe_cells := .TraitObject
                 freeze := ($td).impliedFreeze
                 unpin := ($td).impliedUnpin
               } }] =
            (if ($dynTys).isEmpty then
              [{ ty := .TraitObject ⟨mkName $tid⟩
                 pointee := {
                   layout := .TraitObject ⟨mkName $tid⟩
                   inhabited := true
                   unsafe_cells := .TraitObject
                   freeze := ($td).impliedFreeze
                   unpin := ($td).impliedUnpin
                 } }] else $dynTys) := by simp [hde]
        revert h; dyn_tramp_after_self $st0, $tid, $vtableTraitId, $slotIdx, $superSlotPath, msig, hmsigOpt, $td, $htd, $hslotSpec, hdynSelfEq
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hde)] at h
        try rw [pure_bind] at h
        have hdynSelfEq : $dynTys =
            (if ($dynTys).isEmpty then
              [{ ty := .TraitObject ⟨mkName $tid⟩
                 pointee := {
                   layout := .TraitObject ⟨mkName $tid⟩
                   inhabited := true
                   unsafe_cells := .TraitObject
                   freeze := ($td).impliedFreeze
                   unpin := ($td).impliedUnpin
                 } }] else $dynTys) := by simp [hde]
        revert h; dyn_tramp_after_self $st0, $tid, $vtableTraitId, $slotIdx, $superSlotPath, msig, hmsigOpt, $td, $htd, $hslotSpec, hdynSelfEq))

private theorem internDynDispatchTrampoline?_destruct_cases (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st0 st1 : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (td : PolyTraitDecl)
    (htd : findTraitDecl? bundle tid = .ok td)
    (hcond : (td.langItem == some "Destruct" && methodId == 0) = true)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1)) :
    DynTrampolineStepResult T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
      st0 st1 fnName rawRecvTy? := by
  unfold internDynDispatchTrampoline? at h
  rw [htd] at h
  have htmp := except_bind_ok h; clear h
  obtain ⟨td', htd', h⟩ := htmp
  cases htd'
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ _ jp at h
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
      have h2L := h2
      rw [← Array.find?_toList] at h2L
      have htnEq0 := List.find?_some h2L
      try dsimp only at htnEq0
      have htnEq : tn = ⟨mkName vtd.id⟩ := (beq_iff_eq.mp htnEq0).symm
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
            have h5' : slots.contains dSlot = true := by
              simp only [Bool.not_eq_true, Bool.not_eq_false'] at h5; exact h5
            have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtd.id dSlot [] :=
              Or.inl ⟨hcond, dyn0, vtd, tn, h0, h1, htnEq, h2, h3, by rw [h4]; exact h5', rfl, rfl⟩
            revert h
            dsimp only [jp]
            dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, vtd.id, dSlot, ([] : List (Nat × Nat)), td, htd, hslotSpec
        | none =>
          simp (config := { zeta := false }) only [h4] at h
          by_cases h5 : (!(List.range vtd.methods.length).contains dSlot) = true
          · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
          · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
            have h5' : (List.range vtd.methods.length).contains dSlot = true := by
              simp only [Bool.not_eq_true, Bool.not_eq_false'] at h5; exact h5
            have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtd.id dSlot [] :=
              Or.inl ⟨hcond, dyn0, vtd, tn, h0, h1, htnEq, h2, h3, by rw [h4]; exact h5', rfl, rfl⟩
            revert h
            dsimp only [jp]
            dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, vtd.id, dSlot, ([] : List (Nat × Nat)), td, htd, hslotSpec

private theorem internDynDispatchTrampoline?_method_cases (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st0 st1 : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (td : PolyTraitDecl)
    (htd : findTraitDecl? bundle tid = .ok td)
    (hcond : ¬(td.langItem == some "Destruct" && methodId == 0) = true)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1)) :
    DynTrampolineStepResult T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
      st0 st1 fnName rawRecvTy? := by
  have hcondF : (td.langItem == some "Destruct" && methodId == 0) = false :=
    Bool.eq_false_iff.mpr hcond
  unfold internDynDispatchTrampoline? at h
  rw [htd] at h
  have htmp := except_bind_ok h; clear h
  obtain ⟨td', htd', h⟩ := htmp
  cases htd'
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ _ jp at h
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, Bool.false_eq_true, ↓reduceIte] at h
  cases h0 : td.vtableMethodMap.find? (fun p => p.1 == methodId) with
  | none => simp (config := { zeta := false }) only [h0] at h; cases h
  | some p =>
    simp (config := { zeta := false }) only [h0] at h
    have hpeq : p.1 = methodId :=
      beq_iff_eq.mp (@List.find?_some _ (fun p : Nat × Nat => p.1 == methodId) _ _ h0)
    have hmap : td.vtableMethodMap.find? (fun p => p.1 == methodId) = some (methodId, p.2) := by
      rcases p with ⟨p1, p2⟩
      dsimp only at hpeq
      subst hpeq
      exact h0
    cases h1 : dynTys[0]? with
    | none =>
      simp (config := { zeta := false }) only [h1] at h
      have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath tid p.2 [] :=
        Or.inr ⟨hcondF, hmap, Or.inl ⟨rfl, rfl, by simp [h1]⟩⟩
      revert h; dsimp only [jp]
      dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, tid, p.2, ([] : List (Nat × Nat)), td, htd, hslotSpec
    | some dyn0 =>
      simp (config := { zeta := false }) only [h1] at h
      cases h2 : dyn0.pointee.layout <;>
        simp (config := { zeta := false }) only [h2] at h
      · have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath tid p.2 [] :=
          Or.inr ⟨hcondF, hmap, Or.inl ⟨rfl, rfl, by simp [h1, h2]⟩⟩
        revert h; dsimp only [jp]
        dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, tid, p.2, ([] : List (Nat × Nat)), td, htd, hslotSpec
      · have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath tid p.2 [] :=
          Or.inr ⟨hcondF, hmap, Or.inl ⟨rfl, rfl, by simp [h1, h2]⟩⟩
        revert h; dsimp only [jp]
        dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, tid, p.2, ([] : List (Nat × Nat)), td, htd, hslotSpec
      · rename_i tn
        by_cases h3 : (tn == ({ raw := mkName tid } : TraitName) && dynSuperPath.isEmpty) = true
        · simp (config := { zeta := false }) only [h3, ↓reduceIte] at h
          have h3' := h3
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h3'
          have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath tid p.2 [] :=
            Or.inr ⟨hcondF, hmap, Or.inl ⟨rfl, rfl, by simp [h1, h2]; exact h3'⟩⟩
          revert h; dsimp only [jp]
          dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, tid, p.2, ([] : List (Nat × Nat)), td, htd, hslotSpec
        · simp (config := { zeta := false }) only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have h3F : !(tn == ⟨mkName tid⟩ && dynSuperPath.isEmpty) = true := by
            simp [Bool.eq_false_iff.mpr h3]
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
              have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtd.id p.2 spath :=
                Or.inr ⟨hcondF, hmap, Or.inr ⟨dyn0, tn, vtd, h1, h2, h3F, h4, h5, rfl⟩⟩
              revert h; dsimp only [jp]
              dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, vtd.id, p.2, spath, td, htd, hslotSpec
      · have hslotSpec : DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath tid p.2 [] :=
          Or.inr ⟨hcondF, hmap, Or.inl ⟨rfl, rfl, by simp [h1, h2]⟩⟩
        revert h; dsimp only [jp]
        dyn_tramp_spec_tail_tac st0, tid, dynTys, methodId, tid, p.2, ([] : List (Nat × Nat)), td, htd, hslotSpec

private theorem internDynDispatchTrampoline?_cases (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st0 st1 : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1)) :
    DynTrampolineStepResult T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
      st0 st1 fnName rawRecvTy? := by
  have htd_ex : ∃ td, findTraitDecl? bundle tid = .ok td := by
    unfold internDynDispatchTrampoline? at h
    exact let ⟨td, htd, _⟩ := except_bind_ok h; ⟨td, htd⟩
  obtain ⟨td, htd⟩ := htd_ex
  by_cases hcond : (td.langItem == some "Destruct" && methodId == 0) = true
  · exact internDynDispatchTrampoline?_destruct_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? td htd hcond h
  · exact internDynDispatchTrampoline?_method_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? td htd hcond h

/-- Fresh-allocation soundness for `internDynDispatchTrampoline?`: when a new trampoline is
    allocated (`st1.nextFnId ≠ st0.nextFnId`), its body in `prog.functions` satisfies the full
    `DynDispatchTrampolineInst` spec with exact `fn.calling_convention = msig.abi`. -/
theorem internDynDispatchTrampoline?_fresh_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {st0 st1 : MonoState} {fnName : FnName} {rawRecvTy? : Option PtrType} {fn : Function}
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1))
    (hfresh : st1.nextFnId ≠ st0.nextFnId)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hfn : prog.functions.get fnName = some fn) :
    DynDispatchTrampolineInst T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? rawRecvTy? fn ∧
    (∀ td msig, findTraitDecl? bundle tid = .ok td →
      td.methodSigs[methodId]? = some (some msig) → fn.calling_convention = msig.abi) := by
  rcases internDynDispatchTrampoline?_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? h with
    ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
      htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, hstep⟩
  rcases hstep with ⟨hstEq, _, _⟩ | ⟨fn0, _, _, _, hfuns1, _, _, hbody⟩
  · exfalso; subst hstEq; exact hfresh rfl
  · have hget1 : st1.functions.get fnName = some fn0 := by
      rw [hfuns1, specMap_get_insert_self]
    have hprog0 := hemb.funs_sub fnName fn0 hget1
    rw [hfn] at hprog0
    cases hprog0
    refine ⟨⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys, msig.abi,
      htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, Or.inl rfl, hbody⟩, ?_⟩
    intro td' msig' htd' hmsig'
    rw [htd] at htd'; cases htd'
    rw [hmsig] at hmsig'; cases hmsig'
    rcases hbody with ⟨_, _, _, _, _, hcc, _⟩
    exact hcc

/-- `internDynDispatchTrampoline?` preserves `(st.dynTrampolines.map Prod.fst).Nodup`. -/
theorem internDynDispatchTrampoline?_preserves_nodup {T : Type} [Target T] {bundle : PolyBundle}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {st0 st1 : MonoState} {fnName : FnName} {rawRecvTy? : Option PtrType}
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1))
    (hnodup : (st0.dynTrampolines.map Prod.fst).Nodup) :
    (st1.dynTrampolines.map Prod.fst).Nodup := by
  rcases internDynDispatchTrampoline?_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? h with
    ⟨_, _, _, _, retTy, vtableTraitId, slotIdx, superSlotPath, _, effArgTys,
      _, _, _, _, _, _, _, hstep⟩
  rcases hstep with ⟨hstEq, _, _⟩ | ⟨_, hnone, _, _, _, hdyn1, _, _⟩
  · rw [hstEq]; exact hnodup
  · rw [hdyn1, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hnodup⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨p', hkmem, hkeq⟩
    have hbeq : (p'.1 == (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy)) = true :=
      beq_iff_eq.mpr hkeq
    exact absurd hbeq (List.find?_eq_none.mp hnone p' hkmem)

/-- Cache-preserving step for `DynTrampolineCacheWf`. -/
theorem internDynDispatchTrampoline?_preserves_cacheWf {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {st0 st1 : MonoState} {fnName : FnName} {rawRecvTy? : Option PtrType}
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hwf : DynTrampolineCacheWf T bundle prog st0) :
    DynTrampolineCacheWf T bundle prog st1 := by
  rcases internDynDispatchTrampoline?_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? h with
    ⟨td, msig, _, _, retTy, vtableTraitId, slotIdx, superSlotPath, _, effArgTys,
      htd, hmsig, hslotSpec, _, _, _, _, hstep⟩
  rcases hstep with ⟨hstEq, _, _⟩ | ⟨fn0, _, _, _, hfuns1, hdyn1, _, hbody⟩
  · rw [hstEq]; exact hwf
  · intro vtTid' tid' slotIdx' superSlotPath' effArgTys' retTy' nm hmem
    rw [hdyn1] at hmem
    rcases List.mem_cons.mp hmem with heq | hmem0
    · cases heq
      have hget1 : st1.functions.get fnName = some fn0 := by
        rw [hfuns1, specMap_get_insert_self]
      have hprog0 := hemb.funs_sub fnName fn0 hget1
      refine ⟨fn0, msig.abi, hprog0, hbody, td, methodId, msig, htd, hmsig, rfl, ?_⟩
      rcases hslotSpec with ⟨hcond, _⟩ | ⟨_, hmap, _⟩
      · exact Or.inl hcond
      · exact Or.inr hmap
    · exact hwf vtTid' tid' slotIdx' superSlotPath' effArgTys' retTy' nm hmem0

/-- From `(st0.dynTrampolines.map Prod.fst).Nodup` and `MonoTables.Embedded st1 prog tbl`,
    `internDynDispatchTrampoline?` implies `tbl.dynTrampoline ... = some fnName`. -/
theorem internDynDispatchTrampoline?_mem_table {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {st0 st1 : MonoState} {fnName : FnName} {rawRecvTy? : Option PtrType}
    (hnodup : (st0.dynTrampolines.map Prod.fst).Nodup)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1))
    (hemb : MonoTables.Embedded st1 prog tbl) :
    ∃ td msig dynSelfTys argTys retTy vtableTraitId slotIdx superSlotPath rawRecvTy effArgTys,
      findTraitDecl? bundle tid = .ok td ∧
      td.methodSigs[methodId]? = some (some msig) ∧
      DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtableTraitId slotIdx superSlotPath ∧
      dynSelfTys = (if dynTys.isEmpty then
        [{ ty := .TraitObject ⟨mkName tid⟩
           pointee := {
             layout := .TraitObject ⟨mkName tid⟩
             inhabited := true
             unsafe_cells := .TraitObject
             freeze := td.impliedFreeze
             unpin := td.impliedUnpin
           } }] else dynTys) ∧
      (let dynEnv : MonoEnv := {
        tyArgs := dynSelfTys ++ mCallTys
        constArgs := dynConsts ++ mCallConsts
        traitArgs := mCallTrs
        selfTraitRef? := some (.Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)
      }
      msig.inputs.mapM (resolvePolyTy? T bundle dynEnv) = .ok argTys ∧
      resolvePolyTy? T bundle dynEnv msig.output = .ok retTy) ∧
      argTys[0]? = some rawRecvTy ∧
      (((∃ tn, rawRecvTy = .TraitObject tn) ∧
        rawRecvTy? = some (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧
        effArgTys = .Ptr (.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) :: argTys.drop 1) ∨
       ((∀ tn, rawRecvTy ≠ .TraitObject tn) ∧
        rawRecvTy? = none ∧
        effArgTys = argTys ∧
        ∃ lp lt, findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) rawRecvTy = some (lp, lt))) ∧
      tbl.dynTrampoline vtableTraitId tid slotIdx superSlotPath effArgTys retTy = some fnName := by
  rcases internDynDispatchTrampoline?_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? h with
    ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
      htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, hstep⟩
  refine ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
    htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, ?_⟩
  apply hemb.dyn_sub
  rcases hstep with ⟨hstEq, hfind, _⟩ | ⟨_, hnone, _, _, _, hdyn1, _, _⟩
  · have hrev := (list_find?_reverse_of_find? st0.dynTrampolines hnodup
      (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy) fnName).mp hfind
    rw [hstEq, hrev]
    rfl
  · have hrev := list_find?_reverse_cons st0.dynTrampolines
      (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy) fnName hnone
    rw [hdyn1, hrev]
    rfl

/-- Full cache-aware soundness for `internDynDispatchTrampoline?`: given
    `DynTrampolineCacheWf T bundle prog st0` and `MonoTables.Embedded st1 prog tbl`,
    `prog.functions.get fnName = some fn` satisfies `DynDispatchTrampolineInst` AND
    `st1` preserves `DynTrampolineCacheWf`. -/
theorem internDynDispatchTrampoline?_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {st0 st1 : MonoState} {fnName : FnName} {rawRecvTy? : Option PtrType} {fn : Function}
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, rawRecvTy?, st1))
    (hwf : DynTrampolineCacheWf T bundle prog st0)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hfn : prog.functions.get fnName = some fn) :
    DynDispatchTrampolineInst T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? rawRecvTy? fn ∧
    DynTrampolineCacheWf T bundle prog st1 := by
  have hwf1 := internDynDispatchTrampoline?_preserves_cacheWf h hemb hwf
  rcases internDynDispatchTrampoline?_cases T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 st1 fnName rawRecvTy? h with
    ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
      htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, hstep⟩
  rcases hstep with ⟨_, _, hmem⟩ | ⟨fn0, _, _, _, hfuns1, _, hbody⟩
  · rcases hwf vtableTraitId tid slotIdx superSlotPath effArgTys retTy fnName hmem with
      ⟨fn', abi, hfn', hbody, td', methodId', msig', htd', hmsig', habi, hslot'⟩
    rw [hfn] at hfn'; cases hfn'
    rw [htd] at htd'; cases htd'
    exact ⟨⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys, abi,
      htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, Or.inr ⟨methodId', msig', hmsig', habi, hslot'⟩, hbody⟩, hwf1⟩
  · have hget1 : st1.functions.get fnName = some fn0 := by
      rw [hfuns1, specMap_get_insert_self]
    have hprog0 := hemb.funs_sub fnName fn0 hget1
    rw [hfn] at hprog0
    cases hprog0
    exact ⟨⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys, msig.abi,
      htd, hmsig, hslotSpec, hds, hres, hrecv, hrv, Or.inl rfl, hbody.2⟩, hwf1⟩

/-- Extract `tbl.dynTrampoline ... = some fnName` directly from `CalleeInst.dynDispatch`
    using the `Nodup` witness in `CalleeInst.dynDispatch` (with `rawRecvTy? = none`). -/
theorem CalleeInst.dynDispatch_in_table {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee}
    {fnName : FnName}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    (hc : CalleeInst T bundle prog tbl env callee (some fnName))
    (hres : resolveCalleeFull? T bundle env callee =
      .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)) :
    ∃ td msig dynSelfTys argTys retTy vtableTraitId slotIdx superSlotPath rawRecvTy effArgTys,
      findTraitDecl? bundle tid = .ok td ∧
      td.methodSigs[methodId]? = some (some msig) ∧
      DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtableTraitId slotIdx superSlotPath ∧
      dynSelfTys = (if dynTys.isEmpty then
        [{ ty := .TraitObject ⟨mkName tid⟩
           pointee := {
             layout := .TraitObject ⟨mkName tid⟩
             inhabited := true
             unsafe_cells := .TraitObject
             freeze := td.impliedFreeze
             unpin := td.impliedUnpin
           } }] else dynTys) ∧
      (let dynEnv : MonoEnv := {
        tyArgs := dynSelfTys ++ mCallTys
        constArgs := dynConsts ++ mCallConsts
        traitArgs := mCallTrs
        selfTraitRef? := some (.Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)
      }
      msig.inputs.mapM (resolvePolyTy? T bundle dynEnv) = .ok argTys ∧
      resolvePolyTy? T bundle dynEnv msig.output = .ok retTy) ∧
      argTys[0]? = some rawRecvTy ∧
      (∀ tn, rawRecvTy ≠ .TraitObject tn) ∧
      effArgTys = argTys ∧
      (∃ lp lt, findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) rawRecvTy = some (lp, lt)) ∧
      tbl.dynTrampoline vtableTraitId tid slotIdx superSlotPath effArgTys retTy = some fnName := by
  cases hc with
  | dynDispatch =>
    rename_i _ hres' hwit _
    rw [hres] at hres'
    cases hres'
    rcases hwit with ⟨st0, st1, hnodup, hint, hemb⟩
    rcases internDynDispatchTrampoline?_mem_table hnodup hint hemb with
      ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
        htd, hmsig, hslotSpec, hds, henv, hrecv, hrv, hmemTbl⟩
    rcases hrv with ⟨_, hcontra, _⟩ | ⟨hnot, _, heff, hleaf⟩
    · cases hcontra
    · exact ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
        htd, hmsig, hslotSpec, hds, henv, hrecv, hnot, heff, hleaf, hmemTbl⟩
  | mono =>
    rename_i _ _ hres' _ _
    rw [hres] at hres'; cases hres'
  | builtinCopyClone =>
    rename_i _ _ _ hres' _ _ _
    rw [hres] at hres'; cases hres'
  | staticGlobalGetter =>
    rename_i _ _ _ _ hres' _ _ _ _
    rw [hres] at hres'; cases hres'
  | staticInitAddr =>
    rename_i _ _ hres' _ _ _
    rw [hres] at hres'; cases hres'

/-- Extract `tbl.dynTrampoline ... = some fnName` directly from a `.Call` `TermInst` whose
    callee resolves to `.dynDispatch` (both `TermInst.call` and `TermInst.callDynByVal`). -/
theorem TermInst.callDynByVal_in_table {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {callee : PolyCallee} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {ret : PolyPlaceExpr} {nextOpt unwindOpt : Option Nat}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {fnName : FnName} {mArgs : List ArgumentExpr} {mRet : PlaceExpr}
    (ht : TermInst T bundle prog tbl env
      (.Call callee cc args ret nextOpt unwindOpt)
      (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩))))
    (hres : resolveCalleeFull? T bundle env callee =
      .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)) :
    ∃ (rawRecvTy? : Option PtrType), ∃ td msig dynSelfTys argTys retTy vtableTraitId slotIdx superSlotPath rawRecvTy effArgTys,
      findTraitDecl? bundle tid = .ok td ∧
      td.methodSigs[methodId]? = some (some msig) ∧
      DynDispatchSlotSpec bundle tid td dynTys methodId dynSuperPath vtableTraitId slotIdx superSlotPath ∧
      dynSelfTys = (if dynTys.isEmpty then
        [{ ty := .TraitObject ⟨mkName tid⟩
           pointee := {
             layout := .TraitObject ⟨mkName tid⟩
             inhabited := true
             unsafe_cells := .TraitObject
             freeze := td.impliedFreeze
             unpin := td.impliedUnpin
           } }] else dynTys) ∧
      (let dynEnv : MonoEnv := {
        tyArgs := dynSelfTys ++ mCallTys
        constArgs := dynConsts ++ mCallConsts
        traitArgs := mCallTrs
        selfTraitRef? := some (.Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?)
      }
      msig.inputs.mapM (resolvePolyTy? T bundle dynEnv) = .ok argTys ∧
      resolvePolyTy? T bundle dynEnv msig.output = .ok retTy) ∧
      argTys[0]? = some rawRecvTy ∧
      (((∃ tn, rawRecvTy = .TraitObject tn) ∧
        rawRecvTy? = some (PtrType.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) ∧
        effArgTys = .Ptr (PtrType.Raw (.VTablePointer ⟨mkName vtableTraitId⟩)) :: argTys.drop 1) ∨
       ((∀ tn, rawRecvTy ≠ .TraitObject tn) ∧
        rawRecvTy? = none ∧
        effArgTys = argTys ∧
        ∃ lp lt, findMonoDynLeafPath? (.VTablePointer ⟨mkName vtableTraitId⟩) rawRecvTy = some (lp, lt))) ∧
      tbl.dynTrampoline vtableTraitId tid slotIdx superSlotPath effArgTys retTy = some fnName ∧
      (match rawRecvTy? with
       | none => ListRel (ArgInst T bundle prog tbl env) args mArgs
       | some rrt => ∃ recvPlace rest,
           mArgs = .ByValue (.AddrOf recvPlace rrt) :: rest ∧
           ListRel (ArgInst T bundle prog tbl env) args (.InPlace recvPlace :: rest)) := by
  cases ht with
  | callNoopDestruct =>
    rename_i _ ht0
    cases nextOpt <;> cases ht0
  | call _ _ _ _ _ _ _ _ _ hci hargs _ =>
    rcases CalleeInst.dynDispatch_in_table hci hres with
      ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
        htd, hmsig, hslotSpec, hds, henv, hrecv, hnot, heff, hleaf, hmemTbl⟩
    exact ⟨none, td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath,
      rawRecvTy, effArgTys, htd, hmsig, hslotSpec, hds, henv, hrecv,
      Or.inr ⟨hnot, rfl, heff, hleaf⟩, hmemTbl, hargs⟩
  | callDynByVal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rawRecvTy' _ recvPlace rest _ hres' hwit _ hargs _ =>
    rw [hres] at hres'; cases hres'
    rcases hwit with ⟨st0, st1, hnodup, hint, hemb⟩
    rcases internDynDispatchTrampoline?_mem_table hnodup hint hemb with
      ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath, rawRecvTy, effArgTys,
        htd, hmsig, hslotSpec, hds, henv, hrecv, hrv, hmemTbl⟩
    exact ⟨some rawRecvTy', td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath,
      rawRecvTy, effArgTys, htd, hmsig, hslotSpec, hds, henv, hrecv, hrv, hmemTbl,
      ⟨recvPlace, rest, rfl, hargs⟩⟩

/-- Full table-sound extraction from `CalleeInst.dynDispatch` under `DynTrampolineTableWf`,
    preserving `rawRecvTy? = none`. -/
theorem CalleeInst.asDynDispatchTrampoline {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee}
    {fnName : FnName} {fn : Function}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    (hcal : CalleeInst T bundle prog tbl env callee (some fnName))
    (hres : resolveCalleeFull? T bundle env callee =
      .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?))
    (htbl : DynTrampolineTableWf T bundle prog tbl)
    (hfn : prog.functions.get fnName = some fn) :
    DynDispatchTrampolineInst T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? none fn := by
  rcases CalleeInst.dynDispatch_in_table hcal hres with
    ⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath,
      rawRecvTy, effArgTys, htd, hmsig, hslotSpec, hds, henv, hrecv, hnot, heff, hleaf, hmemTbl⟩
  rcases htbl vtableTraitId tid slotIdx superSlotPath effArgTys retTy fnName hmemTbl with
    ⟨fn', abi, hfn', hbody, td', methodId', msig', htd', hmsig', habi, hslot'⟩
  rw [hfn] at hfn'; cases hfn'
  rw [htd] at htd'; cases htd'
  exact ⟨⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath,
    rawRecvTy, effArgTys, abi, htd, hmsig, hslotSpec, hds, henv, hrecv,
    Or.inr ⟨hnot, rfl, heff, hleaf⟩,
    Or.inr ⟨methodId', msig', hmsig', habi, hslot'⟩, hbody⟩⟩

/-- Full table-sound extraction from `TermInst` `.Call` with `.dynDispatch` callee
    (covering both `TermInst.call` and `TermInst.callDynByVal`) under `DynTrampolineTableWf`,
    correlating `rawRecvTy?` with `mArgs` and `args`. -/
theorem TermInst.asCallDynByValTrampoline {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {callee : PolyCallee} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {ret : PolyPlaceExpr} {nextOpt unwindOpt : Option Nat}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {fnName : FnName} {fn : Function}
    {mArgs : List ArgumentExpr} {mRet : PlaceExpr}
    (ht : TermInst T bundle prog tbl env
      (.Call callee cc args ret nextOpt unwindOpt)
      (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩))))
    (hres : resolveCalleeFull? T bundle env callee =
      .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?))
    (htbl : DynTrampolineTableWf T bundle prog tbl)
    (hfn : prog.functions.get fnName = some fn) :
    ∃ rawRecvTy?,
      DynDispatchTrampolineInst T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? rawRecvTy? fn ∧
      (match rawRecvTy? with
       | none => ListRel (ArgInst T bundle prog tbl env) args mArgs
       | some rrt => ∃ recvPlace rest,
           mArgs = .ByValue (.AddrOf recvPlace rrt) :: rest ∧
           ListRel (ArgInst T bundle prog tbl env) args (.InPlace recvPlace :: rest)) := by
  rcases TermInst.callDynByVal_in_table ht hres with
    ⟨rawRecvTy?, td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath,
      rawRecvTy, effArgTys, htd, hmsig, hslotSpec, hds, henv, hrecv, hrv, hmemTbl, hmArgs⟩
  rcases htbl vtableTraitId tid slotIdx superSlotPath effArgTys retTy fnName hmemTbl with
    ⟨fn', abi, hfn', hbody, td', methodId', msig', htd', hmsig', habi, hslot'⟩
  rw [hfn] at hfn'; cases hfn'
  rw [htd] at htd'; cases htd'
  exact ⟨rawRecvTy?, ⟨⟨td, msig, dynSelfTys, argTys, retTy, vtableTraitId, slotIdx, superSlotPath,
    rawRecvTy, effArgTys, abi, htd, hmsig, hslotSpec, hds, henv, hrecv, hrv,
    Or.inr ⟨methodId', msig', hmsig', habi, hslot'⟩, hbody⟩⟩, hmArgs⟩

end DynDispatchSection

/-! ## Section 3: `VTableContentInst` & VTable Content Extraction -/

section VTableContentSection

instance : Std.OrientedOrd TraitMethodName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [Std.OrientedOrd.eq_swap (a := ar) (b := br)]
    cases compare br ar <;> rfl

instance : Std.LawfulEqOrd TraitMethodName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [Std.ReflOrd.compare_self (a := ar)]
    rfl
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    cases hc : compare ar br with
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h
    | eq => congr 1; exact Std.LawfulEqOrd.eq_of_compare hc

/-- Structural body specification for a supertrait vtable getter produced by `internSuperVTableGetter?`. -/
def SuperVTableGetterBody (superVtName : VTableName) (superTraitId : Nat) (fn : Function) : Prop :=
  let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
  let loc0 : LocalName := ⟨mkName 0⟩
  let bb0 : BbName := ⟨mkName 0⟩
  fn = {
    locals := (SpecMap.empty.insert loc0 retTy).2
    args := []
    ret := loc0
    calling_convention := .Rust
    blocks := (SpecMap.empty.insert bb0 {
      statements := [.Assign (.Local loc0) (.Constant (.VTablePointer superVtName) retTy)]
      terminator := .Return
      kind := .Regular
    }).2
    start := bb0
    implicit_writes := true
  }

/-- Program-level cache invariant for `st.superGetters`: every cached entry points to a function
    in `prog.functions` satisfying `SuperVTableGetterBody`. -/
def SuperGetterCacheWf (prog : Program) (st : MonoState) : Prop :=
  ∀ superVtName superTraitId fnName,
    ((superVtName, superTraitId), fnName) ∈ st.superGetters →
    ∃ fn, prog.functions.get fnName = some fn ∧
      SuperVTableGetterBody superVtName superTraitId fn

theorem SuperGetterCacheWf.of_empty (prog : Program) (st : MonoState)
    (hempty : st.superGetters = []) : SuperGetterCacheWf prog st := by
  intro _ _ _ hmem
  rw [hempty] at hmem
  cases hmem

private theorem internSuperVTableGetter?_mem_superGetters {superVtName : VTableName}
    {superTraitId : Nat} {st0 st1 : MonoState} {fnName : FnName}
    (hint : internSuperVTableGetter? superVtName superTraitId st0 = (fnName, st1)) :
    ((superVtName, superTraitId), fnName) ∈ st1.superGetters := by
  unfold internSuperVTableGetter? at hint
  dsimp only at hint
  split at hint
  · rename_i k _ hfind
    have heq := (Prod.mk.inj hint).1
    have hst := (Prod.mk.inj hint).2
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    have hmem0 := List.mem_of_find?_eq_some hfind
    rw [← hst, ← heq, ← hpred]
    exact hmem0
  · have heq := (Prod.mk.inj hint).1
    have hst := (Prod.mk.inj hint).2
    rw [← hst, ← heq]
    exact List.mem_cons_self ..

/-- Fresh extraction for `internSuperVTableGetter?` (`st1.nextFnId ≠ st0.nextFnId`). -/
theorem internSuperVTableGetter?_fresh_sound {prog : Program} {tbl : MonoTables}
    {superVtName : VTableName} {superTraitId : Nat}
    {st0 st1 : MonoState} {fnName : FnName} {fn : Function}
    (hint : internSuperVTableGetter? superVtName superTraitId st0 = (fnName, st1))
    (hfresh : st1.nextFnId ≠ st0.nextFnId)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hfn : prog.functions.get fnName = some fn) :
    fnName = ⟨mkName st0.nextFnId⟩ ∧ SuperVTableGetterBody superVtName superTraitId fn := by
  unfold internSuperVTableGetter? at hint
  dsimp only at hint
  split at hint
  · have hst := (Prod.mk.inj hint).2
    rw [← hst] at hfresh
    exact absurd rfl hfresh
  · have heq := (Prod.mk.inj hint).1
    have hst := (Prod.mk.inj hint).2
    subst heq
    let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
    let loc0 : LocalName := ⟨mkName 0⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let fn0 : Function := {
      locals := (SpecMap.empty.insert loc0 retTy).2
      args := []
      ret := loc0
      calling_convention := .Rust
      blocks := (SpecMap.empty.insert bb0 {
        statements := [.Assign (.Local loc0) (.Constant (.VTablePointer superVtName) retTy)]
        terminator := .Return
        kind := .Regular
      }).2
      start := bb0
      implicit_writes := true
    }
    have hget : st1.functions.get ⟨mkName st0.nextFnId⟩ = some fn0 := by
      rw [← hst]
      exact specMap_get_insert_self st0.functions ⟨mkName st0.nextFnId⟩ fn0
    have hprog := hemb.funs_sub _ _ hget
    rw [hfn] at hprog
    have hfnEq : fn = fn0 := Option.some.inj hprog
    rw [hfnEq]
    exact ⟨rfl, rfl⟩

/-- Combined cache-hit and cache-miss soundness for `internSuperVTableGetter?`. -/
theorem internSuperVTableGetter?_sound {prog : Program} {tbl : MonoTables}
    {superVtName : VTableName} {superTraitId : Nat}
    {st0 st1 : MonoState} {fnName : FnName}
    (hint : internSuperVTableGetter? superVtName superTraitId st0 = (fnName, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hcache : SuperGetterCacheWf prog st0) :
    (∃ fn, prog.functions.get fnName = some fn ∧
      SuperVTableGetterBody superVtName superTraitId fn) ∧
    SuperGetterCacheWf prog st1 := by
  by_cases hfresh : st1.nextFnId ≠ st0.nextFnId
  · unfold internSuperVTableGetter? at hint
    dsimp only at hint
    split at hint
    · have hst := (Prod.mk.inj hint).2
      rw [← hst] at hfresh
      exact absurd rfl hfresh
    · have heq := (Prod.mk.inj hint).1
      have hst := (Prod.mk.inj hint).2
      subst heq
      let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
      let loc0 : LocalName := ⟨mkName 0⟩
      let bb0 : BbName := ⟨mkName 0⟩
      let fn0 : Function := {
        locals := (SpecMap.empty.insert loc0 retTy).2
        args := []
        ret := loc0
        calling_convention := .Rust
        blocks := (SpecMap.empty.insert bb0 {
          statements := [.Assign (.Local loc0) (.Constant (.VTablePointer superVtName) retTy)]
          terminator := .Return
          kind := .Regular
        }).2
        start := bb0
        implicit_writes := true
      }
      have hget : st1.functions.get ⟨mkName st0.nextFnId⟩ = some fn0 := by
        rw [← hst]
        exact specMap_get_insert_self st0.functions ⟨mkName st0.nextFnId⟩ fn0
      have hprog := hemb.funs_sub _ _ hget
      refine ⟨⟨fn0, hprog, rfl⟩, fun sv stid nm hmem => ?_⟩
      rw [← hst] at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        exact ⟨fn0, hprog, rfl⟩
      · exact hcache sv stid nm htail
  · have hsame : st1 = st0 := by
      unfold internSuperVTableGetter? at hint
      dsimp only at hint
      split at hint
      · exact (Prod.mk.inj hint).2.symm
      · have hst := (Prod.mk.inj hint).2
        exfalso; apply hfresh
        rw [← hst]; exact Nat.ne_of_gt (Nat.lt_succ_self _)
    subst hsame
    have hmem := internSuperVTableGetter?_mem_superGetters hint
    exact ⟨hcache superVtName superTraitId fnName hmem, hcache⟩

/-- Every key present in `st.vtables` and every vtable name in `st`'s vtable caches
    was allocated below `st.nextVTableId`. -/
def VtBelow (st : MonoState) : Prop :=
  (∀ vtName vt, st.vtables.get vtName = some vt →
    ∃ id, id < st.nextVTableId ∧ vtName = ⟨mkName id⟩) ∧
  (∀ k vtName, (k, vtName) ∈ st.builtinSizedVTables →
    ∃ id, id < st.nextVTableId ∧ vtName = ⟨mkName id⟩) ∧
  (∀ k vtName, (k, vtName) ∈ st.vtableAssigned →
    ∃ id, id < st.nextVTableId ∧ vtName = ⟨mkName id⟩) ∧
  (∀ k vtName, (k, vtName) ∈ st.synthVTables →
    ∃ id, id < st.nextVTableId ∧ vtName = ⟨mkName id⟩)

theorem VtBelow.of_empty (st : MonoState)
    (hvt : st.vtables = SpecMap.empty)
    (hb : st.builtinSizedVTables = [])
    (hv : st.vtableAssigned = [])
    (hs : st.synthVTables = []) : VtBelow st := by
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
  · rw [hvt] at h; cases h
  · rw [hb] at h; cases h
  · rw [hv] at h; cases h
  · rw [hs] at h; cases h

private structure VtMonotone (s0 s1 : MonoState) : Prop where
  next_le : s0.nextVTableId ≤ s1.nextVTableId
  below : VtBelow s0 → VtBelow s1
  vt_sub : VtBelow s0 → s1.nextVTableId ≤ UInt32.size →
    ∀ vtName vt, s0.vtables.get vtName = some vt → s1.vtables.get vtName = some vt
  vt_range : ∀ vtName vt, s1.vtables.get vtName = some vt →
    (∃ vt0, s0.vtables.get vtName = some vt0 ∧ vt0 = vt) ∨
    ∃ id, s0.nextVTableId ≤ id ∧ id < s1.nextVTableId ∧ vtName = ⟨mkName id⟩
  builtin_range : ∀ k vtName, (k, vtName) ∈ s1.builtinSizedVTables →
    (k, vtName) ∈ s0.builtinSizedVTables ∨
    ∃ id, s0.nextVTableId ≤ id ∧ id < s1.nextVTableId ∧ vtName = ⟨mkName id⟩
  vtAssigned_range : ∀ k vtName, (k, vtName) ∈ s1.vtableAssigned →
    (k, vtName) ∈ s0.vtableAssigned ∨
    ∃ id, s0.nextVTableId ≤ id ∧ id < s1.nextVTableId ∧ vtName = ⟨mkName id⟩
  synth_range : ∀ k vtName, (k, vtName) ∈ s1.synthVTables →
    (k, vtName) ∈ s0.synthVTables ∨
    ∃ id, s0.nextVTableId ≤ id ∧ id < s1.nextVTableId ∧ vtName = ⟨mkName id⟩

private theorem VtMonotone.refl (s : MonoState) : VtMonotone s s where
  next_le := Nat.le_refl _
  below h := h
  vt_sub _ _ _ _ h := h
  vt_range _ _ h := Or.inl ⟨_, h, rfl⟩
  builtin_range _ _ h := Or.inl h
  vtAssigned_range _ _ h := Or.inl h
  synth_range _ _ h := Or.inl h

private theorem VtMonotone.trans {s0 s1 s2 : MonoState}
    (h01 : VtMonotone s0 s1) (h12 : VtMonotone s1 s2) : VtMonotone s0 s2 where
  next_le := Nat.le_trans h01.next_le h12.next_le
  below hb0 := h12.below (h01.below hb0)
  vt_sub hb0 hle2 nm vt h0 :=
    h12.vt_sub (h01.below hb0) hle2 nm vt
      (h01.vt_sub hb0 (Nat.le_trans h12.next_le hle2) nm vt h0)
  vt_range nm vt h2 := by
    rcases h12.vt_range nm vt h2 with ⟨vt1, h1, rfl⟩ | ⟨id, hid0, hid1, rfl⟩
    · rcases h01.vt_range nm vt1 h1 with h0 | ⟨id, hid0, hid1, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨id, hid0, Nat.lt_of_lt_of_le hid1 h12.next_le, rfl⟩
    · exact Or.inr ⟨id, Nat.le_trans h01.next_le hid0, hid1, rfl⟩
  builtin_range k nm h2 := by
    rcases h12.builtin_range k nm h2 with h1 | ⟨id, hid0, hid1, rfl⟩
    · rcases h01.builtin_range k nm h1 with h0 | ⟨id, hid0, hid1, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨id, hid0, Nat.lt_of_lt_of_le hid1 h12.next_le, rfl⟩
    · exact Or.inr ⟨id, Nat.le_trans h01.next_le hid0, hid1, rfl⟩
  vtAssigned_range k nm h2 := by
    rcases h12.vtAssigned_range k nm h2 with h1 | ⟨id, hid0, hid1, rfl⟩
    · rcases h01.vtAssigned_range k nm h1 with h0 | ⟨id, hid0, hid1, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨id, hid0, Nat.lt_of_lt_of_le hid1 h12.next_le, rfl⟩
    · exact Or.inr ⟨id, Nat.le_trans h01.next_le hid0, hid1, rfl⟩
  synth_range k nm h2 := by
    rcases h12.synth_range k nm h2 with h1 | ⟨id, hid0, hid1, rfl⟩
    · rcases h01.synth_range k nm h1 with h0 | ⟨id, hid0, hid1, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨id, hid0, Nat.lt_of_lt_of_le hid1 h12.next_le, rfl⟩
    · exact Or.inr ⟨id, Nat.le_trans h01.next_le hid0, hid1, rfl⟩

private theorem vtMonotone_of_vtables_next_eq {s0 s1 : MonoState}
    (hv : s1.vtables = s0.vtables) (hn : s1.nextVTableId = s0.nextVTableId)
    (hb : s1.builtinSizedVTables = s0.builtinSizedVTables)
    (hva : s1.vtableAssigned = s0.vtableAssigned)
    (hs : s1.synthVTables = s0.synthVTables) :
    VtMonotone s0 s1 where
  next_le := by rw [hn]; exact Nat.le_refl _
  below hb0 := by
    refine ⟨fun nm vt h1 => ?_, fun k nm h1 => ?_, fun k nm h1 => ?_, fun k nm h1 => ?_⟩
    · rw [hv] at h1; rcases hb0.1 nm vt h1 with ⟨id, hid, hnm⟩; exact ⟨id, by rw [hn]; exact hid, hnm⟩
    · rw [hb] at h1; rcases hb0.2.1 k nm h1 with ⟨id, hid, hnm⟩; exact ⟨id, by rw [hn]; exact hid, hnm⟩
    · rw [hva] at h1; rcases hb0.2.2.1 k nm h1 with ⟨id, hid, hnm⟩; exact ⟨id, by rw [hn]; exact hid, hnm⟩
    · rw [hs] at h1; rcases hb0.2.2.2 k nm h1 with ⟨id, hid, hnm⟩; exact ⟨id, by rw [hn]; exact hid, hnm⟩
  vt_sub _ _ nm vt h0 := by rw [hv]; exact h0
  vt_range nm vt h1 := by rw [hv] at h1; exact Or.inl ⟨vt, h1, rfl⟩
  builtin_range k nm h1 := by rw [hb] at h1; exact Or.inl h1
  vtAssigned_range k nm h1 := by rw [hva] at h1; exact Or.inl h1
  synth_range k nm h1 := by rw [hs] at h1; exact Or.inl h1

private theorem list_forIn_except_rel {α β : Type} (xs : List α)
    (init res : MonoState × β)
    (step : α → MonoState × β → Except String (ForInStep (MonoState × β)))
    (R : MonoState → MonoState → Prop)
    (hRefl : ∀ s, R s s) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (hstepR : ∀ x ∈ xs, ∀ p stepOut, step x p = .ok stepOut →
      ∃ p', stepOut = .yield p' ∧ R p.1 p'.1)
    (hfor : forIn xs init step = .ok res) :
    R init.1 res.1 := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hRefl init.1
  | cons x rest ih =>
    rw [List.forIn_cons] at hfor
    simp only [bind, Except.bind, pure, Except.pure] at hfor
    obtain ⟨st, hst, hfor⟩ := except_bind_ok hfor
    obtain ⟨p', rfl, hp'⟩ := hstepR x List.mem_cons_self init st hst
    exact hTrans _ _ _ hp' (ih p' (fun y hy => hstepR y (List.mem_cons_of_mem x hy)) hfor)

private theorem list_forIn_except_inv_rel {α β : Type} (xs : List α)
    (init res : MonoState × β)
    (step : α → MonoState × β → Except String (ForInStep (MonoState × β)))
    (R : MonoState → MonoState → Prop)
    (hRefl : ∀ s, R s s) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (hstepR : ∀ x ∈ xs, ∀ p stepOut, step x p = .ok stepOut →
      ∃ p', stepOut = .yield p' ∧ R p.1 p'.1)
    (Inv : MonoState × β → Prop)
    (hinit : Inv init)
    (hpres : ∀ x ∈ xs, ∀ p p', Inv p → step x p = .ok (.yield p') → R p'.1 res.1 → Inv p')
    (hfor : forIn xs init step = .ok res) :
    Inv res ∧ R init.1 res.1 := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact ⟨hinit, hRefl init.1⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at hfor
    simp only [bind, Except.bind, pure, Except.pure] at hfor
    obtain ⟨st, hst, hfor⟩ := except_bind_ok hfor
    obtain ⟨p', rfl, hp'⟩ := hstepR x List.mem_cons_self init st hst
    have hrestR : R p'.1 res.1 :=
      list_forIn_except_rel rest p' res step R hRefl hTrans
        (fun y hy => hstepR y (List.mem_cons_of_mem x hy)) hfor
    have hp'Inv : Inv p' := hpres x List.mem_cons_self init p' hinit hst hrestR
    have ihRes := ih p' (fun y hy => hstepR y (List.mem_cons_of_mem x hy)) hp'Inv
      (fun y hy => hpres y (List.mem_cons_of_mem x hy)) hfor
    exact ⟨ihRes.1, hTrans _ _ _ hp' ihRes.2⟩

private structure SameVtCaches (s0 s1 : MonoState) : Prop where
  vtables_eq : s1.vtables = s0.vtables
  nextVt_eq : s1.nextVTableId = s0.nextVTableId
  builtin_eq : s1.builtinSizedVTables = s0.builtinSizedVTables
  vtAssigned_eq : s1.vtableAssigned = s0.vtableAssigned
  synth_eq : s1.synthVTables = s0.synthVTables

private theorem SameVtCaches.refl (s : MonoState) : SameVtCaches s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem SameVtCaches.trans {s0 s1 s2 : MonoState}
    (h01 : SameVtCaches s0 s1) (h12 : SameVtCaches s1 s2) : SameVtCaches s0 s2 where
  vtables_eq := h12.vtables_eq.trans h01.vtables_eq
  nextVt_eq := h12.nextVt_eq.trans h01.nextVt_eq
  builtin_eq := h12.builtin_eq.trans h01.builtin_eq
  vtAssigned_eq := h12.vtAssigned_eq.trans h01.vtAssigned_eq
  synth_eq := h12.synth_eq.trans h01.synth_eq

private theorem SameVtCaches.to_vtMonotone {s0 s1 : MonoState} (h : SameVtCaches s0 s1) :
    VtMonotone s0 s1 :=
  vtMonotone_of_vtables_next_eq h.vtables_eq h.nextVt_eq h.builtin_eq h.vtAssigned_eq h.synth_eq

private theorem internInst_sameVtCaches (s : MonoState) (key : MiniRust.Poly.MonoKey) :
    SameVtCaches s (internInst s key).2 := by
  unfold internInst; dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem markGlobalUsed_sameVtCaches (s : MonoState) (gid : Nat) :
    SameVtCaches s (markGlobalUsed s gid) := by
  unfold markGlobalUsed; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

local macro "close_static_init_buf_vt" s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf; exact SameVtCaches.refl $s0
  all_goals (cases hBuf; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)))

local macro "close_static_init_entry_vt" s0:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure] at hEntry
  split at hEntry <;> try (cases hEntry; done)
  rename_i resBuf hBuf
  cases hEntry
  refine SameVtCaches.trans ?_ (internInst_sameVtCaches _ _)
  revert hBuf; close_static_init_buf_vt $s0))

private theorem internStaticInitAddr?_sameVtCaches {T : Type} [Target T] {bundle : PolyBundle}
    {gid : Nat} {inStaticInit : Bool} {s0 s1 : MonoState} {fnName : FnName}
    (h : internStaticInitAddr? T bundle gid inStaticInit s0 = .ok (fnName, s1)) :
    SameVtCaches s0 s1 := by
  unfold internStaticInitAddr? at h
  split at h
  · simp (config := { zeta := false }) only [pure, Except.pure] at h
    cases h; exact SameVtCaches.refl s0
  · dsimp only at h
    by_cases hIn : inStaticInit = true
    · simp (config := { zeta := false }) only [hIn, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i resBuf hBuf
      cases h
      have hbufVt : SameVtCaches s0 resBuf.2.2.2.2.2.2 := by
        revert hBuf; close_static_init_buf_vt s0
      exact ⟨hbufVt.vtables_eq, hbufVt.nextVt_eq, hbufVt.builtin_eq, hbufVt.vtAssigned_eq, hbufVt.synth_eq⟩
    · simp (config := { zeta := false }) only [hIn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i resEntries hforEntries
      split at h <;> try (cases h; done)
      cases h
      have hlock : SameVtCaches s0 (ensureStaticInitLock s0).2 := by
        unfold ensureStaticInitLock; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hforVt : SameVtCaches (ensureStaticInitLock s0).2 resEntries.1 := by
        refine list_forIn_except_rel _ ((ensureStaticInitLock s0).2, []) resEntries _
          SameVtCaches SameVtCaches.refl (fun _ _ _ => SameVtCaches.trans)
          (fun _ _ p stepOut hstep => by
            try dsimp only at hstep
            split at hstep <;> try (cases hstep; done)
            rename_i resEntry hEntry
            cases hstep
            exact ⟨_, rfl, by revert hEntry; close_static_init_entry_vt p.1⟩)
          hforEntries
      have hresVt := SameVtCaches.trans hlock hforVt
      exact ⟨hresVt.vtables_eq, hresVt.nextVt_eq, hresVt.builtin_eq, hresVt.vtAssigned_eq, hresVt.synth_eq⟩

private theorem resolveCallee?_sameVtCaches {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {callee : PolyCallee} {s0 s1 : MonoState} {fnName : FnName}
    (h : resolveCallee? T bundle env callee s0 = .ok (fnName, s1)) :
    SameVtCaches s0 s1 := by
  unfold resolveCallee? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  obtain ⟨rc, _, h⟩ := except_bind_ok h
  cases rc with
  | noopDestruct => cases h
  | mono key =>
    dsimp only at h
    have hst := (Prod.mk.inj (Except.ok.inj h)).2
    rw [← hst]; exact internInst_sameVtCaches s0 key
  | dynDispatch =>
    dsimp only at h
    obtain ⟨r, hd, h⟩ := except_bind_ok h
    try dsimp only at h
    split at h
    · cases h
    · cases h
      rcases internDynDispatchTrampoline?_cases T bundle _ _ _ _ _ _ _ _ _ _ _ _ _ s0 r.2.2 r.1 r.2.1 hd with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩
      rcases hstep with ⟨hstEq, _, _⟩ | ⟨_, _, _, _, _, _, hsame, _⟩
      · rw [hstEq]; exact SameVtCaches.refl _
      · exact ⟨hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2.1, hsame.2.2.2.2⟩
  | builtinCopyClone isCloneFrom rSelf =>
    dsimp only at h
    have hst := (Prod.mk.inj (Except.ok.inj h)).2
    rw [← hst]; split <;> (dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  | staticGlobalGetter gid ty =>
    dsimp only at h
    have hst := (Prod.mk.inj (Except.ok.inj h)).2
    rw [← hst]
    split
    · exact SameVtCaches.refl s0
    · have hmu := markGlobalUsed_sameVtCaches s0 gid
      exact ⟨hmu.vtables_eq, hmu.nextVt_eq, hmu.builtin_eq, hmu.vtAssigned_eq, hmu.synth_eq⟩
  | staticInitAddr gid =>
    exact internStaticInitAddr?_sameVtCaches h

private theorem internDropShimForDestruct?_sameVtCaches {T : Type} [Target T] {bundle : PolyBundle}
    {traitId : Nat} {rSelf : ResolvedTy} {dRef : ResolvedTraitRef}
    {s0 s1 : MonoState} {fnName : FnName}
    (h : internDropShimForDestruct? T bundle traitId rSelf dRef s0 = .ok (fnName, s1)) :
    SameVtCaches s0 s1 := by
  unfold internDropShimForDestruct? at h
  dsimp only at h
  split at h
  · cases h; exact SameVtCaches.refl s0
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    cases dRef with
    | NoopDestruct =>
      dsimp only at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | Impl _ _ _ _ =>
      dsimp only at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      have hst := (Prod.mk.inj (Except.ok.inj h)).2
      rw [← hst]
      exact have hi : SameVtCaches s0 (internInst s0 _).2 := internInst_sameVtCaches s0 _;
        ⟨hi.vtables_eq, hi.nextVt_eq, hi.builtin_eq, hi.vtAssigned_eq, hi.synth_eq⟩
    | _ => dsimp only at h; cases h

private theorem forIn_pure_yield {α β : Type} (xs : List α) (b0 : β) (f : α → β → β) :
    ∃ res, forIn (m := Except String) xs b0 (fun a b => Except.ok (ForInStep.yield (f a b))) = Except.ok res := by
  induction xs generalizing b0 with
  | nil => exact ⟨b0, rfl⟩
  | cons x xs ih => rw [List.forIn_cons]; exact ih (f x b0)

private theorem except_ok_tyvar00_eq {α : Type} {pt : PolyTyDef} {err : String} {e2 : Except String α} {v : α}
    (h : (if (!match (Except.ok pt : Except String PolyTyDef) with | Except.ok (.TypeVar 0 0) => true | _ => false) = true
      then Except.error err else e2) = Except.ok v) :
    pt = .TypeVar 0 0 ∧ e2 = Except.ok v := by
  cases pt with
  | TypeVar a b =>
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨rfl, by simpa using h⟩
      | succ _ => simp only [Bool.not_false, ↓reduceIte] at h; cases h
    | succ _ => simp only [Bool.not_false, ↓reduceIte] at h; cases h
  | _ => simp only [Bool.not_false, ↓reduceIte] at h; cases h

private theorem except_ok_tyvar00_elim {α : Type} {pt : PolyTyDef} {err : String} {e2 : Except String α} {v : α}
    (h : (if (!match (Except.ok pt : Except String PolyTyDef) with | Except.ok (.TypeVar 0 0) => true | _ => false) = true
      then Except.error err else e2) = Except.ok v) :
    e2 = Except.ok v :=
  (except_ok_tyvar00_eq h).2

private theorem internVTableMethodShim?_sameVtCaches {T : Type} [Target T] {bundle : PolyBundle}
    {td : PolyTraitDecl} {methodId : Nat} {vtEnv : MonoEnv} {methodFun : PolyFunRef}
    {s0 s1 : MonoState} {fnName : FnName}
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun s0 = .ok (fnName, s1)) :
    SameVtCaches s0 s1 := by
  unfold internVTableMethodShim? at h
  dsimp only at h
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
    have hst1 : SameVtCaches s0 (internInst s0 concreteKey).2 := internInst_sameVtCaches s0 concreteKey
    have hst1' : ∀ f n v, SameVtCaches s0 { (internInst s0 concreteKey).2 with
        functions := f, nextFnId := n, vtableMethodShims := v } :=
      fun _ _ _ => ⟨hst1.vtables_eq, hst1.nextVt_eq, hst1.builtin_eq, hst1.vtAssigned_eq, hst1.synth_eq⟩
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
        split at h
        · cases h; exact hst1
        · rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h; exact hst1' _ _ _
    | Box selfId _ =>
      dsimp only at h
      cases hgt : getPolyTy? bundle selfId with
      | error _ => simp only [hgt] at h; cases h
      | ok pt =>
        simp only [hgt] at h
        replace h := except_ok_tyvar00_elim h
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h
        · cases h; exact hst1
        · rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h; exact hst1' _ _ _
    | RawPtr selfId =>
      dsimp only at h
      cases hgt : getPolyTy? bundle selfId with
      | error _ => simp only [hgt] at h; cases h
      | ok pt =>
        simp only [hgt] at h
        replace h := except_ok_tyvar00_elim h
        split at h <;> try (cases h; done)
        split at h
        · cases h; exact hst1
        · rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h; exact hst1' _ _ _
    | TypeVar a b =>
      cases a with
      | zero =>
        cases b with
        | zero =>
          simp only at h
          split at h <;> try (cases h; done)
          split at h
          · cases h; exact hst1
          · rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h; exact hst1' _ _ _
        | succ _ => cases h
      | succ _ => cases h
    | _ => dsimp only at h; cases h
  | _ => cases h

private theorem internSuperVTableGetter?_sameVtCaches {superVtName : VTableName} {superTraitId : Nat}
    {s0 s1 : MonoState} {fnName : FnName}
    (h : internSuperVTableGetter? superVtName superTraitId s0 = (fnName, s1)) :
    SameVtCaches s0 s1 := by
  unfold internSuperVTableGetter? at h
  dsimp only at h
  split at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem internSuperVTableGetter?_sameVtCaches' (superVtName : VTableName) (superTraitId : Nat)
    (s0 : MonoState) :
    SameVtCaches s0 (internSuperVTableGetter? superVtName superTraitId s0).2 :=
  internSuperVTableGetter?_sameVtCaches rfl

/-- Exact `selfDestructRef?` resolution performed by `internVTable?` in `Monomorphize.lean`. -/
def VTableSelfDestructRefSpec (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtd : PolyVTableDecl) (vtEnv : MonoEnv)
    (selfDestructRef? : Option ResolvedTraitRef) : Prop :=
  match bundle.traitImpls.find? (fun ti =>
    ti.vtableGlobalId == some globalId &&
    ti.numTypeVars == vtd.numTypeVars &&
    ti.numConstVars == vtd.numConstVars &&
    ti.numTraitClauses == vtd.numTraitClauses) with
  | some timpl =>
    ∃ td, findTraitDecl? bundle vtd.traitId = .ok td ∧
      match td.selfDestructClauseIdx? with
      | some dIdx =>
        match timpl.impliedTraitRefs[dIdx]? with
        | some dTrId => ∃ dRef, resolveTraitRef? T bundle vtEnv dTrId = .ok dRef ∧ selfDestructRef? = some dRef
        | none => selfDestructRef? = none
      | none => selfDestructRef? = none
  | none => selfDestructRef? = none

/-- Soundness projection of `MonoState.CachesCoherent.assignedByFun_sub`: every entry stored
    in a per-function `assignedByFun` bucket is also present in `st.assigned`. -/
def AssignedByFunSub (st : MonoState) : Prop :=
  ∀ fid p, p ∈ st.assignedByFun.getD fid [] → p ∈ st.assigned

theorem AssignedByFunSub.of_cachesCoherent {T : Type} [Target T] {bundle : PolyBundle}
    {st : MonoState} (hcoh : MonoState.CachesCoherent T bundle st) :
    AssignedByFunSub st :=
  fun fid p hp => (hcoh.assignedByFun_sub fid p hp).1

/-- Pure dynamic-receiver check and receiver-type lowering helper for `resolveVTableMethodShimSpec?`. -/
def resolveVTableDynRecv? (bundle : PolyBundle) (td : PolyTraitDecl) (methodId : Nat)
    (concreteRecvTy : Ty) (msigRecvDef : PolyTyDef) : Except String (Ty × Bool) := do
  let isSelfTypeVar (id : PolyTyId) : Bool :=
    match getPolyTy? bundle id with
    | .ok (.TypeVar 0 0) => true
    | _ => false
  let dynPi : PointeeInfo := {
    layout := .TraitObject ⟨mkName td.id⟩
    inhabited := true
    unsafe_cells := .TraitObject
    freeze := td.impliedFreeze
    unpin := td.impliedUnpin
  }
  match msigRecvDef with
  | .Ref rk selfId =>
    if !isSelfTypeVar selfId then
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self ref receiver {repr msigRecvDef}"
    match concreteRecvTy with
    | .Ptr (.Ref rk' pi) =>
      if rk' != rk || pi.layout.metaKind != .None then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: mismatched concrete ref receiver {repr concreteRecvTy}"
      pure (.Ptr (.Ref rk dynPi), false)
    | other =>
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected ref receiver, got {repr other}"
  | .Box selfId _ =>
    if !isSelfTypeVar selfId then
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self Box receiver {repr msigRecvDef}"
    match concreteRecvTy with
    | .Ptr (.Box pi) =>
      if pi.layout.metaKind != .None then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-thin concrete Box receiver {repr concreteRecvTy}"
      pure (.Ptr (.Box dynPi), false)
    | other =>
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected Box receiver, got {repr other}"
  | .RawPtr selfId =>
    if !isSelfTypeVar selfId then
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self raw ptr receiver {repr msigRecvDef}"
    match concreteRecvTy with
    | .Ptr (.Raw .None) =>
      pure (.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩)), false)
    | other =>
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected thin raw ptr receiver, got {repr other}"
  | .TypeVar 0 0 =>
    if concreteRecvTy.metaKind != .None then
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: unsized by-value Self receiver {repr concreteRecvTy}"
    pure (.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩)), true)
  | other =>
    throw s!"synthesized vtable shim for `{td.name}` method {methodId}: unsupported trait receiver shape {repr other}"

/-- Pure signature and dynamic-receiver specification extracted from `internVTableMethodShim?`
    (`MiniRust/Poly/Monomorphize.lean:3765-3883`). -/
def resolveVTableMethodShimSpec? (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv)
    (methodFun : PolyFunRef) : Except String (MonoKey × Ty × CallingConvention × Bool) := do
  let some (some msig) := td.methodSigs[methodId]?
    | throw s!"synthesized vtable shim for `{td.name}` (#{td.id}) missing signature for method {methodId}"
  let .mono concreteKey ← resolveCalleeFull? T bundle vtEnv (.Fun methodFun)
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-mono callee"
  let pf ← findFun? bundle concreteKey.funId
  let localTyOf (lid : Nat) : Except String PolyTyId :=
    match pf.locals.find? (fun p => p.1 == lid) with
    | some (_, pty) => .ok pty
    | none => .error s!"function `{pf.name}` missing local #{lid}"
  let concreteArgTys ← pf.args.mapM fun lid => do
    resolvePolyTy? T bundle concreteKey.env (← localTyOf lid)
  let _concreteRetTy ← resolvePolyTy? T bundle concreteKey.env (← localTyOf pf.ret)
  if msig.inputs.length != concreteArgTys.length then
    throw s!"synthesized vtable shim for `{td.name}` method {methodId}: arity mismatch ({msig.inputs.length} vs {concreteArgTys.length})"
  let some msigRecvId := msig.inputs[0]?
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: trait signature has no receiver"
  let some concreteRecvTy := concreteArgTys[0]?
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: method `{pf.name}` has no receiver argument"
  let msigRecvDef ← getPolyTy? bundle msigRecvId
  let (dynRecvTy, isByValueSelf) ← resolveVTableDynRecv? bundle td methodId concreteRecvTy msigRecvDef
  return (concreteKey, dynRecvTy, msig.abi, isByValueSelf)

private theorem list_find?_reverse_map_snd_of_rel_mem_eqv {K V : Type}
    (rel : K → K → Bool)
    (hsym : ∀ a b, rel a b = true → rel b a = true)
    (htrans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true)
    (l : List (K × V)) (k k' : K) (v : V)
    (hpw : l.Pairwise (fun a b => rel a.1 b.1 = false))
    (hmem : (k', v) ∈ l) (hrel : rel k' k = true) :
    (l.reverse.find? (fun p => rel p.1 k)).map Prod.snd = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhd, htl⟩
    rw [List.reverse_cons, List.find?_append]
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead
      have hnone : tl.reverse.find? (fun p => rel p.1 k) = none := by
        cases hf : tl.reverse.find? (fun p => rel p.1 k) with
        | none => rfl
        | some p =>
          have hp_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
          have hp_pred : rel p.1 k = true := by simpa using List.find?_some hf
          have hfalse : rel k' p.1 = false := hhd p hp_mem
          have htrue : rel k' p.1 = true := htrans k' k p.1 hrel (hsym p.1 k hp_pred)
          rw [hfalse] at htrue; cases htrue
      rw [hnone]
      simp [hrel]
    · have hrec := ih htl htail
      cases hf : tl.reverse.find? (fun p => rel p.1 k) with
      | none => rw [hf] at hrec; cases hrec
      | some p => rw [hf] at hrec; simpa using hrec

private theorem assigned_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {key k' : MonoKey} {fnName : FnName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : (k', fnName) ∈ sMid.assigned) (hbeq : (k' == key) = true) :
    tbl.fnOfKey key = some fnName := by
  rcases hraw.assigned_ext with ⟨pref, hpref⟩
  apply hemb.fn_sub
  exact list_find?_reverse_map_snd_of_beq_mem_eqv stEnd.assigned key k' fnName
    hcoh.assigned_beq_pw (by rw [hpref]; exact List.mem_append_right pref hmem) hbeq

private theorem vtAssigned_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {gid : Nat} {env env' : MonoEnv} {vtName : VTableName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : ({ globalId := gid, env := env' }, vtName) ∈ sMid.vtableAssigned)
    (henv : (env' == env) = true) :
    tbl.vtOfKey { globalId := gid, env := env } = some vtName := by
  rcases hraw.vt_ext with ⟨pref, hpref⟩
  apply hemb.vt_sub
  have hbeq : (({ globalId := gid, env := env' } : VTableMonoKey) == { globalId := gid, env := env }) = true := by
    change (gid == gid && (env' == env)) = true
    rw [beq_self_eq_true, Bool.true_and]
    exact henv
  exact list_find?_reverse_map_snd_of_beq_mem_eqv stEnd.vtableAssigned
    { globalId := gid, env := env } { globalId := gid, env := env' } vtName
    hcoh.vtAssigned_beq_pw (by rw [hpref]; exact List.mem_append_right pref hmem) hbeq

private theorem synthVt_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {implId : Nat} {env env' : MonoEnv} {vtName : VTableName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : ((implId, env'), vtName) ∈ sMid.synthVTables)
    (henv : (env' == env) = true) :
    tbl.synthVtOf implId env = some vtName := by
  rcases hraw.synth_ext with ⟨pref, hpref⟩
  apply hemb.synth_sub
  refine list_find?_reverse_map_snd_of_rel_mem_eqv (fun a b : Nat × MonoEnv => a == b)
    (fun a b hab => by
      change (a.1 == b.1 && (a.2 == b.2)) = true at hab
      change (b.1 == a.1 && (b.2 == a.2)) = true
      rcases Bool.and_eq_true _ _ |>.mp hab with ⟨h1, h2⟩
      exact Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr (beq_iff_eq.mp h1).symm, BEq.symm h2⟩)
    (fun a b c hab hbc => by
      change (a.1 == b.1 && (a.2 == b.2)) = true at hab
      change (b.1 == c.1 && (b.2 == c.2)) = true at hbc
      change (a.1 == c.1 && (a.2 == c.2)) = true
      rcases Bool.and_eq_true _ _ |>.mp hab with ⟨h1, h2⟩
      rcases Bool.and_eq_true _ _ |>.mp hbc with ⟨h1', h2'⟩
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨beq_iff_eq.mpr ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h1')), BEq.trans h2 h2'⟩)
    stEnd.synthVTables (implId, env) (implId, env') vtName
    hcoh.synthVt_beq_pw (by rw [hpref]; exact List.mem_append_right pref hmem)
    (by change (implId == implId && (env' == env)) = true; rw [beq_self_eq_true, Bool.true_and]; exact henv)

private theorem builtinVt_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {tid : Nat} {pi : PointeeInfo} {dRef? dRef' : Option ResolvedTraitRef} {vtName : VTableName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : ((tid, pi, dRef'), vtName) ∈ sMid.builtinSizedVTables)
    (hdref : optTrBeqExact dRef' dRef? = true) :
    tbl.builtinVtOf tid pi dRef? = some vtName := by
  rcases hraw.builtin_ext with ⟨pref, hpref⟩
  apply hemb.builtin_sub
  refine list_find?_reverse_map_snd_of_rel_mem_eqv
    (fun a b : Nat × PointeeInfo × Option ResolvedTraitRef =>
      a.1 == b.1 && a.2.1 == b.2.1 && optTrBeqExact a.2.2 b.2.2)
    (fun a b hab => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hab ⊢
      exact ⟨⟨hab.1.1.symm, hab.1.2.symm⟩, optTrBeqExact_symm hab.2⟩)
    (fun a b c hab hbc => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨hab.1.1.trans hbc.1.1, hab.1.2.trans hbc.1.2⟩, optTrBeqExact_trans hab.2 hbc.2⟩)
    stEnd.builtinSizedVTables (tid, pi, dRef?) (tid, pi, dRef') vtName
    hcoh.builtinVt_beq_pw (by rw [hpref]; exact List.mem_append_right pref hmem)
    (by simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact hdref)

private theorem dropShim_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {tid : Nat} {selfTy : Ty} {dRef dRef' : ResolvedTraitRef} {fnName : FnName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : ((tid, selfTy, dRef'), fnName) ∈ sMid.dropShims)
    (hdref : dRef'.beqExact dRef = true) :
    tbl.dropShim tid selfTy dRef = some fnName := by
  rcases hraw.dropShims_ext with ⟨pref, hpref⟩
  apply hemb.dropShim_sub
  refine list_find?_reverse_map_snd_of_rel_mem_eqv
    (fun a b : Nat × Ty × ResolvedTraitRef =>
      a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.beqExact b.2.2)
    (fun a b hab => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hab ⊢
      exact ⟨⟨hab.1.1.symm, hab.1.2.symm⟩, resolvedTraitRef_beqExact_symm _ _ hab.2⟩)
    (fun a b c hab hbc => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨hab.1.1.trans hbc.1.1, hab.1.2.trans hbc.1.2⟩,
        resolvedTraitRef_beqExact_trans _ _ _ hab.2 hbc.2⟩)
    stEnd.dropShims (tid, selfTy, dRef) (tid, selfTy, dRef') fnName
    hcoh.dropShims_beq_pw (by rw [hpref]; exact List.mem_append_right pref hmem)
    (by simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact hdref)

private theorem vtableMethodShim_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {tid : Nat} {concreteFn : FnName} {dynRecvTy : Ty} {shimAbi : CallingConvention}
    {isByValueSelf : Bool} {fnName : FnName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : ((tid, concreteFn, dynRecvTy, shimAbi, isByValueSelf), fnName) ∈ sMid.vtableMethodShims) :
    tbl.vtableMethodShim tid concreteFn dynRecvTy shimAbi isByValueSelf = some fnName := by
  rcases hraw.vtableMethodShims_ext with ⟨pref, hpref⟩
  apply hemb.vtableMethodShim_sub
  exact (list_find?_reverse_map_snd_iff stEnd.vtableMethodShims hcoh.vtableMethodShims_nodup
    (tid, concreteFn, dynRecvTy, shimAbi, isByValueSelf) fnName).mpr
    (by rw [hpref]; exact List.mem_append_right pref hmem)

private theorem superGetter_mem_to_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {sMid stEnd : MonoState}
    {sv : VTableName} {superTid : Nat} {fnName : FnName}
    (hemb : MonoTables.Embedded stEnd prog tbl)
    (hcoh : MonoState.CachesCoherent T bundle stEnd)
    (hraw : MonoState.RawSub sMid stEnd)
    (hmem : ((sv, superTid), fnName) ∈ sMid.superGetters) :
    tbl.superGetter sv superTid = some fnName := by
  rcases hraw.super_ext with ⟨pref, hpref⟩
  apply hemb.super_sub
  exact (list_find?_reverse_map_snd_iff stEnd.superGetters hcoh.superGetters_nodup
    (sv, superTid) fnName).mpr
    (by rw [hpref]; exact List.mem_append_right pref hmem)

private theorem internInst_spec {s0 s1 : MonoState} {key : MonoKey} {fnName : FnName}
    (habf0 : AssignedByFunSub s0)
    (h : internInst s0 key = (fnName, s1)) :
    (∃ k', (k' == key) = true ∧ (k', fnName) ∈ s1.assigned) ∧ AssignedByFunSub s1 := by
  unfold internInst at h
  dsimp only at h
  cases hfb : (s0.assignedByFun.getD key.funId []).find? (fun p => p.1 == key) with
  | some p =>
    rw [hfb] at h; cases h
    have hpred := List.find?_some hfb
    have hmem := habf0 key.funId p (List.mem_of_find?_eq_some hfb)
    exact ⟨⟨p.1, hpred, hmem⟩, habf0⟩
  | none =>
    rw [hfb] at h; dsimp only at h
    cases hempty : s0.assignedByFun.isEmpty with
    | true =>
      rw [hempty] at h; try dsimp only at h
      cases hfa : s0.assigned.find? (fun p => p.1 == key) with
      | some p =>
        rw [hfa] at h; cases h
        exact ⟨⟨p.1, @List.find?_some _ (fun p : MonoKey × FnName => p.1 == key) _ _ hfa,
          List.mem_of_find?_eq_some hfa⟩, habf0⟩
      | none =>
        rw [hfa] at h; cases h
        refine ⟨⟨key, beq_self_eq_true key, List.mem_cons_self ..⟩, fun fid p hp => ?_⟩
        dsimp only at hp ⊢
        rw [Std.HashMap.getD_insert] at hp
        split at hp
        · rename_i heq
          have hfid : key.funId = fid := beq_iff_eq.mp heq
          subst hfid
          rcases List.mem_cons.mp hp with rfl | htail
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (habf0 _ _ htail)
        · exact List.mem_cons_of_mem _ (habf0 _ _ hp)
    | false =>
      rw [hempty] at h; try dsimp only at h
      cases h
      refine ⟨⟨key, beq_self_eq_true key, List.mem_cons_self ..⟩, fun fid p hp => ?_⟩
      dsimp only at hp ⊢
      rw [Std.HashMap.getD_insert] at hp
      split at hp
      · rename_i heq
        have hfid : key.funId = fid := beq_iff_eq.mp heq
        subst hfid
        rcases List.mem_cons.mp hp with rfl | htail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (habf0 _ _ htail)
      · exact List.mem_cons_of_mem _ (habf0 _ _ hp)

private theorem resolveCallee?_fun_spec {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {mFun : PolyFunRef} {s0 s1 : MonoState} {fnName : FnName}
    (habf0 : AssignedByFunSub s0)
    (h : resolveCallee? T bundle env (.Fun mFun) s0 = .ok (fnName, s1)) :
    ∃ key,
      resolveCalleeFull? T bundle env (.Fun mFun) = .ok (.mono key) ∧
      (∃ k', (k' == key) = true ∧ (k', fnName) ∈ s1.assigned) ∧
      AssignedByFunSub s1 := by
  unfold resolveCallee? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  obtain ⟨rc, hrc, h⟩ := except_bind_ok h
  have hmono : ∃ key, rc = .mono key := by
    unfold resolveCalleeFull? at hrc
    simp only [bind, Except.bind, pure, Except.pure] at hrc
    obtain ⟨rTys, _, hrc⟩ := except_bind_ok hrc
    obtain ⟨mConsts, _, hrc⟩ := except_bind_ok hrc
    obtain ⟨mTrs, _, hrc⟩ := except_bind_ok hrc
    cases hrc
    exact ⟨_, rfl⟩
  rcases hmono with ⟨key, rfl⟩
  have hint := Except.ok.inj h
  rcases internInst_spec habf0 hint with ⟨hmem, habf1⟩
  exact ⟨key, hrc, hmem, habf1⟩

private theorem internVTableMethodShim?_spec {T : Type} [Target T] {bundle : PolyBundle}
    {td : PolyTraitDecl} {methodId : Nat} {vtEnv : MonoEnv} {methodFun : PolyFunRef}
    {s0 s1 : MonoState} {fnName : FnName}
    (habf0 : AssignedByFunSub s0)
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun s0 = .ok (fnName, s1)) :
    ∃ concreteKey concreteFn dynRecvTy shimAbi isByValueSelf,
      resolveVTableMethodShimSpec? T bundle td methodId vtEnv methodFun =
        .ok (concreteKey, dynRecvTy, shimAbi, isByValueSelf) ∧
      (∃ k', (k' == concreteKey) = true ∧ (k', concreteFn) ∈ s1.assigned) ∧
      ((td.id, concreteFn, dynRecvTy, shimAbi, isByValueSelf), fnName) ∈ s1.vtableMethodShims ∧
      AssignedByFunSub s1 := by
  unfold internVTableMethodShim? at h
  dsimp only at h
  cases hmsig : td.methodSigs[methodId]? with
  | none => simp only [hmsig] at h; cases h
  | some msig? =>
    cases msig? with
    | none => simp only [hmsig] at h; cases h
    | some msig =>
      simp only [hmsig, bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      obtain ⟨rc, hrc, h⟩ := except_bind_ok h
      cases rc with
      | mono concreteKey =>
        dsimp only at h
        obtain ⟨pf, hpf, h⟩ := except_bind_ok h
        obtain ⟨argTys, hargTys, h⟩ := except_bind_ok h
        obtain ⟨ret0, hret0, h⟩ := except_bind_ok h
        obtain ⟨ret1, hret1, h⟩ := except_bind_ok h
        split at h <;> try (cases h; done)
        rename_i hlen
        split at h <;> try (cases h; done)
        rename_i msigRecvId hmsigRecv
        split at h <;> try (cases h; done)
        rename_i concreteRecvTy hconcRecv
        obtain ⟨w, hw, h⟩ := except_bind_ok h
        have hinst := internInst_spec habf0 (rfl : internInst s0 concreteKey = internInst s0 concreteKey)
        rcases hinst with ⟨hmemA, habf1⟩
        let concreteFn := (internInst s0 concreteKey).1
        let st1 := (internInst s0 concreteKey).2
        have hclose : ∀ (dynRecvTy : Ty) (isByValueSelf : Bool)
            (hrecv : resolveVTableDynRecv? bundle td methodId concreteRecvTy w =
              .ok (dynRecvTy, isByValueSelf)),
            ((td.id, concreteFn, dynRecvTy, msig.abi, isByValueSelf), fnName) ∈ s1.vtableMethodShims →
            s1.assigned = st1.assigned →
            s1.assignedByFun = st1.assignedByFun →
            ∃ concreteKey concreteFn dynRecvTy shimAbi isByValueSelf,
              resolveVTableMethodShimSpec? T bundle td methodId vtEnv methodFun =
                .ok (concreteKey, dynRecvTy, shimAbi, isByValueSelf) ∧
              (∃ k', (k' == concreteKey) = true ∧ (k', concreteFn) ∈ s1.assigned) ∧
              ((td.id, concreteFn, dynRecvTy, shimAbi, isByValueSelf), fnName) ∈ s1.vtableMethodShims ∧
              AssignedByFunSub s1 := by
          intro dynRecvTy isByValueSelf hrecv hmemS haEq habfEq
          have hspec : resolveVTableMethodShimSpec? T bundle td methodId vtEnv methodFun =
              .ok (concreteKey, dynRecvTy, msig.abi, isByValueSelf) := by
            unfold resolveVTableMethodShimSpec?
            simp only [hmsig, hrc, hpf, bind, Except.bind, pure, Except.pure, throw,
              MonadExcept.throw, throwThe, MonadExceptOf.throw]
            erw [hargTys]
            dsimp only
            cases hretFind : pf.locals.find? (fun p => p.1 == pf.ret) with
            | none => rw [hretFind] at hret0; cases hret0
            | some p =>
              rcases p with ⟨_, pty⟩
              rw [hretFind] at hret0
              dsimp only at hret0 ⊢
              cases hret0
              simp only [hret1]
              rw [ite_eq_right hlen]
              simp only [hmsigRecv, hconcRecv, hw, hrecv]
          exact ⟨concreteKey, concreteFn, dynRecvTy, msig.abi, isByValueSelf, hspec,
            by rw [haEq]; exact hmemA, hmemS,
            fun fid p hp => by rw [habfEq] at hp; rw [haEq]; exact habf1 fid p hp⟩
        cases hwv : w with
        | Ref rk selfId =>
          subst hwv; dsimp only at h
          cases hgt : getPolyTy? bundle selfId with
          | error _ => simp only [hgt] at h; cases h
          | ok pt =>
            simp only [hgt] at h
            obtain ⟨rfl, h⟩ := except_ok_tyvar00_eq h
            cases hcrEq : concreteRecvTy with
            | Ptr ptRecv =>
              cases ptRecv with
              | Ref rk' pi =>
                subst hcrEq; dsimp only at h
                by_cases hchk : (rk' != rk || pi.layout.metaKind != PointerMetaKind.None) = true
                · rw [ite_eq_left hchk] at h; cases h
                · rw [ite_eq_right hchk] at h
                  have hchkF : (rk' != rk || pi.layout.metaKind != PointerMetaKind.None) = false :=
                    Bool.eq_false_iff.mpr hchk
                  let dynTy := Ty.Ptr (.Ref rk { layout := .TraitObject ⟨mkName td.id⟩, inhabited := true, unsafe_cells := .TraitObject, freeze := td.impliedFreeze, unpin := td.impliedUnpin })
                  cases hfind : st1.vtableMethodShims.find?
                      (fun p => p.1 == (td.id, concreteFn, dynTy, msig.abi, false)) with
                  | some entry =>
                    rw [hfind] at h; cases h
                    have hkEq := beq_iff_eq.mp (@List.find?_some _
                      (fun p : (Nat × FnName × Ty × CallingConvention × Bool) × FnName =>
                        p.1 == (td.id, concreteFn, dynTy, msig.abi, false))
                      _ _ hfind)
                    exact hclose dynTy false (by unfold resolveVTableDynRecv?; dsimp only; simp [hgt, hchkF, pure, Except.pure]; rfl) (by rw [← hkEq]; exact List.mem_of_find?_eq_some hfind) rfl rfl
                  | none =>
                    rw [hfind] at h
                    rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
                    exact hclose dynTy false (by unfold resolveVTableDynRecv?; dsimp only; simp [hgt, hchkF, pure, Except.pure]; rfl) (List.mem_cons_self ..) rfl rfl
              | _ => subst hcrEq; cases h
            | _ => subst hcrEq; cases h
        | Box selfId alloc? =>
          subst hwv; dsimp only at h
          cases hgt : getPolyTy? bundle selfId with
          | error _ => simp only [hgt] at h; cases h
          | ok pt =>
            simp only [hgt] at h
            obtain ⟨rfl, h⟩ := except_ok_tyvar00_eq h
            cases hcrEq : concreteRecvTy with
            | Ptr ptRecv =>
              cases ptRecv with
              | Box pi =>
                subst hcrEq; dsimp only at h
                by_cases hchk : (pi.layout.metaKind != PointerMetaKind.None) = true
                · rw [ite_eq_left hchk] at h; cases h
                · rw [ite_eq_right hchk] at h
                  have hchkF : (pi.layout.metaKind != PointerMetaKind.None) = false :=
                    Bool.eq_false_iff.mpr hchk
                  let dynTy := Ty.Ptr (.Box { layout := .TraitObject ⟨mkName td.id⟩, inhabited := true, unsafe_cells := .TraitObject, freeze := td.impliedFreeze, unpin := td.impliedUnpin })
                  cases hfind : st1.vtableMethodShims.find?
                      (fun p => p.1 == (td.id, concreteFn, dynTy, msig.abi, false)) with
                  | some entry =>
                    rw [hfind] at h; cases h
                    have hkEq := beq_iff_eq.mp (@List.find?_some _
                      (fun p : (Nat × FnName × Ty × CallingConvention × Bool) × FnName =>
                        p.1 == (td.id, concreteFn, dynTy, msig.abi, false))
                      _ _ hfind)
                    exact hclose dynTy false (by unfold resolveVTableDynRecv?; dsimp only; simp [hgt, hchkF, pure, Except.pure]; rfl) (by rw [← hkEq]; exact List.mem_of_find?_eq_some hfind) rfl rfl
                  | none =>
                    rw [hfind] at h
                    rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
                    exact hclose dynTy false (by unfold resolveVTableDynRecv?; dsimp only; simp [hgt, hchkF, pure, Except.pure]; rfl) (List.mem_cons_self ..) rfl rfl
              | _ => subst hcrEq; cases h
            | _ => subst hcrEq; cases h
        | RawPtr selfId =>
          subst hwv; dsimp only at h
          cases hgt : getPolyTy? bundle selfId with
          | error _ => simp only [hgt] at h; cases h
          | ok pt =>
            simp only [hgt] at h
            obtain ⟨rfl, h⟩ := except_ok_tyvar00_eq h
            cases hcrEq : concreteRecvTy with
            | Ptr ptRecv =>
              cases ptRecv with
              | Raw mk =>
                cases mk with
                | None =>
                  subst hcrEq; dsimp only at h
                  let dynTy := Ty.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩))
                  cases hfind : st1.vtableMethodShims.find?
                      (fun p => p.1 == (td.id, concreteFn, dynTy, msig.abi, false)) with
                  | some entry =>
                    rw [hfind] at h; cases h
                    have hkEq := beq_iff_eq.mp (@List.find?_some _
                      (fun p : (Nat × FnName × Ty × CallingConvention × Bool) × FnName =>
                        p.1 == (td.id, concreteFn, dynTy, msig.abi, false))
                      _ _ hfind)
                    exact hclose dynTy false (by unfold resolveVTableDynRecv?; dsimp only; simp [hgt, pure, Except.pure]; rfl) (by rw [← hkEq]; exact List.mem_of_find?_eq_some hfind) rfl rfl
                  | none =>
                    rw [hfind] at h
                    rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
                    exact hclose dynTy false (by unfold resolveVTableDynRecv?; dsimp only; simp [hgt, pure, Except.pure]; rfl) (List.mem_cons_self ..) rfl rfl
                | _ => subst hcrEq; cases h
              | _ => subst hcrEq; cases h
            | _ => subst hcrEq; cases h
        | TypeVar a b =>
          subst hwv
          cases a with
          | succ _ => cases h
          | zero =>
            cases b with
            | succ _ => cases h
            | zero =>
              simp only at h
              by_cases hchk : (concreteRecvTy.metaKind != PointerMetaKind.None) = true
              · rw [ite_eq_left hchk] at h; cases h
              · rw [ite_eq_right hchk] at h
                have hchkF : (concreteRecvTy.metaKind != PointerMetaKind.None) = false :=
                  Bool.eq_false_iff.mpr hchk
                let dynTy := Ty.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩))
                cases hfind : st1.vtableMethodShims.find?
                    (fun p => p.1 == (td.id, concreteFn, dynTy, msig.abi, true)) with
                | some entry =>
                  rw [hfind] at h; cases h
                  have hkEq := beq_iff_eq.mp (@List.find?_some _
                    (fun p : (Nat × FnName × Ty × CallingConvention × Bool) × FnName =>
                      p.1 == (td.id, concreteFn, dynTy, msig.abi, true))
                    _ _ hfind)
                  exact hclose dynTy true (by unfold resolveVTableDynRecv?; dsimp only; simp [hchkF, pure, Except.pure]; rfl) (by rw [← hkEq]; exact List.mem_of_find?_eq_some hfind) rfl rfl
                | none =>
                  rw [hfind] at h
                  rcases forIn_pure_yield _ _ _ with ⟨v, hv⟩; rw [hv] at h; cases h
                  exact hclose dynTy true (by unfold resolveVTableDynRecv?; dsimp only; simp [hchkF, pure, Except.pure]; rfl) (List.mem_cons_self ..) rfl rfl
        | _ => subst hwv; dsimp only at h; cases h
      | _ => cases h

private theorem internSuperVTableGetter?_assignedByFunSub {superVtName : VTableName}
    {superTraitId : Nat} {s0 : MonoState} (habf0 : AssignedByFunSub s0) :
    AssignedByFunSub (internSuperVTableGetter? superVtName superTraitId s0).2 := by
  unfold internSuperVTableGetter?; dsimp only
  split <;> exact habf0

/-- Raw monomorphizer-state supertrait vtable resolution step used inside fresh-creation
    judgments (`DeclaredVTableInst`, `SynthesizedVTableInst`). -/
def SuperTraitRefVTableRawStep (T : Type) [Target T] (bundle : PolyBundle)
    (vtEnv : MonoEnv) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (trId : TraitRefId) (sPre sPost : MonoState) (superVtName : VTableName) : Prop :=
  (∃ sImplId sImplTys sImplConsts sImplTrs sTimpl fuel',
    resolveTraitRef? T bundle vtEnv trId = .ok (.Impl sImplId sImplTys sImplConsts sImplTrs) ∧
    findTraitImpl? bundle sImplId = .ok sTimpl ∧
    let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
    match sTimpl.vtableGlobalId with
    | some sVtGid => internVTable? T bundle sVtGid sEnv sPre fuel' = .ok (superVtName, sPost)
    | none => internSynthesizedVTable? T bundle sImplId sEnv sPre fuel' = .ok (superVtName, sPost)) ∨
  (∃ sTid sAssocs sIsCopyClone,
    resolveTraitRef? T bundle vtEnv trId = .ok (.Builtin sTid sAssocs sIsCopyClone) ∧
    internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? sPre = .ok (superVtName, sPost))

/-- Raw monomorphizer-state supertrait slot target step used inside `DeclaredVTableInst`. -/
def SuperSlotTargetVTableRawStep (T : Type) [Target T] (bundle : PolyBundle)
    (vtEnv : MonoEnv) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (target : PolyVTableSuperTarget) (sPre sPost : MonoState) (superVtName : VTableName) : Prop :=
  match target with
  | .Global gid tArgs cArgs trArgs =>
    ∃ sTys sConsts sTrs sTrParents fuel',
      tArgs.mapM (resolvePoly? T bundle vtEnv · true) = .ok sTys ∧
      cArgs.mapM (resolveConstInt? T bundle vtEnv) = .ok sConsts ∧
      resolveTraitRefsWithParents? T bundle vtEnv trArgs = .ok (sTrs, sTrParents) ∧
      internVTable? T bundle gid
        { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
        sPre fuel' = .ok (superVtName, sPost)
  | .TraitRef trId =>
    SuperTraitRefVTableRawStep T bundle vtEnv rSelf selfDestructRef? trId sPre sPost superVtName

/-- Table-linked supertrait vtable resolution for a `TraitRefId` (matching `internVTable?` and
    `internSynthesizedVTable?` in `MiniRust/Poly/Monomorphize.lean`), pinning `superVtName`
    directly in `tbl` and `prog.vtables` without existential `MonoState`s. -/
def SuperTraitRefVTableStep (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables)
    (vtEnv : MonoEnv) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (trId : TraitRefId) (superVtName : VTableName) : Prop :=
  ((∃ sImplId sImplTys sImplConsts sImplTrs sTimpl,
      resolveTraitRef? T bundle vtEnv trId = .ok (.Impl sImplId sImplTys sImplConsts sImplTrs) ∧
      findTraitImpl? bundle sImplId = .ok sTimpl ∧
      let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
      match sTimpl.vtableGlobalId with
      | some sVtGid => tbl.vtOfKey { globalId := sVtGid, env := sEnv } = some superVtName
      | none => tbl.synthVtOf sImplId sEnv = some superVtName) ∨
   (∃ sTid sAssocs sIsCopyClone,
      resolveTraitRef? T bundle vtEnv trId = .ok (.Builtin sTid sAssocs sIsCopyClone) ∧
      tbl.builtinVtOf sTid rSelf.pointee selfDestructRef? = some superVtName)) ∧
  ∃ superVt, prog.vtables.get superVtName = some superVt

/-- Table-linked supertrait slot target resolution (matching `internVTable?` in
    `MiniRust/Poly/Monomorphize.lean`), pinning `superVtName` directly in `tbl` and
    `prog.vtables` without existential `MonoState`s. -/
def SuperSlotTargetVTableStep (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables)
    (vtEnv : MonoEnv) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (target : PolyVTableSuperTarget) (superVtName : VTableName) : Prop :=
  match target with
  | .Global gid tArgs cArgs trArgs =>
    ∃ sTys sConsts sTrs sTrParents superVt,
      tArgs.mapM (resolvePoly? T bundle vtEnv · true) = .ok sTys ∧
      cArgs.mapM (resolveConstInt? T bundle vtEnv) = .ok sConsts ∧
      resolveTraitRefsWithParents? T bundle vtEnv trArgs = .ok (sTrs, sTrParents) ∧
      tbl.vtOfKey { globalId := gid, env := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents } } =
        some superVtName ∧
      prog.vtables.get superVtName = some superVt
  | .TraitRef trId =>
    SuperTraitRefVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? trId superVtName

/-- Key-indexed program- and table-level validity of a lowered builtin sized-trait vtable
    keyed by `(traitId, pi, dRef?)` (`internBuiltinSizedVTable?`,
    `MiniRust/Poly/Monomorphize.lean:3885-3926`). Every populated slot resolves directly to
    `tbl.dropShim traitId rSelf0.ty dRef` for the cached witness `rSelf0` with `rSelf0.pointee = pi`. -/
structure BuiltinSizedVTableOk (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables)
    (traitId : Nat) (pi : PointeeInfo) (dRef? : Option ResolvedTraitRef)
    (vt : VTable) : Prop where
  trait_name_eq : vt.trait_name = ⟨mkName traitId⟩
  sized : ∃ al, pi.layout = .Sized vt.size al ∧ vt.align = al
  cells_eq : pi.unsafe_cells = .Sized vt.cells
  methods_in_prog : ∀ slot fnName, vt.methods.get slot = some fnName →
    ∃ fn, prog.functions.get fnName = some fn
  spec :
    ∃ (td : PolyTraitDecl) (rSelf0 : ResolvedTy),
      findTraitDecl? bundle traitId = .ok td ∧
      rSelf0.pointee = pi ∧
      (∀ slotIdx, slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) →
        td.dropSlot? = some slotIdx ∧
        ∃ fnName fn, vt.methods.get ⟨mkName slotIdx⟩ = some fnName ∧ prog.functions.get fnName = some fn) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ (slotIdx : Nat) (dRef : ResolvedTraitRef) (fn : Function),
          slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          td.dropSlot? = some slotIdx ∧
          dRef? = some dRef ∧
          tbl.dropShim traitId rSelf0.ty dRef = some fnName ∧
          prog.functions.get fnName = some fn)

/-- Key-indexed program- and table-level validity of a lowered declared vtable keyed by
    `(globalId, vtEnv)` (`internVTable?`, `MiniRust/Poly/Monomorphize.lean:3929-4003`).
    Every method slot resolves via `tbl.fnOfKey` (and carries the overwrite guard excluding
    colliding `vtd.superSlots`), and every supertrait slot resolves via `SuperSlotTargetVTableStep`
    and `tbl.superGetter`. -/
structure DeclaredVTableOk (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables)
    (globalId : Nat) (vtEnv : MonoEnv) (rSelf : ResolvedTy)
    (vt : VTable) : Prop where
  sized : ∃ al, rSelf.pointee.layout = .Sized vt.size al ∧ vt.align = al
  cells_eq : rSelf.pointee.unsafe_cells = .Sized vt.cells
  methods_in_prog : ∀ slot fnName, vt.methods.get slot = some fnName →
    ∃ fn, prog.functions.get fnName = some fn
  spec :
    ∃ (vtd : PolyVTableDecl) (selfDestructRef? : Option ResolvedTraitRef),
      findVTableDecl? bundle globalId = .ok vtd ∧
      vt.trait_name = ⟨mkName vtd.traitId⟩ ∧
      resolvePoly? T bundle vtEnv vtd.selfTy true = .ok rSelf ∧
      VTableSelfDestructRefSpec T bundle globalId vtd vtEnv selfDestructRef? ∧
      (∀ slotIdx mFun, (slotIdx, mFun) ∈ vtd.methods →
        ∃ fnName fn, vt.methods.get ⟨mkName slotIdx⟩ = some fnName ∧ prog.functions.get fnName = some fn) ∧
      (∀ ss, ss ∈ vtd.superSlots →
        ∃ fnName fn, vt.methods.get ⟨mkName ss.slotIdx⟩ = some fnName ∧ prog.functions.get fnName = some fn) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        (∃ (slotIdx : Nat) (mFun : PolyFunRef) (key : MonoKey) (fn : Function),
          slot = ⟨mkName slotIdx⟩ ∧
          (slotIdx, mFun) ∈ vtd.methods ∧
          (∀ ss ∈ vtd.superSlots, mkName ss.slotIdx ≠ mkName slotIdx) ∧
          resolveCalleeFull? T bundle vtEnv (.Fun mFun) = .ok (.mono key) ∧
          tbl.fnOfKey key = some fnName ∧
          prog.functions.get fnName = some fn) ∨
        (∃ (ss : PolyVTableSuperSlot) (superVtName : VTableName) (fn : Function),
          slot = ⟨mkName ss.slotIdx⟩ ∧
          ss ∈ vtd.superSlots ∧
          SuperSlotTargetVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? ss.target superVtName ∧
          tbl.superGetter superVtName ss.superTraitId = some fnName ∧
          prog.functions.get fnName = some fn ∧
          SuperVTableGetterBody superVtName ss.superTraitId fn))

/-- Key-indexed program- and table-level validity of a lowered synthesized trait-impl vtable keyed
    by `(implId, vtEnv)` (`internSynthesizedVTable?`, `MiniRust/Poly/Monomorphize.lean:4005-4089`).
    Preserves the exact first-match branch precedence (`vtableMethodMap`, then
    `vtableMethodSlots.isNone`, then `dropSlot?`, then `superTraitSlots`) and pins every slot
    directly in `tbl` and `prog`. -/
structure SynthesizedVTableOk (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables)
    (implId : Nat) (vtEnv : MonoEnv) (rSelf : ResolvedTy)
    (vt : VTable) : Prop where
  sized : ∃ al, rSelf.pointee.layout = .Sized vt.size al ∧ vt.align = al
  cells_eq : rSelf.pointee.unsafe_cells = .Sized vt.cells
  methods_in_prog : ∀ slot fnName, vt.methods.get slot = some fnName →
    ∃ fn, prog.functions.get fnName = some fn
  spec :
    ∃ (timpl : PolyTraitImpl) (td : PolyTraitDecl) (selfPolyTy : PolyTyId)
      (selfDestructRef? : Option ResolvedTraitRef),
      findTraitImpl? bundle implId = .ok timpl ∧
      findTraitDecl? bundle timpl.traitId = .ok td ∧
      vt.trait_name = ⟨mkName td.id⟩ ∧
      timpl.implTypeArgs[0]? = some selfPolyTy ∧
      resolvePoly? T bundle vtEnv selfPolyTy true = .ok rSelf ∧
      (match td.selfDestructClauseIdx? with
       | some dIdx => ∃ dTrId dRef, timpl.impliedTraitRefs[dIdx]? = some dTrId ∧
           resolveTraitRef? T bundle vtEnv dTrId = .ok dRef ∧ selfDestructRef? = some dRef
       | none => selfDestructRef? = none) ∧
      (∀ slotIdx, slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) →
        ∃ fnName fn, vt.methods.get ⟨mkName slotIdx⟩ = some fnName ∧ prog.functions.get fnName = some fn) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ slotIdx, slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          ((∃ methodId methodFun concreteKey dynRecvTy shimAbi isByValueSelf concreteFn cfn fn,
              (td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = some (methodId, slotIdx) ∨
                (td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
                  td.vtableMethodSlots.isNone = true ∧ methodId = slotIdx)) ∧
              timpl.methods.find? (fun p => p.1 == methodId) = some (methodId, methodFun) ∧
              resolveVTableMethodShimSpec? T bundle td methodId vtEnv methodFun =
                .ok (concreteKey, dynRecvTy, shimAbi, isByValueSelf) ∧
              tbl.fnOfKey concreteKey = some concreteFn ∧
              prog.functions.get concreteFn = some cfn ∧
              tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByValueSelf = some fnName ∧
              prog.functions.get fnName = some fn) ∨
           (∃ dRef fn,
              td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
              td.vtableMethodSlots.isNone = false ∧
              td.dropSlot? = some slotIdx ∧
              selfDestructRef? = some dRef ∧
              tbl.dropShim td.id rSelf.ty dRef = some fnName ∧
              prog.functions.get fnName = some fn) ∨
           (∃ impIdx superTraitId superTrId superVtName fn,
              td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
              td.vtableMethodSlots.isNone = false ∧
              td.dropSlot? ≠ some slotIdx ∧
              td.superTraitSlots.find? (fun p => p.1 == slotIdx) = some (slotIdx, impIdx, superTraitId) ∧
              timpl.impliedTraitRefs[impIdx]? = some superTrId ∧
              SuperTraitRefVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? superTrId superVtName ∧
              tbl.superGetter superVtName superTraitId = some fnName ∧
              prog.functions.get fnName = some fn ∧
              SuperVTableGetterBody superVtName superTraitId fn)))

/-- Thin 3-way disjunction over the key-indexed vtable validity predicates
    `BuiltinSizedVTableOk`, `DeclaredVTableOk`, and `SynthesizedVTableOk`. -/
inductive VTableContentOk (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables) (vt : VTable) : Prop where
  | builtinSized (traitId : Nat) (pi : PointeeInfo) (dRef? : Option ResolvedTraitRef) :
      BuiltinSizedVTableOk T bundle prog tbl traitId pi dRef? vt →
      VTableContentOk T bundle prog tbl vt
  | declared (globalId : Nat) (vtEnv : MonoEnv) (rSelf : ResolvedTy) :
      DeclaredVTableOk T bundle prog tbl globalId vtEnv rSelf vt →
      VTableContentOk T bundle prog tbl vt
  | synthesized (implId : Nat) (vtEnv : MonoEnv) (rSelf : ResolvedTy) :
      SynthesizedVTableOk T bundle prog tbl implId vtEnv rSelf vt →
      VTableContentOk T bundle prog tbl vt

/-- Structural specification of a freshly interned builtin sized-trait vtable
    (`internBuiltinSizedVTable?`). -/
structure BuiltinSizedVTableInst (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (st0 st1 : MonoState) (vt : VTable) : Prop where
  spec :
    ∃ (td : PolyTraitDecl) (al : Specr.Align),
      findTraitDecl? bundle traitId = .ok td ∧
      vt.trait_name = ⟨mkName traitId⟩ ∧
      rSelf.pointee.layout = .Sized vt.size al ∧
      vt.align = al ∧
      rSelf.pointee.unsafe_cells = .Sized vt.cells ∧
      (∀ slotIdx, slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) →
        td.dropSlot? = some slotIdx ∧
        ∃ fnName, vt.methods.get ⟨mkName slotIdx⟩ = some fnName) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ (slotIdx : Nat) (dRef : ResolvedTraitRef) (s0 s1 : MonoState),
          slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          td.dropSlot? = some slotIdx ∧
          selfDestructRef? = some dRef ∧
          internDropShimForDestruct? T bundle traitId rSelf dRef s0 = .ok (fnName, s1) ∧
          MonoState.RawSub st0 s0 ∧ MonoState.RawSub s1 st1)

/-- Structural specification of a freshly interned declared vtable (`internVTable?`). -/
structure DeclaredVTableInst (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vt : VTable) : Prop where
  spec :
    ∃ (vtd : PolyVTableDecl) (rSelf : ResolvedTy) (al : Specr.Align)
      (selfDestructRef? : Option ResolvedTraitRef),
      findVTableDecl? bundle globalId = .ok vtd ∧
      resolvePoly? T bundle vtEnv vtd.selfTy true = .ok rSelf ∧
      VTableSelfDestructRefSpec T bundle globalId vtd vtEnv selfDestructRef? ∧
      vt.trait_name = ⟨mkName vtd.traitId⟩ ∧
      rSelf.pointee.layout = .Sized vt.size al ∧
      vt.align = al ∧
      rSelf.pointee.unsafe_cells = .Sized vt.cells ∧
      (∀ slotIdx mFun, (slotIdx, mFun) ∈ vtd.methods →
        ∃ fnName, vt.methods.get ⟨mkName slotIdx⟩ = some fnName) ∧
      (∀ ss, ss ∈ vtd.superSlots →
        ∃ fnName, vt.methods.get ⟨mkName ss.slotIdx⟩ = some fnName) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        (∃ (slotIdx : Nat) (mFun : PolyFunRef) (s0 s1 : MonoState),
          slot = ⟨mkName slotIdx⟩ ∧
          (slotIdx, mFun) ∈ vtd.methods ∧
          (∀ ss ∈ vtd.superSlots, mkName ss.slotIdx ≠ mkName slotIdx) ∧
          AssignedByFunSub s0 ∧
          resolveCallee? T bundle vtEnv (.Fun mFun) s0 = .ok (fnName, s1) ∧
          MonoState.RawSub st0 s0 ∧ MonoState.RawSub s1 st1) ∨
        (∃ (ss : PolyVTableSuperSlot) (superVtName : VTableName) (sPre s0 s1 : MonoState),
          slot = ⟨mkName ss.slotIdx⟩ ∧
          ss ∈ vtd.superSlots ∧
          AssignedByFunSub sPre ∧
          SuperSlotTargetVTableRawStep T bundle vtEnv rSelf selfDestructRef? ss.target sPre s0 superVtName ∧
          internSuperVTableGetter? superVtName ss.superTraitId s0 = (fnName, s1) ∧
          MonoState.RawSub st0 sPre ∧ MonoState.RawSub s1 st1))

/-- Structural specification of a freshly interned synthesized trait-impl vtable
    (`internSynthesizedVTable?`). -/
structure SynthesizedVTableInst (T : Type) [Target T] (bundle : PolyBundle)
    (implId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vt : VTable) : Prop where
  spec :
    ∃ (timpl : PolyTraitImpl) (td : PolyTraitDecl) (selfPolyTy : PolyTyId)
      (rSelf : ResolvedTy) (al : Specr.Align) (selfDestructRef? : Option ResolvedTraitRef),
      findTraitImpl? bundle implId = .ok timpl ∧
      findTraitDecl? bundle timpl.traitId = .ok td ∧
      timpl.implTypeArgs[0]? = some selfPolyTy ∧
      resolvePoly? T bundle vtEnv selfPolyTy true = .ok rSelf ∧
      (match td.selfDestructClauseIdx? with
       | some dIdx => ∃ dTrId dRef, timpl.impliedTraitRefs[dIdx]? = some dTrId ∧
           resolveTraitRef? T bundle vtEnv dTrId = .ok dRef ∧ selfDestructRef? = some dRef
       | none => selfDestructRef? = none) ∧
      vt.trait_name = ⟨mkName td.id⟩ ∧
      rSelf.pointee.layout = .Sized vt.size al ∧
      vt.align = al ∧
      rSelf.pointee.unsafe_cells = .Sized vt.cells ∧
      (∀ slotIdx, slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) →
        ∃ fnName, vt.methods.get ⟨mkName slotIdx⟩ = some fnName) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ (slotIdx : Nat) (s0 s1 : MonoState),
          slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          MonoState.RawSub s1 st1 ∧
          ((∃ methodId methodFun,
              AssignedByFunSub s0 ∧
              MonoState.RawSub st0 s0 ∧
              (td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = some (methodId, slotIdx) ∨
                (td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
                  td.vtableMethodSlots.isNone = true ∧ methodId = slotIdx)) ∧
              timpl.methods.find? (fun p => p.1 == methodId) = some (methodId, methodFun) ∧
              internVTableMethodShim? T bundle td methodId vtEnv methodFun s0 = .ok (fnName, s1)) ∨
           (∃ dRef,
              AssignedByFunSub s0 ∧
              MonoState.RawSub st0 s0 ∧
              td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
              td.vtableMethodSlots.isNone = false ∧
              td.dropSlot? = some slotIdx ∧
              selfDestructRef? = some dRef ∧
              internDropShimForDestruct? T bundle td.id rSelf dRef s0 = .ok (fnName, s1)) ∨
           (∃ impIdx superTraitId superTrId superVtName sPre,
              AssignedByFunSub sPre ∧
              td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
              td.vtableMethodSlots.isNone = false ∧
              td.dropSlot? ≠ some slotIdx ∧
              td.superTraitSlots.find? (fun p => p.1 == slotIdx) = some (slotIdx, impIdx, superTraitId) ∧
              timpl.impliedTraitRefs[impIdx]? = some superTrId ∧
              SuperTraitRefVTableRawStep T bundle vtEnv rSelf selfDestructRef? superTrId sPre s0 superVtName ∧
              MonoState.RawSub st0 sPre ∧
              internSuperVTableGetter? superVtName superTraitId s0 = (fnName, s1))))

/-- Unified inductive judgment over all three vtable-interning mechanisms. -/
inductive VTableContentInst (T : Type) [Target T] (bundle : PolyBundle)
    (st0 st1 : MonoState) (vt : VTable) : Prop where
  | builtinSized (traitId : Nat) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef) :
      BuiltinSizedVTableInst T bundle traitId rSelf selfDestructRef? st0 st1 vt →
      VTableContentInst T bundle st0 st1 vt
  | declared (globalId : Nat) (vtEnv : MonoEnv) :
      DeclaredVTableInst T bundle globalId vtEnv st0 st1 vt →
      VTableContentInst T bundle st0 st1 vt
  | synthesized (implId : Nat) (vtEnv : MonoEnv) :
      SynthesizedVTableInst T bundle implId vtEnv st0 st1 vt →
      VTableContentInst T bundle st0 st1 vt

/-- Pending-aware key-indexed vtable cache invariant for `st.builtinSizedVTables`,
    `st.vtableAssigned`, and `st.synthVTables`. Every non-pending cached vtable name resolves in
    `prog.vtables` and satisfies its exact key-indexed validity predicate linked into `tbl`. -/
def VTableCacheWfPending (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pending : List VTableName) (st : MonoState) : Prop :=
  (∀ tid pi dRef? vtName, ((tid, pi, dRef?), vtName) ∈ st.builtinSizedVTables →
    vtName ∈ pending ∨
    ∃ vt, prog.vtables.get vtName = some vt ∧
      BuiltinSizedVTableOk T bundle prog tbl tid pi dRef? vt) ∧
  (∀ (k : VTableMonoKey) vtName, (k, vtName) ∈ st.vtableAssigned →
    vtName ∈ pending ∨
    ∃ rSelf vt, prog.vtables.get vtName = some vt ∧
      DeclaredVTableOk T bundle prog tbl k.globalId k.env rSelf vt) ∧
  (∀ implId env vtName, ((implId, env), vtName) ∈ st.synthVTables →
    vtName ∈ pending ∨
    ∃ rSelf vt, prog.vtables.get vtName = some vt ∧
      SynthesizedVTableOk T bundle prog tbl implId env rSelf vt)

/-- Cache invariant (`pending = []`) for all interned vtables in `st`. -/
def VTableCacheWf (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (st : MonoState) : Prop :=
  VTableCacheWfPending T bundle prog tbl [] st

theorem VTableCacheWf.of_empty (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (st : MonoState)
    (hb : st.builtinSizedVTables = [])
    (hv : st.vtableAssigned = [])
    (hs : st.synthVTables = []) :
    VTableCacheWf T bundle prog tbl st := by
  refine ⟨fun _ _ _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_⟩
  · rw [hb] at h; cases h
  · rw [hv] at h; cases h
  · rw [hs] at h; cases h

/-- Key-indexed table-level soundness invariant over `tbl.vtOfKey`, `tbl.synthVtOf`, and
    `tbl.builtinVtOf`. -/
structure VTableTableWf (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables) : Prop where
  declared_ok : ∀ (k : VTableMonoKey) (vtName : VTableName),
    tbl.vtOfKey k = some vtName →
    ∃ env' rSelf vt,
      env' == k.env ∧
      prog.vtables.get vtName = some vt ∧
      DeclaredVTableOk T bundle prog tbl k.globalId env' rSelf vt
  synth_ok : ∀ (implId : Nat) (vtEnv : MonoEnv) (vtName : VTableName),
    tbl.synthVtOf implId vtEnv = some vtName →
    ∃ env' rSelf vt,
      env' == vtEnv ∧
      prog.vtables.get vtName = some vt ∧
      SynthesizedVTableOk T bundle prog tbl implId env' rSelf vt
  builtin_ok : ∀ (tid : Nat) (pi : PointeeInfo) (dRef? : Option ResolvedTraitRef) (vtName : VTableName),
    tbl.builtinVtOf tid pi dRef? = some vtName →
    ∃ dRef' vt,
      optTrBeqExact dRef' dRef? = true ∧
      prog.vtables.get vtName = some vt ∧
      BuiltinSizedVTableOk T bundle prog tbl tid pi dRef' vt

theorem VTableTableWf.of_ofState {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {st : MonoState} {reachGlobals : List Nat}
    (hwf : VTableCacheWf T bundle prog (MonoTables.ofState st reachGlobals) st) :
    VTableTableWf T bundle prog (MonoTables.ofState st reachGlobals) where
  declared_ok k vtName htbl := by
    dsimp only [MonoTables.ofState] at htbl
    cases hfind : st.vtableAssigned.reverse.find? (fun p => p.1 == k) with
    | none => rw [hfind] at htbl; cases htbl
    | some p =>
      rw [hfind] at htbl
      simp only [Option.map_some, Option.some.injEq] at htbl
      have hpred := List.find?_some hfind
      have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
      rcases p with ⟨k', nm⟩
      dsimp only at htbl hpred
      rw [htbl] at hmem
      have hgid : k'.globalId = k.globalId := by
        cases k; cases k'
        simp only [BEq.beq] at hpred
        exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hpred).1
      have henv : (k'.env == k.env) = true := by
        cases k; cases k'
        simp only [BEq.beq] at hpred
        exact (Bool.and_eq_true _ _ |>.mp hpred).2
      rcases (hwf.2.1 k' vtName hmem).resolve_left (by simp) with ⟨rSelf, vt, hvt, hok⟩
      rw [hgid] at hok
      exact ⟨k'.env, rSelf, vt, henv, hvt, hok⟩
  synth_ok implId vtEnv vtName htbl := by
    dsimp only [MonoTables.ofState] at htbl
    cases hfind : st.synthVTables.reverse.find? (fun p => p.1 == (implId, vtEnv)) with
    | none => rw [hfind] at htbl; cases htbl
    | some p =>
      rw [hfind] at htbl
      simp only [Option.map_some, Option.some.injEq] at htbl
      have hpred := List.find?_some hfind
      have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
      rcases p with ⟨⟨iid', env'⟩, nm⟩
      dsimp only at htbl hpred
      rw [htbl] at hmem
      simp only [BEq.beq] at hpred
      rcases Bool.and_eq_true _ _ |>.mp hpred with ⟨hiid, henv⟩
      have hiidEq : iid' = implId := of_decide_eq_true hiid
      subst hiidEq
      rcases (hwf.2.2 iid' env' vtName hmem).resolve_left (by simp) with ⟨rSelf, vt, hvt, hok⟩
      exact ⟨env', rSelf, vt, henv, hvt, hok⟩
  builtin_ok tid pi dRef? vtName htbl := by
    dsimp only [MonoTables.ofState] at htbl
    cases hfind : st.builtinSizedVTables.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == pi && optTrBeqExact p.1.2.2 dRef?) with
    | none => rw [hfind] at htbl; cases htbl
    | some p =>
      rw [hfind] at htbl
      simp only [Option.map_some, Option.some.injEq] at htbl
      have hpred := List.find?_some hfind
      have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
      rcases p with ⟨⟨tid', pi', dRef'⟩, nm⟩
      dsimp only at htbl hpred
      rw [htbl] at hmem
      rcases Bool.and_eq_true _ _ |>.mp hpred with ⟨hrest, hdref⟩
      rcases Bool.and_eq_true _ _ |>.mp hrest with ⟨htid, hpi⟩
      have htidEq : tid' = tid := of_decide_eq_true htid
      have hpiEq : pi' = pi := beq_iff_eq.mp hpi
      subst htidEq; subst hpiEq
      rcases (hwf.1 tid' pi' dRef' vtName hmem).resolve_left (by simp) with ⟨vt, hvt, hok⟩
      exact ⟨dRef', vt, hdref, hvt, hok⟩

private theorem internDropShimForDestruct?_mem_exact {T : Type} [Target T] {bundle : PolyBundle}
    {traitId : Nat} {rSelf : ResolvedTy} {dRef : ResolvedTraitRef}
    {s0 s1 : MonoState} {fnName : FnName}
    (h : internDropShimForDestruct? T bundle traitId rSelf dRef s0 = .ok (fnName, s1)) :
    ∃ dRef', dRef'.beqExact dRef = true ∧ ((traitId, rSelf.ty, dRef'), fnName) ∈ s1.dropShims := by
  unfold internDropShimForDestruct? at h
  dsimp only at h
  split at h
  · rename_i k _ hfind
    have hpred := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases k with ⟨ktid, kty, kdref⟩
    dsimp only at hpred
    rcases hpred with ⟨⟨rfl, rfl⟩, hdref⟩
    exact ⟨kdref, hdref, hmem⟩
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    · cases h; exact ⟨_, resolvedTraitRef_beqExact_self _, List.mem_cons_self ..⟩
    · split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      cases h; exact ⟨_, resolvedTraitRef_beqExact_self _, List.mem_cons_self ..⟩

private theorem internDropShimForDestruct?_assignedByFunSub {T : Type} [Target T] {bundle : PolyBundle}
    {traitId : Nat} {rSelf : ResolvedTy} {dRef : ResolvedTraitRef}
    {s0 s1 : MonoState} {fnName : FnName}
    (habf0 : AssignedByFunSub s0)
    (h : internDropShimForDestruct? T bundle traitId rSelf dRef s0 = .ok (fnName, s1)) :
    AssignedByFunSub s1 := by
  unfold internDropShimForDestruct? at h
  dsimp only at h
  split at h
  · cases h; exact habf0
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    · cases h; exact habf0
    · split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      have hst := (Prod.mk.inj (Except.ok.inj h)).2
      rw [← hst]
      exact (internInst_spec habf0 (rfl : internInst s0 _ = internInst s0 _)).2

private theorem internBuiltinSizedVTable?_vtMonotone {T : Type} [Target T] {bundle : PolyBundle}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 : MonoState} {vtName : VTableName}
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1)) :
    VtMonotone st0 st1 := by
  unfold internBuiltinSizedVTable? at hint
  dsimp only at hint
  split at hint
  · cases hint; exact VtMonotone.refl st0
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hint
    cases hlay : rSelf.pointee.layout with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
    | Sized sz al =>
      rw [hlay] at hint; dsimp only at hint
      cases hcells : rSelf.pointee.unsafe_cells with
      | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
      | Sized cells =>
        rw [hcells] at hint; dsimp only at hint
        cases htd : findTraitDecl? bundle traitId with
        | error _ => rw [htd] at hint; cases hint
        | ok td =>
          rw [htd] at hint; dsimp only at hint
          split at hint
          · cases hint
          · rename_i res hfor
            cases hint
            let cur0 : MonoState := {
              st0 with
                builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st0.nextVTableId⟩) :: st0.builtinSizedVTables
                nextVTableId := st0.nextVTableId + 1
            }
            have hvt0 : VtMonotone st0 cur0 := {
              next_le := Nat.le_succ _
              below hb := by
                refine ⟨fun nm vt hget => ?_, fun k nm hmem => ?_, fun k nm hmem => ?_, fun k nm hmem => ?_⟩
                · rcases hb.1 nm vt hget with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
                · rcases List.mem_cons.mp hmem with ⟨_, rfl⟩ | htail
                  · exact ⟨st0.nextVTableId, Nat.lt_succ_self _, rfl⟩
                  · rcases hb.2.1 k nm htail with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
                · rcases hb.2.2.1 k nm hmem with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
                · rcases hb.2.2.2 k nm hmem with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
              vt_sub _ _ _ _ h := h
              vt_range _ _ h := Or.inl ⟨_, h, rfl⟩
              builtin_range _ _ h := by
                rcases List.mem_cons.mp h with ⟨_, rfl⟩ | htail
                · exact Or.inr ⟨st0.nextVTableId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
                · exact Or.inl htail
              vtAssigned_range _ _ h := Or.inl h
              synth_range _ _ h := Or.inl h
            }
            have hforVt : SameVtCaches cur0 res.1 :=
              list_forIn_except_rel _ (cur0, SpecMap.empty) res _
                SameVtCaches SameVtCaches.refl (fun _ _ _ => SameVtCaches.trans)
                (fun slotIdx _ p stepOut hstep => by
                  try dsimp only at hstep
                  split at hstep
                  · cases hdr : selfDestructRef? with
                    | none => rw [hdr] at hstep; cases hstep
                    | some dRef =>
                      rw [hdr] at hstep; dsimp only at hstep
                      cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                      | error _ => rw [hd] at hstep; cases hstep
                      | ok r => rw [hd] at hstep; cases hstep; exact ⟨_, rfl, internDropShimForDestruct?_sameVtCaches hd⟩
                  · cases hstep)
                hfor
            have hmRes : VtMonotone cur0 res.1 := hforVt.to_vtMonotone
            have hm0Res : VtMonotone st0 res.1 := VtMonotone.trans hvt0 hmRes
            let vt0 : VTable := {
              trait_name := ⟨mkName traitId⟩, size := sz, align := al, cells := cells, methods := res.2
            }
            exact {
              next_le := hm0Res.next_le
              below := fun hb => by
                have hbRes := hm0Res.below hb
                refine ⟨fun nm vt hget => ?_, hbRes.2.1, hbRes.2.2.1, hbRes.2.2.2⟩
                rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
                · exact ⟨st0.nextVTableId, by rw [hforVt.nextVt_eq]; exact Nat.lt_succ_self _, rfl⟩
                · exact hbRes.1 nm vt hprev
              vt_sub := fun hb hle nm vt h0 => by
                have hres0 := hm0Res.vt_sub hb hle nm vt h0
                rcases hb.1 nm vt h0 with ⟨id, hid, rfl⟩
                have hne : (⟨mkName id⟩ : VTableName) ≠ ⟨mkName st0.nextVTableId⟩ :=
                  vtableName_mkName_ne
                    (Nat.lt_of_lt_of_le (Nat.lt_trans hid (by rw [hforVt.nextVt_eq]; exact Nat.lt_succ_self _)) hle)
                    (Nat.lt_of_lt_of_le (by rw [hforVt.nextVt_eq]; exact Nat.lt_succ_self _) hle)
                    (Nat.ne_of_lt hid)
                exact (specMap_get_insert_ne _ hne.symm vt0).trans hres0
              vt_range := fun nm vt hget => by
                rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
                · exact Or.inr ⟨st0.nextVTableId, Nat.le_refl _,
                    by rw [hforVt.nextVt_eq]; exact Nat.lt_succ_self _, rfl⟩
                · exact hm0Res.vt_range nm vt hprev
              builtin_range := hm0Res.builtin_range
              vtAssigned_range := hm0Res.vtAssigned_range
              synth_range := hm0Res.synth_range
            }

private theorem list_forIn_except_forall {α β : Type} (xs : List α) (b0 : β)
    (f : α → β → Except String (ForInStep β)) (res : β) (P : α → Prop)
    (hf : ∀ x b b', f x b = .ok (ForInStep.yield b') → P x)
    (hdone : ∀ x b b', f x b = .ok (ForInStep.done b') → False)
    (hfor : forIn xs b0 f = .ok res) : ∀ x ∈ xs, P x := by
  induction xs generalizing b0 with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    rw [List.forIn_cons] at hfor
    obtain ⟨step, hstep, hfor⟩ := except_bind_ok hfor
    cases step with
    | done b' => exact False.elim (hdone y b0 b' hstep)
    | yield b' =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hf x b0 b' hstep
      · exact ih b' hfor x hrest

private theorem builtinSizedVTable_fresh_core {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable}
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1))
    (hfresh : st1.nextVTableId ≠ st0.nextVTableId)
    (hvt_prog : ∀ nm v, st1.vtables.get nm = some v → prog.vtables.get nm = some v)
    (hvt : prog.vtables.get vtName = some vt) :
    BuiltinSizedVTableInst T bundle traitId rSelf selfDestructRef? st0 st1 vt := by
  unfold internBuiltinSizedVTable? at hint
  dsimp only at hint
  split at hint
  · cases hint; exact absurd rfl hfresh
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hint
    cases hlay : rSelf.pointee.layout with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
    | Sized sz al =>
      rw [hlay] at hint; dsimp only at hint
      cases hcells : rSelf.pointee.unsafe_cells with
      | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
      | Sized cells =>
        rw [hcells] at hint; dsimp only at hint
        cases htd : findTraitDecl? bundle traitId with
        | error _ => rw [htd] at hint; cases hint
        | ok td =>
          rw [htd] at hint; dsimp only at hint
          split at hint
          · cases hint
          · rename_i res hfor
            cases hint
            have hcur0Sub : MonoState.RawSub st0
                { st0 with
                  builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st0.nextVTableId⟩) :: st0.builtinSizedVTables
                  nextVTableId := st0.nextVTableId + 1 } :=
              { MonoState.RawSub.refl st0 with nextVt_le := Nat.le_succ _, builtin_ext := ⟨[_], rfl⟩ }
            let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
            have hdom : ∀ slotIdx ∈ slots,
                td.dropSlot? = some slotIdx ∧ ∃ fnName, res.2.get ⟨mkName slotIdx⟩ = some fnName := by
              have hdom0 : ∀ slotIdx ∈ slots, ∃ fnName, res.2.get ⟨mkName slotIdx⟩ = some fnName :=
                specMap_forIn_dom_lemma slots (fun si => (⟨mkName si⟩ : TraitMethodName)) _
                  (fun slotIdx a b hstep => by
                    try dsimp only at hstep
                    split at hstep
                    · cases hdr : selfDestructRef? with
                      | none => rw [hdr] at hstep; cases hstep
                      | some dRef =>
                        rw [hdr] at hstep; dsimp only at hstep
                        cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef a.1 with
                        | error _ => rw [hd] at hstep; cases hstep
                        | ok r => rw [hd] at hstep; cases hstep; exact ⟨r.2, r.1, rfl⟩
                    · cases hstep)
                  hfor
              intro slotIdx hmem
              have hdropSlot : td.dropSlot? = some slotIdx := by
                refine list_forIn_except_forall slots _ _ res (fun si => td.dropSlot? = some si)
                  (fun si p _ hstep => by
                    split at hstep
                    · exact beq_iff_eq.mp (by assumption)
                    · cases hstep)
                  (fun si p _ hstep => by
                    split at hstep
                    · split at hstep
                      · split at hstep <;> cases hstep
                      · cases hstep
                    · cases hstep)
                  hfor slotIdx hmem
              exact ⟨hdropSlot, hdom0 slotIdx hmem⟩
            let Inv : MonoState × SpecMap TraitMethodName FnName → Prop := fun p =>
              MonoState.RawSub st0 p.1 ∧
              ∀ slot fnName, p.2.get slot = some fnName →
                ∃ (slotIdx : Nat) (dRef : ResolvedTraitRef) (s0 s1 : MonoState),
                  slot = ⟨mkName slotIdx⟩ ∧
                  slotIdx ∈ slots ∧
                  td.dropSlot? = some slotIdx ∧
                  selfDestructRef? = some dRef ∧
                  internDropShimForDestruct? T bundle traitId rSelf dRef s0 = .ok (fnName, s1) ∧
                  MonoState.RawSub st0 s0 ∧ MonoState.RawSub s1 p.1
            have hinit : Inv
                ({ st0 with
                   builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st0.nextVTableId⟩) :: st0.builtinSizedVTables
                   nextVTableId := st0.nextVTableId + 1 }, SpecMap.empty) := by
              refine ⟨hcur0Sub, fun slot fnName hget => ?_⟩
              rw [specMap_get_empty_none] at hget; cases hget
            have hinv : Inv res := by
              refine list_forIn_except_inv slots _ res _ Inv hinit (fun slotIdx hmem p hp step hstep => ?_) hfor
              try dsimp only at hstep
              split at hstep
              · rename_i hdrop
                cases hdr : selfDestructRef? with
                | none => rw [hdr] at hstep; cases hstep
                | some dRef =>
                  rw [hdr] at hstep; dsimp only at hstep
                  cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                  | error _ => rw [hd] at hstep; cases hstep
                  | ok r =>
                    rw [hd] at hstep; cases hstep
                    have hraw := internDropShimForDestruct?_rawSub T bundle traitId rSelf dRef p.1 r.2 r.1 hd
                    refine ⟨MonoState.RawSub.trans hp.1 hraw, fun slot fnName hget => ?_⟩
                    rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
                    · exact ⟨slotIdx, dRef, p.1, r.2, rfl, hmem, beq_iff_eq.mp hdrop, hdr, hd, hp.1,
                        MonoState.RawSub.refl _⟩
                    · rcases hp.2 slot fnName hprev with
                        ⟨si, dr, s0, s1, hsl, hsi, hdrp, hsr, hdi, hs0, hs1⟩
                      exact ⟨si, dr, s0, s1, hsl, hsi, hdrp, hsr, hdi, hs0, MonoState.RawSub.trans hs1 hraw⟩
              · cases hstep
            have hgetVt : ({ res.1 with vtables := (res.1.vtables.insert ⟨mkName st0.nextVTableId⟩
                { trait_name := ⟨mkName traitId⟩, size := sz, align := al, cells := cells, methods := res.2 }).2 }.vtables.get
                ⟨mkName st0.nextVTableId⟩) =
                some { trait_name := ⟨mkName traitId⟩, size := sz, align := al, cells := cells, methods := res.2 } := by
              dsimp only; exact specMap_get_insert_self _ _ _
            have hprog := hvt_prog _ _ hgetVt
            rw [hvt] at hprog
            cases hprog
            refine ⟨⟨td, al, htd, rfl, hlay, rfl, hcells, hdom, fun slot fnName hget => ?_⟩⟩
            rcases hinv.2 slot fnName hget with ⟨si, dr, s0, s1, hsl, hsi, hdrp, hsr, hdi, hs0, hs1⟩
            exact ⟨si, dr, s0, s1, hsl, hsi, hdrp, hsr, hdi, hs0, { hs1 with }⟩

theorem internBuiltinSizedVTable?_fresh_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable}
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1))
    (hfresh : st1.nextVTableId ≠ st0.nextVTableId)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hvt : prog.vtables.get vtName = some vt) :
    BuiltinSizedVTableInst T bundle traitId rSelf selfDestructRef? st0 st1 vt :=
  builtinSizedVTable_fresh_core hint hfresh hemb.vtables_sub hvt

private theorem internBuiltinSizedVTable?_mem_cache {T : Type} [Target T] {bundle : PolyBundle}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 : MonoState} {vtName : VTableName}
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1)) :
    ∃ dRef', optTrBeqExact dRef' selfDestructRef? = true ∧
      ((traitId, rSelf.pointee, dRef'), vtName) ∈ st1.builtinSizedVTables := by
  unfold internBuiltinSizedVTable? at hint
  dsimp only at hint
  split at hint
  · rename_i k _ hfind
    have hpred := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    cases hint
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact ⟨k.2.2, hpred.2, by rw [← hpred.1.1, ← hpred.1.2]; exact hmem⟩
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hint
    cases hlay : rSelf.pointee.layout with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
    | Sized sz al =>
      rw [hlay] at hint; dsimp only at hint
      cases hcells : rSelf.pointee.unsafe_cells with
      | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
      | Sized cells =>
        rw [hcells] at hint; dsimp only at hint
        cases htd : findTraitDecl? bundle traitId with
        | error _ => rw [htd] at hint; cases hint
        | ok td =>
          rw [htd] at hint; dsimp only at hint
          split at hint
          · cases hint
          · rename_i res hfor
            cases hint
            have hsame : res.1.builtinSizedVTables =
                ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st0.nextVTableId⟩) :: st0.builtinSizedVTables :=
              list_forIn_except_inv _ _ res _
                (fun p => p.1.builtinSizedVTables =
                  ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st0.nextVTableId⟩) :: st0.builtinSizedVTables)
                rfl
                (fun _ _ p hp _ hstep => by
                  try dsimp only at hstep
                  split at hstep
                  · cases hdr : selfDestructRef? with
                    | none => rw [hdr] at hstep; cases hstep
                    | some dRef =>
                      rw [hdr] at hstep; dsimp only at hstep
                      cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                      | error _ => rw [hd] at hstep; cases hstep
                      | ok r => rw [hd] at hstep; cases hstep; rw [hdr] at hp; exact (internDropShimForDestruct?_sameVtCaches hd).builtin_eq.trans hp
                  · cases hstep)
                hfor
            exact ⟨selfDestructRef?, optTrBeqExact_self selfDestructRef?,
              by change _ ∈ res.1.builtinSizedVTables; rw [hsame]; exact List.mem_cons_self ..⟩

private theorem internBuiltinSizedVTable?_assignedByFunSub {T : Type} [Target T] {bundle : PolyBundle}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 : MonoState} {vtName : VTableName}
    (habf0 : AssignedByFunSub st0)
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1)) :
    AssignedByFunSub st1 := by
  unfold internBuiltinSizedVTable? at hint
  dsimp only at hint
  split at hint
  · cases hint; exact habf0
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hint
    cases hlay : rSelf.pointee.layout with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
    | Sized sz al =>
      rw [hlay] at hint; dsimp only at hint
      cases hcells : rSelf.pointee.unsafe_cells with
      | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
      | Sized cells =>
        rw [hcells] at hint; dsimp only at hint
        cases htd : findTraitDecl? bundle traitId with
        | error _ => rw [htd] at hint; cases hint
        | ok td =>
          rw [htd] at hint; dsimp only at hint
          split at hint
          · cases hint
          · rename_i res hfor
            cases hint
            exact list_forIn_except_inv _ _ res _ (fun p => AssignedByFunSub p.1) habf0
              (fun _ _ p hp _ hstep => by
                try dsimp only at hstep
                split at hstep
                · cases hdr : selfDestructRef? with
                  | none => rw [hdr] at hstep; cases hstep
                  | some dRef =>
                    rw [hdr] at hstep; dsimp only at hstep
                    cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                    | error _ => rw [hd] at hstep; cases hstep
                    | ok r => rw [hd] at hstep; cases hstep; exact internDropShimForDestruct?_assignedByFunSub hp hd
                · cases hstep)
              hfor

private theorem builtinSizedVTable_cache_pres {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pending : List VTableName}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 stEnd : MonoState} {vtName : VTableName}
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1))
    (hrawEnd : MonoState.RawSub st1 stEnd)
    (hembEnd : MonoTables.Embedded stEnd prog tbl)
    (hcohEnd : MonoState.CachesCoherent T bundle stEnd)
    (hvt_prog : ∀ nm v, st1.vtables.get nm = some v → prog.vtables.get nm = some v)
    (hcache : VTableCacheWfPending T bundle prog tbl pending st0)
    (hbelow : VtBelow st0)
    (hdrops : ∀ k nm, (k, nm) ∈ stEnd.dropShims → ∃ fn, prog.functions.get nm = some fn) :
    VTableCacheWfPending T bundle prog tbl pending st1 ∧ VtBelow st1 := by
  have hm := internBuiltinSizedVTable?_vtMonotone hint
  have hbelow1 := hm.below hbelow
  by_cases hfresh : st1.nextVTableId ≠ st0.nextVTableId
  · have hvtEx : ∃ vt, st1.vtables.get vtName = some vt ∧
        st1.builtinSizedVTables =
          ((traitId, rSelf.pointee, selfDestructRef?), vtName) :: st0.builtinSizedVTables ∧
        st1.vtableAssigned = st0.vtableAssigned ∧
        st1.synthVTables = st0.synthVTables := by
      unfold internBuiltinSizedVTable? at hint
      dsimp only at hint
      split at hint
      · cases hint; exact absurd rfl hfresh
      · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
          throwThe, MonadExceptOf.throw] at hint
        cases hlay : rSelf.pointee.layout with
        | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
        | Sized sz al =>
          rw [hlay] at hint; dsimp only at hint
          cases hcells : rSelf.pointee.unsafe_cells with
          | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
          | Sized cells =>
            rw [hcells] at hint; dsimp only at hint
            cases htd : findTraitDecl? bundle traitId with
            | error _ => rw [htd] at hint; cases hint
            | ok td =>
              rw [htd] at hint; dsimp only at hint
              split at hint
              · cases hint
              · rename_i res hfor
                cases hint
                have hcaches := list_forIn_except_inv _ _ res _
                  (fun p => p.1.builtinSizedVTables =
                      ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st0.nextVTableId⟩) :: st0.builtinSizedVTables ∧
                    p.1.vtableAssigned = st0.vtableAssigned ∧
                    p.1.synthVTables = st0.synthVTables)
                  ⟨rfl, rfl, rfl⟩
                  (fun _ _ p hp _ hstep => by
                    try dsimp only at hstep
                    split at hstep
                    · cases hdr : selfDestructRef? with
                      | none => rw [hdr] at hstep; cases hstep
                      | some dRef =>
                        rw [hdr] at hstep; dsimp only at hstep
                        cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                        | error _ => rw [hd] at hstep; cases hstep
                        | ok r =>
                          rw [hd] at hstep; cases hstep
                          have hs := internDropShimForDestruct?_sameVtCaches hd
                          rw [hdr] at hp
                          exact ⟨hs.builtin_eq.trans hp.1, hs.vtAssigned_eq.trans hp.2.1, hs.synth_eq.trans hp.2.2⟩
                    · cases hstep)
                  hfor
                exact ⟨_, specMap_get_insert_self _ _ _, hcaches.1, hcaches.2.1, hcaches.2.2⟩
    rcases hvtEx with ⟨vt, hvt1, hbi1, hva1, hsv1⟩
    have hvtProg := hvt_prog vtName vt hvt1
    rcases (builtinSizedVTable_fresh_core hint hfresh hvt_prog hvtProg).spec with
      ⟨td, al, htd, htn, hlay, hal, hcells, hdom, hmethods⟩
    have hslotLink : ∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ (slotIdx : Nat) (dRef : ResolvedTraitRef) (fn : Function),
          slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          td.dropSlot? = some slotIdx ∧
          selfDestructRef? = some dRef ∧
          tbl.dropShim traitId rSelf.ty dRef = some fnName ∧
          prog.functions.get fnName = some fn := by
      intro slot fnName hget
      rcases hmethods slot fnName hget with ⟨si, dRef, s0, s1, hsl, hsi, hdrp, hsdr, hd, _, hs1⟩
      rcases internDropShimForDestruct?_mem_exact hd with ⟨dRef', hdrefEq, hmemD⟩
      have hrawS1 : MonoState.RawSub s1 stEnd := MonoState.RawSub.trans hs1 hrawEnd
      have htblD := dropShim_mem_to_tbl hembEnd hcohEnd hrawS1 hmemD hdrefEq
      rcases hrawS1.dropShims_ext with ⟨pref, hpref⟩
      rcases hdrops (traitId, rSelf.ty, dRef') fnName (by rw [hpref]; exact List.mem_append_right pref hmemD) with
        ⟨fn, hfn⟩
      exact ⟨si, dRef, fn, hsl, hsi, hdrp, hsdr, htblD, hfn⟩
    have hmethodsFn : ∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ fn, prog.functions.get fnName = some fn := by
      intro slot fnName hget
      rcases hslotLink slot fnName hget with ⟨_, _, fn, _, _, _, _, _, hfn⟩
      exact ⟨fn, hfn⟩
    have hok : BuiltinSizedVTableOk T bundle prog tbl traitId rSelf.pointee selfDestructRef? vt :=
      ⟨htn, ⟨al, hlay, hal⟩, hcells, hmethodsFn, td, rSelf, htd, rfl,
        (fun si hsi =>
          let ⟨hdrp, fnName, hfn⟩ := hdom si hsi
          let ⟨fn, hprog⟩ := hmethodsFn ⟨mkName si⟩ fnName hfn
          ⟨hdrp, fnName, fn, hfn, hprog⟩),
        hslotLink⟩
    refine ⟨⟨?_, ?_, ?_⟩, hbelow1⟩
    · intro tid' pi' dRef' nm' hmem
      rw [hbi1] at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        exact Or.inr ⟨vt, hvtProg, hok⟩
      · exact hcache.1 tid' pi' dRef' nm' htail
    · intro k nm' hmem; rw [hva1] at hmem; exact hcache.2.1 k nm' hmem
    · intro iid env nm' hmem; rw [hsv1] at hmem; exact hcache.2.2 iid env nm' hmem
  · have hsame : st1 = st0 := by
      unfold internBuiltinSizedVTable? at hint
      dsimp only at hint
      split at hint
      · cases hint; rfl
      · exfalso; apply hfresh
        simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
          throwThe, MonadExceptOf.throw] at hint
        cases hlay : rSelf.pointee.layout with
        | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hint; cases hint
        | Sized sz al =>
          rw [hlay] at hint; dsimp only at hint
          cases hcells : rSelf.pointee.unsafe_cells with
          | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at hint; cases hint
          | Sized cells =>
            rw [hcells] at hint; dsimp only at hint
            cases htd : findTraitDecl? bundle traitId with
            | error _ => rw [htd] at hint; cases hint
            | ok td =>
              rw [htd] at hint; dsimp only at hint
              split at hint
              · cases hint
              · rename_i res hfor
                cases hint
                have hnext := list_forIn_except_rel _ _ res _
                  (fun a b => b.nextVTableId = a.nextVTableId)
                  (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
                  (fun _ _ p _ hstep => by
                    try dsimp only at hstep
                    split at hstep
                    · cases hdr : selfDestructRef? with
                      | none => rw [hdr] at hstep; cases hstep
                      | some dRef =>
                        rw [hdr] at hstep; dsimp only at hstep
                        cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                        | error _ => rw [hd] at hstep; cases hstep
                        | ok r => rw [hd] at hstep; cases hstep; exact ⟨_, rfl, (internDropShimForDestruct?_sameVtCaches hd).nextVt_eq⟩
                    · cases hstep)
                  hfor
                dsimp only at hnext
                rw [hnext]; exact Nat.ne_of_gt (Nat.lt_succ_self _)
    subst hsame
    exact ⟨hcache, hbelow⟩

/-- Combined cache-hit and cache-miss content soundness for `internBuiltinSizedVTable?`:
    yields key-indexed `BuiltinSizedVTableOk` (preserving `optTrBeqExact dRef' selfDestructRef? = true`
    and `tbl.builtinVtOf`) and preserves `VTableCacheWf` and `VtBelow`. -/
theorem internBuiltinSizedVTable?_contentOk {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {traitId : Nat} {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable}
    (hint : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st0 = .ok (vtName, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hcoh1 : MonoState.CachesCoherent T bundle st1)
    (hvt : prog.vtables.get vtName = some vt)
    (hcache : VTableCacheWf T bundle prog tbl st0)
    (hbelow : VtBelow st0)
    (hdrops : ∀ k nm, (k, nm) ∈ st1.dropShims → ∃ fn, prog.functions.get nm = some fn) :
    ∃ dRef',
      optTrBeqExact dRef' selfDestructRef? = true ∧
      tbl.builtinVtOf traitId rSelf.pointee selfDestructRef? = some vtName ∧
      BuiltinSizedVTableOk T bundle prog tbl traitId rSelf.pointee dRef' vt ∧
      VTableCacheWf T bundle prog tbl st1 ∧ VtBelow st1 := by
  have ⟨hcache1, hbelow1⟩ :=
    builtinSizedVTable_cache_pres hint (MonoState.RawSub.refl st1) hemb hcoh1 hemb.vtables_sub hcache hbelow hdrops
  rcases internBuiltinSizedVTable?_mem_cache hint with ⟨dRef', hdrefEq, hmem⟩
  have htblVt := builtinVt_mem_to_tbl hemb hcoh1 (MonoState.RawSub.refl st1) hmem hdrefEq
  rcases (hcache1.1 traitId rSelf.pointee dRef' vtName hmem).resolve_left (by simp) with
    ⟨vt', hvt', hok'⟩
  rw [hvt] at hvt'; cases hvt'
  exact ⟨dRef', hdrefEq, htblVt, hok', hcache1, hbelow1⟩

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
      VTableSelfDestructRefSpec T bundle globalId vtd vtEnv selfDestructRef? ∧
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
            let subEnv : MonoEnv := {
              tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents
            }
            internVTable? T bundle gid subEnv __s.1 fuel'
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
            obtain ⟨sd, hsd, hdo⟩ : ∃ sd : Option ResolvedTraitRef,
                VTableSelfDestructRefSpec T bundle globalId vtd vtEnv sd ∧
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
                          let subEnv : MonoEnv := {
                            tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents
                          }
                          internVTable? T bundle gid subEnv __s.1 fuel'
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
              cases htimpl : bundle.traitImpls.find? (fun ti =>
                  ti.vtableGlobalId == some globalId &&
                  ti.numTypeVars == vtd.numTypeVars &&
                  ti.numConstVars == vtd.numConstVars &&
                  ti.numTraitClauses == vtd.numTraitClauses) with
              | none =>
                rw [htimpl] at hint; dsimp only at hint
                exact ⟨none, by unfold VTableSelfDestructRefSpec; rw [htimpl], hint⟩
              | some timpl =>
                rw [htimpl] at hint; dsimp only at hint
                cases htd : findTraitDecl? bundle vtd.traitId with
                | error _ => rw [htd] at hint; cases hint
                | ok td =>
                  rw [htd] at hint; dsimp only at hint
                  cases hsdIdx : td.selfDestructClauseIdx? with
                  | none =>
                    rw [hsdIdx] at hint; dsimp only at hint
                    exact ⟨none, by
                      unfold VTableSelfDestructRefSpec
                      rw [htimpl]
                      exact ⟨td, htd, by rw [hsdIdx]⟩, hint⟩
                  | some dIdx =>
                    rw [hsdIdx] at hint; dsimp only at hint
                    cases himp : timpl.impliedTraitRefs[dIdx]? with
                    | none =>
                      rw [himp] at hint; dsimp only at hint
                      exact ⟨none, by
                        unfold VTableSelfDestructRefSpec
                        rw [htimpl]
                        exact ⟨td, htd, by rw [hsdIdx]; dsimp only; rw [himp]⟩, hint⟩
                    | some dTrId =>
                      rw [himp] at hint; dsimp only at hint
                      cases hdr : resolveTraitRef? T bundle vtEnv dTrId with
                      | error _ => rw [hdr] at hint; cases hint
                      | ok dRef =>
                        rw [hdr] at hint; dsimp only at hint
                        exact ⟨some dRef, by
                          unfold VTableSelfDestructRefSpec
                          rw [htimpl]
                          exact ⟨td, htd, by rw [hsdIdx]; dsimp only; rw [himp]; exact ⟨dRef, hdr, rfl⟩⟩, hint⟩
            simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
              throwThe, MonadExceptOf.throw] at hdo
            split at hdo <;> try (cases hdo; done)
            rename_i res1 hfor1
            split at hdo <;> try (cases hdo; done)
            rename_i res2 hfor2
            cases hdo
            exact Or.inr ⟨vtd, rSelf, sz, al, cells, sd, res1, res2, rfl, hrSelf, hlay, hcells, hsd,
              hfor1, hfor2, rfl, rfl⟩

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
      (match td.selfDestructClauseIdx? with
       | some dIdx => ∃ dTrId dRef, timpl.impliedTraitRefs[dIdx]? = some dTrId ∧
           resolveTraitRef? T bundle vtEnv dTrId = .ok dRef ∧ selfDestructRef? = some dRef
       | none => selfDestructRef? = none) ∧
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
                    rfl, htd, hself, hrSelf, hlay, hcells, by rw [hsd],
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
                        rfl, htd, hself, hrSelf, hlay, hcells,
                        by rw [hsd]; exact ⟨dTrId, dRef, himp, hdr, rfl⟩,
                        by dsimp only; simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
                          throwThe, MonadExceptOf.throw] at hfor ⊢; exact hfor, rfl, rfl⟩

private theorem vtableSuperSlot_step_cases {T : Type} [Target T] {bundle : PolyBundle}
    {vtd : PolyVTableDecl} {vtEnv : MonoEnv} {rSelf : ResolvedTy}
    {selfDestructRef? : Option ResolvedTraitRef} {fuel' : Nat}
    {ss : PolyVTableSuperSlot} {p : MonoState × SpecMap TraitMethodName FnName}
    {stepOut : ForInStep (MonoState × SpecMap TraitMethodName FnName)}
    (hstep : (do
      let (superVtName, nxtSt) ← match ss.target with
        | .Global gid tArgs cArgs trArgs =>
          let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
          let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
          let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
          let subEnv : MonoEnv := {
            tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents
          }
          internVTable? T bundle gid subEnv p.1 fuel'
        | .TraitRef trId =>
          match ← resolveTraitRef? T bundle vtEnv trId with
          | .Impl sImplId sImplTys sImplConsts sImplTrs =>
            let sTimpl ← findTraitImpl? bundle sImplId
            let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
            match sTimpl.vtableGlobalId with
            | some sVtGid => internVTable? T bundle sVtGid sEnv p.1 fuel'
            | none => internSynthesizedVTable? T bundle sImplId sEnv p.1 fuel'
          | .Builtin sTid _ _ =>
            internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? p.1
          | other =>
            throw s!"supertrait slot {ss.slotIdx} of VTable `{vtd.name}` resolved to {repr other}"
      let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId nxtSt
      pure (ForInStep.yield (nxtSt2, (p.2.insert ⟨mkName ss.slotIdx⟩ getterFn).2))) = .ok stepOut) :
    ∃ (superVtName : VTableName) (nxtSt : MonoState),
      stepOut = ForInStep.yield ((internSuperVTableGetter? superVtName ss.superTraitId nxtSt).2,
        (p.2.insert ⟨mkName ss.slotIdx⟩ (internSuperVTableGetter? superVtName ss.superTraitId nxtSt).1).2) ∧
      ((∃ gid env, internVTable? T bundle gid env p.1 fuel' = .ok (superVtName, nxtSt)) ∨
       (∃ iid env, internSynthesizedVTable? T bundle iid env p.1 fuel' = .ok (superVtName, nxtSt)) ∨
       (∃ sTid, internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? p.1 = .ok (superVtName, nxtSt))) ∧
      SuperSlotTargetVTableRawStep T bundle vtEnv rSelf selfDestructRef? ss.target p.1 nxtSt superVtName := by
  cases htar : ss.target with
  | Global gid tArgs cArgs trArgs =>
    rw [htar] at hstep; dsimp only at hstep
    obtain ⟨sTys, hsTys, hstep⟩ := except_bind_ok hstep
    obtain ⟨sConsts, hsConsts, hstep⟩ := except_bind_ok hstep
    obtain ⟨⟨sTrs, sTrParents⟩, hsTrs, hstep⟩ := except_bind_ok hstep
    obtain ⟨rSup, hsup, hstep⟩ := except_bind_ok hstep
    cases hstep
    refine ⟨rSup.1, rSup.2, rfl, Or.inl ⟨gid, _, hsup⟩, ?_⟩
    exact ⟨sTys, sConsts, sTrs, sTrParents, fuel', hsTys, hsConsts, hsTrs, hsup⟩
  | TraitRef trId =>
    rw [htar] at hstep; dsimp only at hstep
    obtain ⟨rt, hrt, hstep⟩ := except_bind_ok hstep
    cases rt with
    | Impl sImplId sImplTys sImplConsts sImplTrs =>
      dsimp only at hstep
      obtain ⟨sTimpl, hsTimpl, hstep⟩ := except_bind_ok hstep
      cases hvg : sTimpl.vtableGlobalId with
      | some sVtGid =>
        rw [hvg] at hstep; dsimp only at hstep
        obtain ⟨rSup, hsup, hstep⟩ := except_bind_ok hstep; cases hstep
        refine ⟨rSup.1, rSup.2, rfl, Or.inl ⟨sVtGid, _, hsup⟩, ?_⟩
        exact Or.inl ⟨sImplId, sImplTys, sImplConsts, sImplTrs, sTimpl, fuel', hrt, hsTimpl, by rw [hvg]; exact hsup⟩
      | none =>
        rw [hvg] at hstep; dsimp only at hstep
        obtain ⟨rSup, hsup, hstep⟩ := except_bind_ok hstep; cases hstep
        refine ⟨rSup.1, rSup.2, rfl, Or.inr (Or.inl ⟨sImplId, _, hsup⟩), ?_⟩
        exact Or.inl ⟨sImplId, sImplTys, sImplConsts, sImplTrs, sTimpl, fuel', hrt, hsTimpl, by rw [hvg]; exact hsup⟩
    | Builtin sTid sTys sConsts =>
      obtain ⟨rSup, hsup, hstep⟩ := except_bind_ok hstep; cases hstep
      refine ⟨rSup.1, rSup.2, rfl, Or.inr (Or.inr ⟨sTid, hsup⟩), ?_⟩
      exact Or.inr ⟨sTid, sTys, sConsts, hrt, hsup⟩
    | _ => cases hstep

private theorem synthSuperSlot_step_cases {T : Type} [Target T] {bundle : PolyBundle}
    {vtEnv : MonoEnv} {timpl : PolyTraitImpl} {implId slotIdx superTraitId : Nat}
    {rSelf : ResolvedTy} {selfDestructRef? : Option ResolvedTraitRef} {fuel' : Nat}
    {p : MonoState × SpecMap TraitMethodName FnName} {superTrId : TraitRefId}
    {stepOut : ForInStep (MonoState × SpecMap TraitMethodName FnName)}
    (hstep : (do
      let rt ← resolveTraitRef? T bundle vtEnv superTrId
      let v ← match rt with
        | .Impl sImplId sImplTys sImplConsts sImplTrs =>
          let sTimpl ← findTraitImpl? bundle sImplId
          let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
          match sTimpl.vtableGlobalId with
          | some sVtGid => internVTable? T bundle sVtGid sEnv p.1 fuel'
          | none => internSynthesizedVTable? T bundle sImplId sEnv p.1 fuel'
        | .Builtin sTid _ _ =>
          internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? p.1
        | other =>
          throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
      let g := internSuperVTableGetter? v.1 superTraitId v.2
      pure (ForInStep.yield (g.2, (p.2.insert ⟨mkName slotIdx⟩ g.1).2))) = .ok stepOut) :
    ∃ (superVtName : VTableName) (nxtSt : MonoState),
      stepOut = ForInStep.yield ((internSuperVTableGetter? superVtName superTraitId nxtSt).2,
        (p.2.insert ⟨mkName slotIdx⟩ (internSuperVTableGetter? superVtName superTraitId nxtSt).1).2) ∧
      ((∃ gid env, internVTable? T bundle gid env p.1 fuel' = .ok (superVtName, nxtSt)) ∨
       (∃ iid env, internSynthesizedVTable? T bundle iid env p.1 fuel' = .ok (superVtName, nxtSt)) ∨
       (∃ sTid, internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? p.1 = .ok (superVtName, nxtSt))) ∧
      SuperTraitRefVTableRawStep T bundle vtEnv rSelf selfDestructRef? superTrId p.1 nxtSt superVtName := by
  obtain ⟨rt, hrt, hstep⟩ := except_bind_ok hstep
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hstep
  cases rt with
  | Impl sImplId sImplTys sImplConsts sImplTrs =>
    dsimp only at hstep
    cases hsTimpl : findTraitImpl? bundle sImplId with
    | error _ => rw [hsTimpl] at hstep; cases hstep
    | ok sTimpl =>
      rw [hsTimpl] at hstep; dsimp only at hstep
      cases hvg : sTimpl.vtableGlobalId with
      | some sVtGid =>
        rw [hvg] at hstep; dsimp only at hstep
        cases hsup : internVTable? T bundle sVtGid { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs } p.1 fuel' with
        | error _ => rw [hsup] at hstep; cases hstep
        | ok rSup =>
          rw [hsup] at hstep; cases hstep
          exact ⟨rSup.1, rSup.2, rfl, Or.inl ⟨sVtGid, _, hsup⟩,
            Or.inl ⟨sImplId, sImplTys, sImplConsts, sImplTrs, sTimpl, fuel', hrt, hsTimpl, by rw [hvg]; exact hsup⟩⟩
      | none =>
        rw [hvg] at hstep; dsimp only at hstep
        cases hsup : internSynthesizedVTable? T bundle sImplId { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs } p.1 fuel' with
        | error _ => rw [hsup] at hstep; cases hstep
        | ok rSup =>
          rw [hsup] at hstep; cases hstep
          exact ⟨rSup.1, rSup.2, rfl, Or.inr (Or.inl ⟨sImplId, _, hsup⟩),
            Or.inl ⟨sImplId, sImplTys, sImplConsts, sImplTrs, sTimpl, fuel', hrt, hsTimpl, by rw [hvg]; exact hsup⟩⟩
  | Builtin sTid sTys sConsts =>
    dsimp only at hstep
    cases hsup : internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? p.1 with
    | error _ => rw [hsup] at hstep; cases hstep
    | ok rSup =>
      rw [hsup] at hstep; cases hstep
      exact ⟨rSup.1, rSup.2, rfl, Or.inr (Or.inr ⟨sTid, hsup⟩),
        Or.inr ⟨sTid, sTys, sConsts, hrt, hsup⟩⟩
  | _ => cases hstep

theorem internVTable_and_Synth_vtMonotone (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat) :
    (∀ (globalId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName),
      internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1) →
      VtMonotone st0 st1) ∧
    (∀ (implId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName),
      internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1) →
      VtMonotone st0 st1) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ h; unfold internVTable? at h; cases h
    · intro _ _ _ _ _ h; unfold internSynthesizedVTable? at h; cases h
  | succ fuel' ih =>
    constructor
    · intro globalId vtEnv st0 st1 vtName hint
      rcases internVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨vtd, rSelf, sz, al, cells, selfDestructRef?, res1, res2, hvtd, hrSelf, hlay, hcells, _, hfor1, hfor2, rfl, rfl⟩
      · exact VtMonotone.refl _
      · let cur0 : MonoState := {
          st0 with
            vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) :: st0.vtableAssigned
            nextVTableId := st0.nextVTableId + 1
        }
        have hvt0 : VtMonotone st0 cur0 := {
          next_le := Nat.le_succ _
          below hb := by
            refine ⟨fun nm vt hget => ?_, fun k nm hmem => ?_, fun k nm hmem => ?_, fun k nm hmem => ?_⟩
            · rcases hb.1 nm vt hget with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
            · rcases hb.2.1 k nm hmem with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
            · rcases List.mem_cons.mp hmem with ⟨_, rfl⟩ | htail
              · exact ⟨st0.nextVTableId, Nat.lt_succ_self _, rfl⟩
              · rcases hb.2.2.1 k nm htail with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
            · rcases hb.2.2.2 k nm hmem with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          vt_sub _ _ _ _ h := h
          vt_range _ _ h := Or.inl ⟨_, h, rfl⟩
          builtin_range _ _ h := Or.inl h
          vtAssigned_range _ _ h := by
            rcases List.mem_cons.mp h with ⟨_, rfl⟩ | htail
            · exact Or.inr ⟨st0.nextVTableId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl htail
          synth_range _ _ h := Or.inl h
        }
        have hm1 : VtMonotone cur0 res1.1 :=
          list_forIn_except_rel _ (cur0, SpecMap.empty) res1 _
            VtMonotone VtMonotone.refl (fun _ _ _ => VtMonotone.trans)
            (fun item _ p _ hstep => by
              try dsimp only at hstep
              obtain ⟨r, hrc, hstep⟩ := except_bind_ok hstep; cases hstep
              exact ⟨_, rfl, (resolveCallee?_sameVtCaches hrc).to_vtMonotone⟩)
            hfor1
        have hm2 : VtMonotone res1.1 res2.1 :=
          list_forIn_except_rel _ res1 res2 _
            VtMonotone VtMonotone.refl (fun _ _ _ => VtMonotone.trans)
            (fun ss _ p _ hstep => by
              rcases vtableSuperSlot_step_cases hstep with ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
              · exact ⟨_, rfl, VtMonotone.trans (ih.1 gid env _ _ _ hs) (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
              · exact ⟨_, rfl, VtMonotone.trans (ih.2 iid env _ _ _ hs) (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
              · exact ⟨_, rfl, VtMonotone.trans (internBuiltinSizedVTable?_vtMonotone hs) (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩)
            hfor2
        have hmCur : VtMonotone cur0 res2.1 := VtMonotone.trans hm1 hm2
        have hm0 : VtMonotone st0 res2.1 := VtMonotone.trans hvt0 hmCur
        let vt0 : VTable := {
          trait_name := ⟨mkName vtd.traitId⟩, size := sz, align := al, cells := cells, methods := res2.2
        }
        exact {
          next_le := hm0.next_le
          below := fun hb => by
            have hbRes := hm0.below hb
            refine ⟨fun nm vt hget => ?_, hbRes.2.1, hbRes.2.2.1, hbRes.2.2.2⟩
            rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
            · exact ⟨st0.nextVTableId, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le, rfl⟩
            · exact hbRes.1 nm vt hprev
          vt_sub := fun hb hle nm vt h0 => by
            have hres0 := hm0.vt_sub hb hle nm vt h0
            rcases hb.1 nm vt h0 with ⟨id, hid, rfl⟩
            have hne : (⟨mkName id⟩ : VTableName) ≠ ⟨mkName st0.nextVTableId⟩ :=
              vtableName_mkName_ne
                (Nat.lt_of_lt_of_le (Nat.lt_trans hid (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le)) hle)
                (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le) hle)
                (Nat.ne_of_lt hid)
            exact (specMap_get_insert_ne _ hne.symm vt0).trans hres0
          vt_range := fun nm vt hget => by
            rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
            · exact Or.inr ⟨st0.nextVTableId, Nat.le_refl _,
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le, rfl⟩
            · exact hm0.vt_range nm vt hprev
          builtin_range := hm0.builtin_range
          vtAssigned_range := hm0.vtAssigned_range
          synth_range := hm0.synth_range
        }
    · intro implId vtEnv st0 st1 vtName hint
      rcases internSynthesizedVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨timpl, td, selfPolyTy, rSelf, sz, al, cells, selfDestructRef?, res,
          htimpl, htd, hself, hrSelf, hlay, hcells, _, hfor, rfl, rfl⟩
      · exact VtMonotone.refl _
      · let cur0 : MonoState := {
          st0 with
            synthVTables := ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) :: st0.synthVTables
            nextVTableId := st0.nextVTableId + 1
        }
        have hvt0 : VtMonotone st0 cur0 := {
          next_le := Nat.le_succ _
          below hb := by
            refine ⟨fun nm vt hget => ?_, fun k nm hmem => ?_, fun k nm hmem => ?_, fun k nm hmem => ?_⟩
            · rcases hb.1 nm vt hget with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
            · rcases hb.2.1 k nm hmem with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
            · rcases hb.2.2.1 k nm hmem with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
            · rcases List.mem_cons.mp hmem with ⟨_, rfl⟩ | htail
              · exact ⟨st0.nextVTableId, Nat.lt_succ_self _, rfl⟩
              · rcases hb.2.2.2 k nm htail with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          vt_sub _ _ _ _ h := h
          vt_range _ _ h := Or.inl ⟨_, h, rfl⟩
          builtin_range _ _ h := Or.inl h
          vtAssigned_range _ _ h := Or.inl h
          synth_range _ _ h := by
            rcases List.mem_cons.mp h with ⟨_, rfl⟩ | htail
            · exact Or.inr ⟨st0.nextVTableId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl htail
        }
        have hmCur : VtMonotone cur0 res.1 :=
          list_forIn_except_rel _ (cur0, SpecMap.empty) res _
            VtMonotone VtMonotone.refl (fun _ _ _ => VtMonotone.trans)
            (fun slotIdx _ p _ hstep => by
              try dsimp only at hstep
              split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, hshim, hstep⟩ := except_bind_ok hstep; cases hstep
                exact ⟨_, rfl, (internVTableMethodShim?_sameVtCaches hshim).to_vtMonotone⟩
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, hshim, hstep⟩ := except_bind_ok hstep; cases hstep
                  exact ⟨_, rfl, (internVTableMethodShim?_sameVtCaches hshim).to_vtMonotone⟩
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    obtain ⟨r, hd, hstep⟩ := except_bind_ok hstep; cases hstep
                    exact ⟨_, rfl, (internDropShimForDestruct?_sameVtCaches hd).to_vtMonotone⟩
                  · split at hstep
                    · split at hstep <;> try (cases hstep; done)
                      rcases synthSuperSlot_step_cases hstep with ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
                      · exact ⟨_, rfl, VtMonotone.trans (ih.1 gid env _ _ _ hs) (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                      · exact ⟨_, rfl, VtMonotone.trans (ih.2 iid env _ _ _ hs) (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                      · exact ⟨_, rfl, VtMonotone.trans (internBuiltinSizedVTable?_vtMonotone hs) (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                    · cases hstep)
            hfor
        have hm0 : VtMonotone st0 res.1 := VtMonotone.trans hvt0 hmCur
        let vt0 : VTable := {
          trait_name := ⟨mkName td.id⟩, size := sz, align := al, cells := cells, methods := res.2
        }
        exact {
          next_le := hm0.next_le
          below := fun hb => by
            have hbRes := hm0.below hb
            refine ⟨fun nm vt hget => ?_, hbRes.2.1, hbRes.2.2.1, hbRes.2.2.2⟩
            rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
            · exact ⟨st0.nextVTableId, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le, rfl⟩
            · exact hbRes.1 nm vt hprev
          vt_sub := fun hb hle nm vt h0 => by
            have hres0 := hm0.vt_sub hb hle nm vt h0
            rcases hb.1 nm vt h0 with ⟨id, hid, rfl⟩
            have hne : (⟨mkName id⟩ : VTableName) ≠ ⟨mkName st0.nextVTableId⟩ :=
              vtableName_mkName_ne
                (Nat.lt_of_lt_of_le (Nat.lt_trans hid (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le)) hle)
                (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le) hle)
                (Nat.ne_of_lt hid)
            exact (specMap_get_insert_ne _ hne.symm vt0).trans hres0
          vt_range := fun nm vt hget => by
            rcases specMap_get_insert_elim hget with ⟨rfl, rfl⟩ | ⟨_, hprev⟩
            · exact Or.inr ⟨st0.nextVTableId, Nat.le_refl _,
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le, rfl⟩
            · exact hm0.vt_range nm vt hprev
          builtin_range := hm0.builtin_range
          vtAssigned_range := hm0.vtAssigned_range
          synth_range := hm0.synth_range
        }

private theorem internVTable_and_Synth_assignedByFunSub (T : Type) [Target T]
    (bundle : PolyBundle) (fuel : Nat) :
    (∀ (globalId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName),
      AssignedByFunSub st0 →
      internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1) →
      AssignedByFunSub st1) ∧
    (∀ (implId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName),
      AssignedByFunSub st0 →
      internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1) →
      AssignedByFunSub st1) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ h; unfold internVTable? at h; cases h
    · intro _ _ _ _ _ _ h; unfold internSynthesizedVTable? at h; cases h
  | succ fuel' ih =>
    constructor
    · intro globalId vtEnv st0 st1 vtName habf0 hint
      rcases internVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨vtd, rSelf, _, _, _, selfDestructRef?, res1, res2, _, _, _, _, _, hfor1, hfor2, rfl, rfl⟩
      · exact habf0
      · have habf1 : AssignedByFunSub res1.1 :=
          list_forIn_except_inv _ _ res1 _ (fun p => AssignedByFunSub p.1) habf0
            (fun item _ p hp _ hstep => by
              try dsimp only at hstep
              obtain ⟨r, hrc, hstep⟩ := except_bind_ok hstep; cases hstep
              rcases resolveCallee?_fun_spec hp hrc with ⟨_, _, _, habf⟩
              exact habf)
            hfor1
        exact list_forIn_except_inv _ res1 res2 _ (fun p => AssignedByFunSub p.1) habf1
          (fun ss _ p hp _ hstep => by
            rcases vtableSuperSlot_step_cases hstep with
              ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
            · exact internSuperVTableGetter?_assignedByFunSub (ih.1 gid env _ _ _ hp hs)
            · exact internSuperVTableGetter?_assignedByFunSub (ih.2 iid env _ _ _ hp hs)
            · exact internSuperVTableGetter?_assignedByFunSub (internBuiltinSizedVTable?_assignedByFunSub hp hs))
          hfor2
    · intro implId vtEnv st0 st1 vtName habf0 hint
      rcases internSynthesizedVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨timpl, td, _, rSelf, _, _, _, selfDestructRef?, res, _, _, _, _, _, _, _, hfor, rfl, rfl⟩
      · exact habf0
      · exact list_forIn_except_inv _ _ res _ (fun p => AssignedByFunSub p.1) habf0
          (fun slotIdx _ p hp _ hstep => by
            try dsimp only at hstep
            split at hstep
            · split at hstep <;> try (cases hstep; done)
              obtain ⟨r, hshim, hstep⟩ := except_bind_ok hstep; cases hstep
              rcases internVTableMethodShim?_spec hp hshim with ⟨_, _, _, _, _, _, _, _, habf⟩
              exact habf
            · split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, hshim, hstep⟩ := except_bind_ok hstep; cases hstep
                rcases internVTableMethodShim?_spec hp hshim with ⟨_, _, _, _, _, _, _, _, habf⟩
                exact habf
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, hd, hstep⟩ := except_bind_ok hstep; cases hstep
                  exact internDropShimForDestruct?_assignedByFunSub hp hd
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    rcases synthSuperSlot_step_cases hstep with
                      ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
                    · exact internSuperVTableGetter?_assignedByFunSub (ih.1 gid env _ _ _ hp hs)
                    · exact internSuperVTableGetter?_assignedByFunSub (ih.2 iid env _ _ _ hp hs)
                    · exact internSuperVTableGetter?_assignedByFunSub (internBuiltinSizedVTable?_assignedByFunSub hp hs)
                  · cases hstep)
          hfor

private theorem vtableSuperSlots_forIn_elim {T : Type} [Target T] {bundle : PolyBundle}
    {vtd : PolyVTableDecl} {vtEnv : MonoEnv} {rSelf : ResolvedTy}
    {selfDestructRef? : Option ResolvedTraitRef} {fuel' : Nat}
    (ys : List PolyVTableSuperSlot)
    (init res : MonoState × SpecMap TraitMethodName FnName)
    (habfInit : AssignedByFunSub init.1)
    (hfor : forIn ys init (fun (ss : PolyVTableSuperSlot) (__s : MonoState × SpecMap TraitMethodName FnName) => do
      let (superVtName, nxtSt) ← match ss.target with
        | .Global gid tArgs cArgs trArgs =>
          let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
          let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
          let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
          let subEnv : MonoEnv := {
            tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents
          }
          internVTable? T bundle gid subEnv __s.1 fuel'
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
      pure (ForInStep.yield (nxtSt2, (__s.2.insert ⟨mkName ss.slotIdx⟩ getterFn).2))) = .ok res) :
    MonoState.RawSub init.1 res.1 ∧
    ∀ slot fnName, res.2.get slot = some fnName →
      (init.2.get slot = some fnName ∧ ∀ ss ∈ ys, (⟨mkName ss.slotIdx⟩ : TraitMethodName) ≠ slot) ∨
      (∃ (ss : PolyVTableSuperSlot) (superVtName : VTableName) (sPre s0 s1 : MonoState),
        slot = ⟨mkName ss.slotIdx⟩ ∧
        ss ∈ ys ∧
        AssignedByFunSub sPre ∧
        SuperSlotTargetVTableRawStep T bundle vtEnv rSelf selfDestructRef? ss.target sPre s0 superVtName ∧
        internSuperVTableGetter? superVtName ss.superTraitId s0 = (fnName, s1) ∧
        MonoState.RawSub init.1 sPre ∧ MonoState.RawSub s1 res.1) := by
  induction ys generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor
    exact ⟨MonoState.RawSub.refl _, fun _ _ hget => Or.inl ⟨hget, fun _ hm => by cases hm⟩⟩
  | cons ss rest ih =>
    rw [List.forIn_cons] at hfor
    simp only [bind, Except.bind, pure, Except.pure] at hfor
    obtain ⟨stepOut, hstep, hrest⟩ := except_bind_ok hfor
    rcases vtableSuperSlot_step_cases hstep with ⟨rv, rs, rfl, hcases, hsupStep⟩
    have hsupRaw : MonoState.RawSub init.1 rs := by
      rcases hcases with ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩
      · exact internVTable?_rawSub T bundle gid env init.1 rs rv fuel' hs
      · exact internSynthesizedVTable?_rawSub T bundle iid env init.1 rs rv fuel' hs
      · exact internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? init.1 rs rv hs
    have habfRs : AssignedByFunSub rs := by
      rcases hcases with ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩
      · exact (internVTable_and_Synth_assignedByFunSub T bundle fuel').1 gid env init.1 rs rv habfInit hs
      · exact (internVTable_and_Synth_assignedByFunSub T bundle fuel').2 iid env init.1 rs rv habfInit hs
      · exact internBuiltinSizedVTable?_assignedByFunSub habfInit hs
    have hgetRaw := internSuperVTableGetter?_rawSub rv ss.superTraitId rs
    have hstepRaw := MonoState.RawSub.trans hsupRaw hgetRaw
    have habfMid : AssignedByFunSub (internSuperVTableGetter? rv ss.superTraitId rs).2 :=
      internSuperVTableGetter?_assignedByFunSub habfRs
    obtain ⟨hrestRaw, helim⟩ := ih _ habfMid hrest
    refine ⟨MonoState.RawSub.trans hstepRaw hrestRaw, fun slot fnName hget => ?_⟩
    rcases helim slot fnName hget with ⟨hmidGet, hnotRest⟩ |
        ⟨ss', sv, sPre, s0, s1, hsl, hmem, habfPre, hsupStep', hsg, hsPre, hs1⟩
    · rcases specMap_get_insert_elim hmidGet with ⟨rfl, rfl⟩ | ⟨hne, hinitGet⟩
      · exact Or.inr ⟨ss, rv, init.1, rs, (internSuperVTableGetter? rv ss.superTraitId rs).2,
          rfl, List.mem_cons_self .., habfInit, hsupStep, rfl, MonoState.RawSub.refl _, hrestRaw⟩
      · refine Or.inl ⟨hinitGet, fun ss' hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact hne.symm
        · exact hnotRest ss' htail
    · exact Or.inr ⟨ss', sv, sPre, s0, s1, hsl, List.mem_cons_of_mem _ hmem, habfPre, hsupStep', hsg,
        MonoState.RawSub.trans hstepRaw hsPre, hs1⟩

private theorem internVTable_and_Synth_fresh_core (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (fuel : Nat) :
    (∀ (globalId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName) (vt : VTable),
      AssignedByFunSub st0 →
      internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1) →
      st1.nextVTableId ≠ st0.nextVTableId →
      (∀ nm v, st1.vtables.get nm = some v → prog.vtables.get nm = some v) →
      prog.vtables.get vtName = some vt →
      DeclaredVTableInst T bundle globalId vtEnv st0 st1 vt) ∧
    (∀ (implId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName) (vt : VTable),
      AssignedByFunSub st0 →
      internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1) →
      st1.nextVTableId ≠ st0.nextVTableId →
      (∀ nm v, st1.vtables.get nm = some v → prog.vtables.get nm = some v) →
      prog.vtables.get vtName = some vt →
      SynthesizedVTableInst T bundle implId vtEnv st0 st1 vt) := by
  cases fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ hint; unfold internVTable? at hint; cases hint
    · intro _ _ _ _ _ _ _ hint; unfold internSynthesizedVTable? at hint; cases hint
  | succ fuel' =>
    constructor
    · intro globalId vtEnv st0 st1 vtName vt habf0 hint hfresh hvt_prog hvt
      rcases internVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨vtd, rSelf, sz, al, cells, selfDestructRef?, res1, res2,
          hvtd, hrSelf, hlay, hcells, hsdr, hfor1, hfor2, rfl, rfl⟩
      · exact absurd rfl hfresh
      · have hcur0Sub : MonoState.RawSub st0
            { st0 with
              vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) :: st0.vtableAssigned
              nextVTableId := st0.nextVTableId + 1 } :=
          { MonoState.RawSub.refl st0 with nextVt_le := Nat.le_succ _, vt_ext := ⟨[_], rfl⟩ }
        have hdom1 : ∀ item ∈ vtd.methods, ∃ fnName, res1.2.get ⟨mkName item.1⟩ = some fnName :=
          specMap_forIn_dom_lemma vtd.methods (fun item => (⟨mkName item.1⟩ : TraitMethodName)) _
            (fun item a b hstep => by
              try dsimp only at hstep
              obtain ⟨r, _, hstep⟩ := except_bind_ok hstep; cases hstep; exact ⟨r.2, r.1, rfl⟩)
            hfor1
        have hdom2m : ∀ slotIdx mFun, (slotIdx, mFun) ∈ vtd.methods →
            ∃ fnName, res2.2.get ⟨mkName slotIdx⟩ = some fnName := by
          intro slotIdx mFun hmem
          rcases hdom1 (slotIdx, mFun) hmem with ⟨v0, hv0⟩
          exact specMap_forIn_pres_lemma vtd.superSlots _
            (fun ss a b hstep => by
              rcases vtableSuperSlot_step_cases hstep with ⟨sv, ns, rfl, _, _⟩
              exact ⟨_, ⟨mkName ss.slotIdx⟩, _, rfl⟩)
            hv0 hfor2
        have hdom2s : ∀ ss ∈ vtd.superSlots, ∃ fnName, res2.2.get ⟨mkName ss.slotIdx⟩ = some fnName :=
          specMap_forIn_dom_lemma vtd.superSlots (fun ss => (⟨mkName ss.slotIdx⟩ : TraitMethodName)) _
            (fun ss a b hstep => by
              rcases vtableSuperSlot_step_cases hstep with ⟨sv, ns, rfl, _, _⟩
              exact ⟨_, _, rfl⟩)
            hfor2
        let Inv1 : MonoState × SpecMap TraitMethodName FnName → Prop := fun p =>
          MonoState.RawSub st0 p.1 ∧
          AssignedByFunSub p.1 ∧
          ∀ slot fnName, p.2.get slot = some fnName →
            ∃ (slotIdx : Nat) (mFun : PolyFunRef) (s0 s1 : MonoState),
              slot = ⟨mkName slotIdx⟩ ∧
              (slotIdx, mFun) ∈ vtd.methods ∧
              AssignedByFunSub s0 ∧
              resolveCallee? T bundle vtEnv (.Fun mFun) s0 = .ok (fnName, s1) ∧
              MonoState.RawSub st0 s0 ∧ MonoState.RawSub s1 p.1
        have hinit1 : Inv1
            ({ st0 with
               vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) :: st0.vtableAssigned
               nextVTableId := st0.nextVTableId + 1 }, SpecMap.empty) := by
          refine ⟨hcur0Sub, habf0, fun slot fnName hget => ?_⟩
          rw [specMap_get_empty_none] at hget; cases hget
        have hinv1 : Inv1 res1 := by
          refine list_forIn_except_inv vtd.methods _ res1 _ Inv1 hinit1
            (fun item hmem p hp _ hstep => by
              try dsimp only at hstep
              obtain ⟨r, hrc, hstep⟩ := except_bind_ok hstep
              rcases r with ⟨rf, rs⟩; cases hstep
              have hraw := resolveCallee?_rawSub T bundle vtEnv (.Fun item.2) p.1 rs rf hrc
              rcases resolveCallee?_fun_spec hp.2.1 hrc with ⟨_, _, _, habfRs⟩
              refine ⟨MonoState.RawSub.trans hp.1 hraw, habfRs, fun slot fnName hget => ?_⟩
              rcases specMap_get_insert_elim hget with ⟨hslot, hfn⟩ | ⟨_, hprev⟩
              · subst hslot; subst hfn
                exact ⟨item.1, item.2, p.1, rs, rfl, hmem, hp.2.1, hrc, hp.1, MonoState.RawSub.refl _⟩
              · rcases hp.2.2 slot fnName hprev with
                  ⟨si, mf, s0, s1, hsl, hmem', habfS0, hrc', hs0, hs1⟩
                exact ⟨si, mf, s0, s1, hsl, hmem', habfS0, hrc', hs0, MonoState.RawSub.trans hs1 hraw⟩)
            hfor1
        obtain ⟨hraw12, helim2⟩ := vtableSuperSlots_forIn_elim vtd.superSlots res1 res2 hinv1.2.1 hfor2
        have hprog := hvt_prog _ _ (specMap_get_insert_self res2.1.vtables ⟨mkName st0.nextVTableId⟩
          { trait_name := ⟨mkName vtd.traitId⟩, size := sz, align := al, cells := cells, methods := res2.2 })
        rw [hvt] at hprog; cases hprog
        refine ⟨⟨vtd, rSelf, al, selfDestructRef?, hvtd, hrSelf, hsdr, rfl, hlay, rfl, hcells, hdom2m, hdom2s,
          fun slot fnName hget => ?_⟩⟩
        rcases helim2 slot fnName hget with ⟨hres1Get, hnotSup⟩ |
          ⟨ss, sv, sPre, s0, s1, hsl, hm, habfPre, hsupStep, hsg, hsPre, hs1⟩
        · rcases hinv1.2.2 slot fnName hres1Get with
            ⟨si, mf, s0, s1, hsl, hm, habfS0, hrc, hs0, hs1⟩
          subst hsl
          refine Or.inl ⟨si, mf, s0, s1, rfl, hm, ?_, habfS0, hrc, hs0,
            { MonoState.RawSub.trans hs1 hraw12 with }⟩
          intro ss hss heq
          exact hnotSup ss hss (congrArg TraitMethodName.mk heq)
        · exact Or.inr ⟨ss, sv, sPre, s0, s1, hsl, hm, habfPre, hsupStep, hsg,
            MonoState.RawSub.trans hinv1.1 hsPre, { hs1 with }⟩
    · intro implId vtEnv st0 st1 vtName vt habf0 hint hfresh hvt_prog hvt
      rcases internSynthesizedVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨timpl, td, selfPolyTy, rSelf, sz, al, cells, selfDestructRef?, res,
          htimpl, htd, hselfTy, hrSelf, hlay, hcells, hsdr, hfor, rfl, rfl⟩
      · exact absurd rfl hfresh
      · have hcur0Sub : MonoState.RawSub st0
            { st0 with
              synthVTables := ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) :: st0.synthVTables
              nextVTableId := st0.nextVTableId + 1 } :=
          { MonoState.RawSub.refl st0 with nextVt_le := Nat.le_succ _, synth_ext := ⟨[_], rfl⟩ }
        let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
        have hdom : ∀ slotIdx ∈ slots, ∃ fnName, res.2.get ⟨mkName slotIdx⟩ = some fnName :=
          specMap_forIn_dom_lemma slots (fun si => (⟨mkName si⟩ : TraitMethodName)) _
            (fun slotIdx a b hstep => by
              try dsimp only at hstep
              split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, _, hstep⟩ := except_bind_ok hstep; cases hstep; exact ⟨_, _, rfl⟩
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, _, hstep⟩ := except_bind_ok hstep; cases hstep; exact ⟨_, _, rfl⟩
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    obtain ⟨r, _, hstep⟩ := except_bind_ok hstep; cases hstep; exact ⟨_, _, rfl⟩
                  · split at hstep
                    · split at hstep <;> try (cases hstep; done)
                      rcases synthSuperSlot_step_cases hstep with ⟨sv, ns, rfl, _, _⟩
                      exact ⟨_, _, rfl⟩
                    · cases hstep)
            hfor
        let Inv : MonoState × SpecMap TraitMethodName FnName → Prop := fun p =>
          MonoState.RawSub st0 p.1 ∧
          AssignedByFunSub p.1 ∧
          ∀ slot fnName, p.2.get slot = some fnName →
            ∃ (slotIdx : Nat) (s0 s1 : MonoState),
              slot = ⟨mkName slotIdx⟩ ∧
              slotIdx ∈ slots ∧
              MonoState.RawSub s1 p.1 ∧
              ((∃ methodId methodFun,
                  AssignedByFunSub s0 ∧
                  MonoState.RawSub st0 s0 ∧
                  (td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = some (methodId, slotIdx) ∨
                    (td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
                      td.vtableMethodSlots.isNone = true ∧ methodId = slotIdx)) ∧
                  timpl.methods.find? (fun p => p.1 == methodId) = some (methodId, methodFun) ∧
                  internVTableMethodShim? T bundle td methodId vtEnv methodFun s0 = .ok (fnName, s1)) ∨
               (∃ dRef,
                  AssignedByFunSub s0 ∧
                  MonoState.RawSub st0 s0 ∧
                  td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
                  td.vtableMethodSlots.isNone = false ∧
                  td.dropSlot? = some slotIdx ∧
                  selfDestructRef? = some dRef ∧
                  internDropShimForDestruct? T bundle td.id rSelf dRef s0 = .ok (fnName, s1)) ∨
               (∃ impIdx superTraitId superTrId superVtName sPre,
                  AssignedByFunSub sPre ∧
                  td.vtableMethodMap.find? (fun p => p.2 == slotIdx) = none ∧
                  td.vtableMethodSlots.isNone = false ∧
                  td.dropSlot? ≠ some slotIdx ∧
                  td.superTraitSlots.find? (fun p => p.1 == slotIdx) = some (slotIdx, impIdx, superTraitId) ∧
                  timpl.impliedTraitRefs[impIdx]? = some superTrId ∧
                  SuperTraitRefVTableRawStep T bundle vtEnv rSelf selfDestructRef? superTrId sPre s0 superVtName ∧
                  MonoState.RawSub st0 sPre ∧
                  internSuperVTableGetter? superVtName superTraitId s0 = (fnName, s1)))
        have hinit : Inv
            ({ st0 with
               synthVTables := ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) :: st0.synthVTables
               nextVTableId := st0.nextVTableId + 1 }, SpecMap.empty) := by
          refine ⟨hcur0Sub, habf0, fun slot fnName hget => ?_⟩
          rw [specMap_get_empty_none] at hget; cases hget
        have hinv : Inv res := by
          refine list_forIn_except_inv slots _ res _ Inv hinit
            (fun slotIdx hmem p hp _ hstep => by
              try dsimp only at hstep
              cases hvm : td.vtableMethodMap.find? (fun p => p.2 == slotIdx) with
              | some vm =>
                rw [hvm] at hstep; dsimp only at hstep
                rcases vm with ⟨mid, sidx⟩
                have hvmEq : sidx = slotIdx := by
                  have hEq : (sidx == slotIdx) = true := @List.find?_some _ (fun (p : Nat × Nat) => p.2 == slotIdx) _ _ hvm
                  exact beq_iff_eq.mp hEq
                cases hvmEq
                cases htm : timpl.methods.find? (fun p => p.1 == mid) with
                | none => rw [htm] at hstep; cases hstep
                | some tm =>
                  rw [htm] at hstep; dsimp only at hstep
                  rcases tm with ⟨tmid, methodFun⟩
                  have htmEq : tmid = mid := by
                    have hEq : (tmid == mid) = true := @List.find?_some _ (fun (p : Nat × PolyFunRef) => p.1 == mid) _ _ htm
                    exact beq_iff_eq.mp hEq
                  cases htmEq
                  cases hshim : internVTableMethodShim? T bundle td mid vtEnv methodFun p.1 with
                  | error _ => rw [hshim] at hstep; cases hstep
                  | ok r =>
                    rw [hshim] at hstep; cases hstep
                    have hraw := internVTableMethodShim?_rawSub T bundle td mid vtEnv methodFun p.1 r.2 r.1 hshim
                    rcases internVTableMethodShim?_spec hp.2.1 hshim with ⟨_, _, _, _, _, _, _, _, habfR⟩
                    refine ⟨MonoState.RawSub.trans hp.1 hraw, habfR, fun slot fnName hget => ?_⟩
                    rcases specMap_get_insert_elim hget with ⟨hslot, hfn⟩ | ⟨_, hprev⟩
                    · subst hslot; subst hfn
                      exact ⟨slotIdx, p.1, r.2, rfl, hmem, MonoState.RawSub.refl _,
                        Or.inl ⟨mid, methodFun, hp.2.1, hp.1, Or.inl hvm, htm, hshim⟩⟩
                    · rcases hp.2.2 slot fnName hprev with ⟨si, s0, s1, hsl, hmem', hs1, hprov⟩
                      exact ⟨si, s0, s1, hsl, hmem', MonoState.RawSub.trans hs1 hraw, hprov⟩
              | none =>
                rw [hvm] at hstep; try dsimp only at hstep
                cases hnoneSlots : td.vtableMethodSlots.isNone with
                | true =>
                  rw [hnoneSlots] at hstep; try dsimp only at hstep
                  cases htm : timpl.methods.find? (fun p => p.1 == slotIdx) with
                  | none => rw [htm] at hstep; cases hstep
                  | some tm =>
                    rw [htm] at hstep; dsimp only at hstep
                    rcases tm with ⟨tmid, methodFun⟩
                    have htmEq : tmid = slotIdx := by
                      have hEq : (tmid == slotIdx) = true := @List.find?_some _ (fun (p : Nat × PolyFunRef) => p.1 == slotIdx) _ _ htm
                      exact beq_iff_eq.mp hEq
                    cases htmEq
                    cases hshim : internVTableMethodShim? T bundle td slotIdx vtEnv methodFun p.1 with
                    | error _ => rw [hshim] at hstep; cases hstep
                    | ok r =>
                      rw [hshim] at hstep; cases hstep
                      have hraw := internVTableMethodShim?_rawSub T bundle td slotIdx vtEnv methodFun p.1 r.2 r.1 hshim
                      rcases internVTableMethodShim?_spec hp.2.1 hshim with ⟨_, _, _, _, _, _, _, _, habfR⟩
                      refine ⟨MonoState.RawSub.trans hp.1 hraw, habfR, fun slot fnName hget => ?_⟩
                      rcases specMap_get_insert_elim hget with ⟨hslot, hfn⟩ | ⟨_, hprev⟩
                      · subst hslot; subst hfn
                        exact ⟨slotIdx, p.1, r.2, rfl, hmem, MonoState.RawSub.refl _,
                          Or.inl ⟨slotIdx, methodFun, hp.2.1, hp.1, Or.inr ⟨hvm, hnoneSlots, rfl⟩, htm, hshim⟩⟩
                      · rcases hp.2.2 slot fnName hprev with ⟨si, s0, s1, hsl, hmem', hs1, hprov⟩
                        exact ⟨si, s0, s1, hsl, hmem', MonoState.RawSub.trans hs1 hraw, hprov⟩
                | false =>
                  rw [hnoneSlots] at hstep; try dsimp only at hstep
                  by_cases hdrop : (td.dropSlot? == some slotIdx) = true
                  · rw [ite_eq_left hdrop] at hstep
                    cases hdr : selfDestructRef? with
                    | none => rw [hdr] at hstep; cases hstep
                    | some dRef =>
                      rw [hdr] at hstep; dsimp only at hstep
                      cases hd : internDropShimForDestruct? T bundle td.id rSelf dRef p.1 with
                      | error _ => rw [hd] at hstep; cases hstep
                      | ok r =>
                        rw [hd] at hstep; cases hstep
                        have hraw := internDropShimForDestruct?_rawSub T bundle td.id rSelf dRef p.1 r.2 r.1 hd
                        have habfR := internDropShimForDestruct?_assignedByFunSub hp.2.1 hd
                        refine ⟨MonoState.RawSub.trans hp.1 hraw, habfR, fun slot fnName hget => ?_⟩
                        rcases specMap_get_insert_elim hget with ⟨hslot, hfn⟩ | ⟨_, hprev⟩
                        · subst hslot; subst hfn
                          exact ⟨slotIdx, p.1, r.2, rfl, hmem, MonoState.RawSub.refl _,
                            Or.inr (Or.inl ⟨dRef, hp.2.1, hp.1, hvm, hnoneSlots, beq_iff_eq.mp hdrop, hdr, hd⟩)⟩
                        · rcases hp.2.2 slot fnName hprev with ⟨si, s0, s1, hsl, hmem', hs1, hprov⟩
                          exact ⟨si, s0, s1, hsl, hmem', MonoState.RawSub.trans hs1 hraw, hprov⟩
                  · rw [ite_eq_right hdrop] at hstep
                    have hdropNe : td.dropSlot? ≠ some slotIdx := fun heq => hdrop (beq_iff_eq.mpr heq)
                    cases hst : td.superTraitSlots.find? (fun p => p.1 == slotIdx) with
                    | none => rw [hst] at hstep; cases hstep
                    | some supEntry =>
                      rw [hst] at hstep; dsimp only at hstep
                      rcases supEntry with ⟨sp, impIdx, superTraitId⟩
                      have hspEq : sp = slotIdx := by
                        have hEq : (sp == slotIdx) = true := @List.find?_some _ (fun (p : Nat × Nat × Nat) => p.1 == slotIdx) _ _ hst
                        exact beq_iff_eq.mp hEq
                      cases hspEq
                      cases himpSup : timpl.impliedTraitRefs[impIdx]? with
                      | none => rw [himpSup] at hstep; cases hstep
                      | some superTrId =>
                        rw [himpSup] at hstep; dsimp only at hstep
                        rcases synthSuperSlot_step_cases hstep with ⟨rv, rs, rfl, hcases, hsupStep⟩
                        have hsupRaw : MonoState.RawSub p.1 rs := by
                          rcases hcases with ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩
                          · exact internVTable?_rawSub T bundle gid env p.1 rs rv fuel' hs
                          · exact internSynthesizedVTable?_rawSub T bundle iid env p.1 rs rv fuel' hs
                          · exact internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 rs rv hs
                        have habfRs : AssignedByFunSub rs := by
                          rcases hcases with ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩
                          · exact (internVTable_and_Synth_assignedByFunSub T bundle fuel').1 gid env p.1 rs rv hp.2.1 hs
                          · exact (internVTable_and_Synth_assignedByFunSub T bundle fuel').2 iid env p.1 rs rv hp.2.1 hs
                          · exact internBuiltinSizedVTable?_assignedByFunSub hp.2.1 hs
                        have hgetRaw := internSuperVTableGetter?_rawSub rv superTraitId rs
                        have hstepRaw := MonoState.RawSub.trans hsupRaw hgetRaw
                        refine ⟨MonoState.RawSub.trans hp.1 hstepRaw,
                          internSuperVTableGetter?_assignedByFunSub habfRs, fun slot fnName hget => ?_⟩
                        rcases specMap_get_insert_elim hget with ⟨hslot, hfn⟩ | ⟨_, hprev⟩
                        · subst hslot; subst hfn
                          exact ⟨slotIdx, rs, (internSuperVTableGetter? rv superTraitId rs).2,
                            rfl, hmem, MonoState.RawSub.refl _,
                            Or.inr (Or.inr ⟨impIdx, superTraitId, superTrId, rv, p.1,
                              hp.2.1, hvm, hnoneSlots, hdropNe, hst, himpSup, hsupStep, hp.1, rfl⟩)⟩
                        · rcases hp.2.2 slot fnName hprev with ⟨si, s0, s1, hsl, hmem', hs1, hprov⟩
                          exact ⟨si, s0, s1, hsl, hmem', MonoState.RawSub.trans hs1 hstepRaw, hprov⟩)
            hfor
        have hprog := hvt_prog _ _ (specMap_get_insert_self res.1.vtables ⟨mkName st0.nextVTableId⟩
          { trait_name := ⟨mkName td.id⟩, size := sz, align := al, cells := cells, methods := res.2 })
        rw [hvt] at hprog; cases hprog
        refine ⟨⟨timpl, td, selfPolyTy, rSelf, al, selfDestructRef?, htimpl, htd, hselfTy, hrSelf, hsdr, rfl,
          hlay, rfl, hcells, hdom, fun slot fnName hget => ?_⟩⟩
        rcases hinv.2.2 slot fnName hget with ⟨si, s0, s1, hsl, hmem', hs1, hprov⟩
        exact ⟨si, s0, s1, hsl, hmem', { hs1 with }, hprov⟩

/-- Extraction of `DeclaredVTableInst` and `SynthesizedVTableInst` on fresh creation
    (carrying `AssignedByFunSub` on every internal resolution step and exact overwrite /
    first-match branch-precedence guards). -/
theorem internVTable_and_Synth_fresh_sound (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables) (fuel : Nat) :
    (∀ (globalId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName) (vt : VTable),
      AssignedByFunSub st0 →
      internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1) →
      st1.nextVTableId ≠ st0.nextVTableId →
      MonoTables.Embedded st1 prog tbl →
      prog.vtables.get vtName = some vt →
      DeclaredVTableInst T bundle globalId vtEnv st0 st1 vt) ∧
    (∀ (implId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName) (vt : VTable),
      AssignedByFunSub st0 →
      internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1) →
      st1.nextVTableId ≠ st0.nextVTableId →
      MonoTables.Embedded st1 prog tbl →
      prog.vtables.get vtName = some vt →
      SynthesizedVTableInst T bundle implId vtEnv st0 st1 vt) :=
  ⟨fun gid env s0 s1 vtn vt habf0 h hfr hemb hvt =>
    (internVTable_and_Synth_fresh_core T bundle prog fuel).1 gid env s0 s1 vtn vt habf0 h hfr hemb.vtables_sub hvt,
   fun iid env s0 s1 vtn vt habf0 h hfr hemb hvt =>
    (internVTable_and_Synth_fresh_core T bundle prog fuel).2 iid env s0 s1 vtn vt habf0 h hfr hemb.vtables_sub hvt⟩

theorem internVTable?_fresh_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {globalId : Nat} {vtEnv : MonoEnv}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable} {fuel : Nat}
    (habf0 : AssignedByFunSub st0)
    (hint : internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1))
    (hfresh : st1.nextVTableId ≠ st0.nextVTableId)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hvt : prog.vtables.get vtName = some vt) :
    DeclaredVTableInst T bundle globalId vtEnv st0 st1 vt :=
  (internVTable_and_Synth_fresh_sound T bundle prog tbl fuel).1 globalId vtEnv st0 st1 vtName vt habf0 hint hfresh hemb hvt

theorem internSynthesizedVTable?_fresh_sound {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {implId : Nat} {vtEnv : MonoEnv}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable} {fuel : Nat}
    (habf0 : AssignedByFunSub st0)
    (hint : internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1))
    (hfresh : st1.nextVTableId ≠ st0.nextVTableId)
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hvt : prog.vtables.get vtName = some vt) :
    SynthesizedVTableInst T bundle implId vtEnv st0 st1 vt :=
  (internVTable_and_Synth_fresh_sound T bundle prog tbl fuel).2 implId vtEnv st0 st1 vtName vt habf0 hint hfresh hemb hvt

private theorem internVTable_and_Synth_mem_cache (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat) :
    (∀ (globalId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName),
      internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1) →
      ∃ env', env' == vtEnv ∧ ({ globalId, env := env' }, vtName) ∈ st1.vtableAssigned) ∧
    (∀ (implId : Nat) (vtEnv : MonoEnv) (st0 st1 : MonoState) (vtName : VTableName),
      internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1) →
      ∃ env', env' == vtEnv ∧ ((implId, env'), vtName) ∈ st1.synthVTables) := by
  cases fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ h; unfold internVTable? at h; cases h
    · intro _ _ _ _ _ h; unfold internSynthesizedVTable? at h; cases h
  | succ fuel' =>
    constructor
    · intro globalId vtEnv st0 st1 vtName hint
      rcases internVTable?_cases hint with ⟨rfl, env', henv', hmem⟩ |
        ⟨vtd, rSelf, _, _, _, selfDestructRef?, res1, res2, _, _, _, _, _, hfor1, hfor2, rfl, rfl⟩
      · exact ⟨env', henv', hmem⟩
      · have hc0 : ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) ∈
            ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) :: st0.vtableAssigned :=
          List.mem_cons_self ..
        have hc1 := list_forIn_except_inv _ _ res1 _
          (fun p => ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) ∈ p.1.vtableAssigned)
          hc0
          (fun item _ p hp _ hstep => by
            try dsimp only at hstep
            obtain ⟨r, hrc, hstep⟩ := except_bind_ok hstep; cases hstep; dsimp only
            rw [(resolveCallee?_sameVtCaches hrc).vtAssigned_eq]; exact hp)
          hfor1
        have hc2 := list_forIn_except_inv _ _ res2 _
          (fun p => ({ globalId, env := vtEnv }, ⟨mkName st0.nextVTableId⟩) ∈ p.1.vtableAssigned)
          hc1
          (fun ss _ p hp _ hstep => by
            rcases vtableSuperSlot_step_cases hstep with
              ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
            · have hsub := internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs
              rcases hsub.vt_ext with ⟨pref, hpref⟩
              dsimp only; rw [(internSuperVTableGetter?_sameVtCaches' sv ss.superTraitId ns).vtAssigned_eq, hpref]
              exact List.mem_append_right pref hp
            · have hsub := internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs
              rcases hsub.vt_ext with ⟨pref, hpref⟩
              dsimp only; rw [(internSuperVTableGetter?_sameVtCaches' sv ss.superTraitId ns).vtAssigned_eq, hpref]
              exact List.mem_append_right pref hp
            · have hsub := internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs
              rcases hsub.vt_ext with ⟨pref, hpref⟩
              dsimp only; rw [(internSuperVTableGetter?_sameVtCaches' sv ss.superTraitId ns).vtAssigned_eq, hpref]
              exact List.mem_append_right pref hp)
          hfor2
        exact ⟨vtEnv, beq_self_eq_true vtEnv, hc2⟩
    · intro implId vtEnv st0 st1 vtName hint
      rcases internSynthesizedVTable?_cases hint with ⟨rfl, env', henv', hmem⟩ |
        ⟨timpl, td, _, rSelf, _, _, _, selfDestructRef?, res, _, _, _, _, _, _, _, hfor, rfl, rfl⟩
      · exact ⟨env', henv', hmem⟩
      · have hc0 : ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) ∈
            ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) :: st0.synthVTables :=
          List.mem_cons_self ..
        have hc1 := list_forIn_except_inv _ _ res _
          (fun p => ((implId, vtEnv), ⟨mkName st0.nextVTableId⟩) ∈ p.1.synthVTables)
          hc0
          (fun slotIdx _ p hp _ hstep => by
            try dsimp only at hstep
            split at hstep
            · split at hstep <;> try (cases hstep; done)
              obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep; dsimp only
              rw [(internVTableMethodShim?_sameVtCaches hs).synth_eq]; exact hp
            · split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep; dsimp only
                rw [(internVTableMethodShim?_sameVtCaches hs).synth_eq]; exact hp
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, hd, hstep⟩ := except_bind_ok hstep; cases hstep; dsimp only
                  rw [(internDropShimForDestruct?_sameVtCaches hd).synth_eq]; exact hp
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    rcases synthSuperSlot_step_cases hstep with
                      ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
                    · have hsub := internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs
                      rcases hsub.synth_ext with ⟨pref, hpref⟩
                      dsimp only; rw [(internSuperVTableGetter?_sameVtCaches' sv _ ns).synth_eq, hpref]
                      exact List.mem_append_right pref hp
                    · have hsub := internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs
                      rcases hsub.synth_ext with ⟨pref, hpref⟩
                      dsimp only; rw [(internSuperVTableGetter?_sameVtCaches' sv _ ns).synth_eq, hpref]
                      exact List.mem_append_right pref hp
                    · have hsub := internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs
                      rcases hsub.synth_ext with ⟨pref, hpref⟩
                      dsimp only; rw [(internSuperVTableGetter?_sameVtCaches' sv _ ns).synth_eq, hpref]
                      exact List.mem_append_right pref hp
                  · cases hstep)
          hfor
        exact ⟨vtEnv, beq_self_eq_true vtEnv, hc1⟩

private theorem rawSub_with_vtables (s : MonoState) (vts : SpecMap VTableName VTable) :
    MonoState.RawSub s { s with vtables := vts } :=
  { MonoState.RawSub.refl s with }

private theorem vtableCacheWfPending_weaken {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {vtName : VTableName} {pending : List VTableName} {st : MonoState}
    (h : VTableCacheWfPending T bundle prog tbl pending st) :
    VTableCacheWfPending T bundle prog tbl (vtName :: pending) st :=
  ⟨fun tid pi dr nm hmem => (h.1 tid pi dr nm hmem).imp (List.mem_cons_of_mem _) id,
   fun k nm hmem => (h.2.1 k nm hmem).imp (List.mem_cons_of_mem _) id,
   fun iid env nm hmem => (h.2.2 iid env nm hmem).imp (List.mem_cons_of_mem _) id⟩

private theorem vtableCacheWfPending_sameVtCaches {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {pending : List VTableName} {s0 s1 : MonoState}
    (hs : SameVtCaches s0 s1) (h : VTableCacheWfPending T bundle prog tbl pending s0) :
    VTableCacheWfPending T bundle prog tbl pending s1 := by
  refine ⟨fun tid pi dr nm hm => ?_, fun k nm hm => ?_, fun iid env nm hm => ?_⟩
  · rw [hs.builtin_eq] at hm; exact h.1 tid pi dr nm hm
  · rw [hs.vtAssigned_eq] at hm; exact h.2.1 k nm hm
  · rw [hs.synth_eq] at hm; exact h.2.2 iid env nm hm

private theorem superTraitRefVTableRawStep_to_step {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {vtEnv : MonoEnv} {rSelf : ResolvedTy}
    {selfDestructRef? : Option ResolvedTraitRef} {trId : TraitRefId}
    {sPre sMid st1 stEnd : MonoState} {superVtName : VTableName}
    (hembEnd : MonoTables.Embedded stEnd prog tbl)
    (hcohEnd : MonoState.CachesCoherent T bundle stEnd)
    (hstep : SuperTraitRefVTableRawStep T bundle vtEnv rSelf selfDestructRef? trId sPre sMid superVtName)
    (hs1 : MonoState.RawSub sMid st1)
    (hrawEnd : MonoState.RawSub st1 stEnd)
    (hvts_prog : ∀ vtNm,
      ((∃ k, (k, vtNm) ∈ st1.vtableAssigned) ∨
       (∃ k, (k, vtNm) ∈ st1.synthVTables) ∨
       (∃ k, (k, vtNm) ∈ st1.builtinSizedVTables)) →
      ∃ vt, prog.vtables.get vtNm = some vt) :
    SuperTraitRefVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? trId superVtName := by
  have hrawMidEnd : MonoState.RawSub sMid stEnd := MonoState.RawSub.trans hs1 hrawEnd
  rcases hstep with ⟨sImplId, sTys, sConsts, sTrs, sTimpl, fuel', hrt, htimpl, hmatch⟩ |
      ⟨sTid, sAssocs, sIsCopyClone, hrt, hbi⟩
  · cases hvg : sTimpl.vtableGlobalId with
    | some sVtGid =>
      rw [hvg] at hmatch
      rcases (internVTable_and_Synth_mem_cache T bundle fuel').1 sVtGid _ sPre sMid superVtName hmatch with
        ⟨env', henv', hmem⟩
      have htbl := vtAssigned_mem_to_tbl hembEnd hcohEnd hrawMidEnd hmem henv'
      rcases hs1.vt_ext with ⟨pref, hpref⟩
      have hvtProg := hvts_prog superVtName (Or.inl ⟨_, by rw [hpref]; exact List.mem_append_right pref hmem⟩)
      exact ⟨Or.inl ⟨sImplId, sTys, sConsts, sTrs, sTimpl, hrt, htimpl, by rw [hvg]; exact htbl⟩, hvtProg⟩
    | none =>
      rw [hvg] at hmatch
      rcases (internVTable_and_Synth_mem_cache T bundle fuel').2 sImplId _ sPre sMid superVtName hmatch with
        ⟨env', henv', hmem⟩
      have htbl := synthVt_mem_to_tbl hembEnd hcohEnd hrawMidEnd hmem henv'
      rcases hs1.synth_ext with ⟨pref, hpref⟩
      have hvtProg := hvts_prog superVtName
        (Or.inr (Or.inl ⟨_, by rw [hpref]; exact List.mem_append_right pref hmem⟩))
      exact ⟨Or.inl ⟨sImplId, sTys, sConsts, sTrs, sTimpl, hrt, htimpl, by rw [hvg]; exact htbl⟩, hvtProg⟩
  · rcases internBuiltinSizedVTable?_mem_cache hbi with ⟨dRef', hdrefEq, hmem⟩
    have htbl := builtinVt_mem_to_tbl hembEnd hcohEnd hrawMidEnd hmem hdrefEq
    rcases hs1.builtin_ext with ⟨pref, hpref⟩
    have hvtProg := hvts_prog superVtName
      (Or.inr (Or.inr ⟨_, by rw [hpref]; exact List.mem_append_right pref hmem⟩))
    exact ⟨Or.inr ⟨sTid, sAssocs, sIsCopyClone, hrt, htbl⟩, hvtProg⟩

private theorem superSlotTargetVTableRawStep_to_step {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {vtEnv : MonoEnv} {rSelf : ResolvedTy}
    {selfDestructRef? : Option ResolvedTraitRef} {target : PolyVTableSuperTarget}
    {sPre sMid st1 stEnd : MonoState} {superVtName : VTableName}
    (hembEnd : MonoTables.Embedded stEnd prog tbl)
    (hcohEnd : MonoState.CachesCoherent T bundle stEnd)
    (hstep : SuperSlotTargetVTableRawStep T bundle vtEnv rSelf selfDestructRef? target sPre sMid superVtName)
    (hs1 : MonoState.RawSub sMid st1)
    (hrawEnd : MonoState.RawSub st1 stEnd)
    (hvts_prog : ∀ vtNm,
      ((∃ k, (k, vtNm) ∈ st1.vtableAssigned) ∨
       (∃ k, (k, vtNm) ∈ st1.synthVTables) ∨
       (∃ k, (k, vtNm) ∈ st1.builtinSizedVTables)) →
      ∃ vt, prog.vtables.get vtNm = some vt) :
    SuperSlotTargetVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? target superVtName := by
  cases target with
  | Global gid tArgs cArgs trArgs =>
    rcases hstep with ⟨sTys, sConsts, sTrs, sTrParents, fuel', h1, h2, h3, hvt⟩
    rcases (internVTable_and_Synth_mem_cache T bundle fuel').1 gid _ sPre sMid superVtName hvt with
      ⟨env', henv', hmem⟩
    have htbl := vtAssigned_mem_to_tbl hembEnd hcohEnd (MonoState.RawSub.trans hs1 hrawEnd) hmem henv'
    rcases hs1.vt_ext with ⟨pref, hpref⟩
    rcases hvts_prog superVtName (Or.inl ⟨_, by rw [hpref]; exact List.mem_append_right pref hmem⟩) with
      ⟨superVt, hsuperVt⟩
    exact ⟨sTys, sConsts, sTrs, sTrParents, superVt, h1, h2, h3, htbl, hsuperVt⟩
  | TraitRef trId =>
    exact superTraitRefVTableRawStep_to_step hembEnd hcohEnd hstep hs1 hrawEnd hvts_prog

private theorem declaredVTableInst_contentOk {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {globalId : Nat} {vtEnv : MonoEnv}
    {st0 st1 stEnd : MonoState} {vt : VTable}
    (hinst : DeclaredVTableInst T bundle globalId vtEnv st0 st1 vt)
    (hrawEnd : MonoState.RawSub st1 stEnd)
    (hembEnd : MonoTables.Embedded stEnd prog tbl)
    (hcohEnd : MonoState.CachesCoherent T bundle stEnd)
    (hassigned : ∀ k nm, (k, nm) ∈ stEnd.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog stEnd)
    (hvts_prog : ∀ vtNm,
      ((∃ k, (k, vtNm) ∈ st1.vtableAssigned) ∨
       (∃ k, (k, vtNm) ∈ st1.synthVTables) ∨
       (∃ k, (k, vtNm) ∈ st1.builtinSizedVTables)) →
      ∃ vt, prog.vtables.get vtNm = some vt) :
    ∃ rSelf : ResolvedTy, DeclaredVTableOk T bundle prog tbl globalId vtEnv rSelf vt := by
  rcases hinst.spec with
    ⟨vtd, rSelf, al, selfDestructRef?, hvtd, hrSelf, hsdr, htn, hlay, hal, hcells, hdomM, hdomS, hback⟩
  have hsuperFn : ∀ sv stid fnName s0 s1,
      internSuperVTableGetter? sv stid s0 = (fnName, s1) →
      MonoState.RawSub s1 st1 →
      ∃ fn, prog.functions.get fnName = some fn ∧ SuperVTableGetterBody sv stid fn := by
    intro sv stid fnName s0 s1 hget hs1
    have hmem := internSuperVTableGetter?_mem_superGetters hget
    rcases (MonoState.RawSub.trans hs1 hrawEnd).super_ext with ⟨pref, hpref⟩
    exact hsupers sv stid fnName (by rw [hpref]; exact List.mem_append_right pref hmem)
  have hmethodsFn : ∀ slot fnName, vt.methods.get slot = some fnName →
      ∃ fn, prog.functions.get fnName = some fn := by
    intro slot fnName hget
    rcases hback slot fnName hget with
      ⟨_, mFun, s0, s1, _, _, _, habfS0, hrc, _, hs1⟩ |
      ⟨ss, sv, sPre, s0, s1, _, _, _, _, hgetSp, _, hs1⟩
    · rcases resolveCallee?_fun_spec habfS0 hrc with ⟨_, _, ⟨k', _, hmemA⟩, _⟩
      rcases (MonoState.RawSub.trans hs1 hrawEnd).assigned_ext with ⟨pref, hpref⟩
      exact hassigned k' fnName (by rw [hpref]; exact List.mem_append_right pref hmemA)
    · rcases hsuperFn sv ss.superTraitId fnName s0 s1 hgetSp hs1 with ⟨fn, hfn, _⟩
      exact ⟨fn, hfn⟩
  refine ⟨rSelf, ⟨al, hlay, hal⟩, hcells, hmethodsFn,
    ⟨vtd, selfDestructRef?, hvtd, htn, hrSelf, hsdr, ?_, ?_, ?_⟩⟩
  · intro slotIdx mFun hmem
    let ⟨fnName, hget⟩ := hdomM slotIdx mFun hmem
    let ⟨fn, hfn⟩ := hmethodsFn ⟨mkName slotIdx⟩ fnName hget
    exact ⟨fnName, fn, hget, hfn⟩
  · intro ss hmem
    let ⟨fnName, hget⟩ := hdomS ss hmem
    let ⟨fn, hfn⟩ := hmethodsFn ⟨mkName ss.slotIdx⟩ fnName hget
    exact ⟨fnName, fn, hget, hfn⟩
  · intro slot fnName hget
    rcases hback slot fnName hget with
      ⟨si, mFun, s0, s1, hsl, hmem, hguard, habfS0, hrc, _, hs1⟩ |
      ⟨ss, sv, sPre, s0, s1, hsl, hmem, _, hsupStep, hgetSp, _, hs1⟩
    · rcases resolveCallee?_fun_spec habfS0 hrc with ⟨key, hfull, ⟨k', hbeq, hmemA⟩, _⟩
      have hrawS1End : MonoState.RawSub s1 stEnd := MonoState.RawSub.trans hs1 hrawEnd
      have htbl := assigned_mem_to_tbl hembEnd hcohEnd hrawS1End hmemA hbeq
      rcases hrawS1End.assigned_ext with ⟨pref, hpref⟩
      rcases hassigned k' fnName (by rw [hpref]; exact List.mem_append_right pref hmemA) with ⟨fn, hfn⟩
      exact Or.inl ⟨si, mFun, key, fn, hsl, hmem, hguard, hfull, htbl, hfn⟩
    · rcases hsuperFn sv ss.superTraitId fnName s0 s1 hgetSp hs1 with ⟨fn, hfn, hbody⟩
      have hmemSG := internSuperVTableGetter?_mem_superGetters hgetSp
      have htblSG := superGetter_mem_to_tbl hembEnd hcohEnd (MonoState.RawSub.trans hs1 hrawEnd) hmemSG
      have hs0Sub1 : MonoState.RawSub s0 st1 :=
        MonoState.RawSub.trans (internSuperVTableGetter?_rawSub sv ss.superTraitId s0 |>.trans
          (by rw [hgetSp]; exact MonoState.RawSub.refl _)) hs1
      have hstepTbl := superSlotTargetVTableRawStep_to_step hembEnd hcohEnd hsupStep hs0Sub1 hrawEnd hvts_prog
      exact Or.inr ⟨ss, sv, fn, hsl, hmem, hstepTbl, htblSG, hfn, hbody⟩

private theorem synthesizedVTableInst_contentOk {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {implId : Nat} {vtEnv : MonoEnv}
    {st0 st1 stEnd : MonoState} {vt : VTable}
    (hinst : SynthesizedVTableInst T bundle implId vtEnv st0 st1 vt)
    (hrawEnd : MonoState.RawSub st1 stEnd)
    (hembEnd : MonoTables.Embedded stEnd prog tbl)
    (hcohEnd : MonoState.CachesCoherent T bundle stEnd)
    (hassigned : ∀ k nm, (k, nm) ∈ stEnd.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hshims : ∀ k nm, (k, nm) ∈ stEnd.vtableMethodShims → ∃ fn, prog.functions.get nm = some fn)
    (hdrops : ∀ k nm, (k, nm) ∈ stEnd.dropShims → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog stEnd)
    (hvts_prog : ∀ vtNm,
      ((∃ k, (k, vtNm) ∈ st1.vtableAssigned) ∨
       (∃ k, (k, vtNm) ∈ st1.synthVTables) ∨
       (∃ k, (k, vtNm) ∈ st1.builtinSizedVTables)) →
      ∃ vt, prog.vtables.get vtNm = some vt) :
    ∃ rSelf : ResolvedTy, SynthesizedVTableOk T bundle prog tbl implId vtEnv rSelf vt := by
  rcases hinst.spec with
    ⟨timpl, td, selfPolyTy, rSelf, al, selfDestructRef?, htimpl, htd, hselfTy, hrSelf, hsdr, htn, hlay, hal, hcells, hdom, hback⟩
  have hsuperFn : ∀ sv stid fnName s0 s1,
      internSuperVTableGetter? sv stid s0 = (fnName, s1) →
      MonoState.RawSub s1 st1 →
      ∃ fn, prog.functions.get fnName = some fn ∧ SuperVTableGetterBody sv stid fn := by
    intro sv stid fnName s0 s1 hget hs1
    have hmem := internSuperVTableGetter?_mem_superGetters hget
    rcases (MonoState.RawSub.trans hs1 hrawEnd).super_ext with ⟨pref, hpref⟩
    exact hsupers sv stid fnName (by rw [hpref]; exact List.mem_append_right pref hmem)
  have hmethodsFn : ∀ slot fnName, vt.methods.get slot = some fnName →
      ∃ fn, prog.functions.get fnName = some fn := by
    intro slot fnName hget
    rcases hback slot fnName hget with ⟨si, s0, s1, _, _, hs1, hprov⟩
    rcases hprov with
      ⟨mid, mFun, habfS0, _, _, _, hshim⟩ |
      ⟨dRef, _, _, _, _, _, _, hdrop⟩ |
      ⟨impIdx, stid, superTrId, sv, sPre, _, _, _, _, _, _, _, _, hgetSp⟩
    · rcases internVTableMethodShim?_spec habfS0 hshim with ⟨_, _, _, _, _, _, _, hmemS, _⟩
      rcases (MonoState.RawSub.trans hs1 hrawEnd).vtableMethodShims_ext with ⟨pref, hpref⟩
      exact hshims _ fnName (by rw [hpref]; exact List.mem_append_right pref hmemS)
    · rcases internDropShimForDestruct?_mem_exact hdrop with ⟨_, _, hmemD⟩
      rcases (MonoState.RawSub.trans hs1 hrawEnd).dropShims_ext with ⟨pref, hpref⟩
      exact hdrops _ fnName (by rw [hpref]; exact List.mem_append_right pref hmemD)
    · rcases hsuperFn sv stid fnName s0 s1 hgetSp hs1 with ⟨fn, hfn, _⟩
      exact ⟨fn, hfn⟩
  refine ⟨rSelf, ⟨al, hlay, hal⟩, hcells, hmethodsFn,
    ⟨timpl, td, selfPolyTy, selfDestructRef?, htimpl, htd, htn, hselfTy, hrSelf, hsdr, ?_, ?_⟩⟩
  · intro slotIdx hmem
    let ⟨fnName, hget⟩ := hdom slotIdx hmem
    let ⟨fn, hfn⟩ := hmethodsFn ⟨mkName slotIdx⟩ fnName hget
    exact ⟨fnName, fn, hget, hfn⟩
  · intro slot fnName hget
    rcases hback slot fnName hget with ⟨si, s0, s1, hsl, hmem, hs1, hprov⟩
    refine ⟨si, hsl, hmem, ?_⟩
    rcases hprov with
      ⟨mid, mFun, habfS0, _, hmap, htm, hshim⟩ |
      ⟨dRef, _, _, hvm, hns, hds, hsdrEq, hdrop⟩ |
      ⟨impIdx, stid, superTrId, sv, sPre, _, hvm, hns, hdropNe, hsp, himpSup, hsupStep, _, hgetSp⟩
    · rcases internVTableMethodShim?_spec habfS0 hshim with
        ⟨concreteKey, concreteFn, dynRecvTy, shimAbi, isByValueSelf, hspec, ⟨k', hbeq, hmemA⟩, hmemS, _⟩
      have hrawS1End : MonoState.RawSub s1 stEnd := MonoState.RawSub.trans hs1 hrawEnd
      have htblFn := assigned_mem_to_tbl hembEnd hcohEnd hrawS1End hmemA hbeq
      rcases hrawS1End.assigned_ext with ⟨prefA, hprefA⟩
      rcases hassigned k' concreteFn (by rw [hprefA]; exact List.mem_append_right prefA hmemA) with ⟨cfn, hcfn⟩
      have htblShim := vtableMethodShim_mem_to_tbl hembEnd hcohEnd hrawS1End hmemS
      rcases hrawS1End.vtableMethodShims_ext with ⟨prefS, hprefS⟩
      rcases hshims _ fnName (by rw [hprefS]; exact List.mem_append_right prefS hmemS) with ⟨fn, hfn⟩
      exact Or.inl ⟨mid, mFun, concreteKey, dynRecvTy, shimAbi, isByValueSelf, concreteFn, cfn, fn,
        hmap, htm, hspec, htblFn, hcfn, htblShim, hfn⟩
    · rcases internDropShimForDestruct?_mem_exact hdrop with ⟨dRef', hdrefEq, hmemD⟩
      have hrawS1End : MonoState.RawSub s1 stEnd := MonoState.RawSub.trans hs1 hrawEnd
      have htblD := dropShim_mem_to_tbl hembEnd hcohEnd hrawS1End hmemD hdrefEq
      rcases hrawS1End.dropShims_ext with ⟨prefD, hprefD⟩
      rcases hdrops _ fnName (by rw [hprefD]; exact List.mem_append_right prefD hmemD) with ⟨fn, hfn⟩
      exact Or.inr (Or.inl ⟨dRef, fn, hvm, hns, hds, hsdrEq, htblD, hfn⟩)
    · rcases hsuperFn sv stid fnName s0 s1 hgetSp hs1 with ⟨fn, hfn, hbody⟩
      have hmemSG := internSuperVTableGetter?_mem_superGetters hgetSp
      have htblSG := superGetter_mem_to_tbl hembEnd hcohEnd (MonoState.RawSub.trans hs1 hrawEnd) hmemSG
      have hs0Sub1 : MonoState.RawSub s0 st1 :=
        MonoState.RawSub.trans (internSuperVTableGetter?_rawSub sv stid s0 |>.trans
          (by rw [hgetSp]; exact MonoState.RawSub.refl _)) hs1
      have hstepTbl := superTraitRefVTableRawStep_to_step hembEnd hcohEnd hsupStep hs0Sub1 hrawEnd hvts_prog
      exact Or.inr (Or.inr ⟨impIdx, stid, superTrId, sv, fn, hvm, hns, hdropNe, hsp, himpSup,
        hstepTbl, htblSG, hfn, hbody⟩)

private theorem internVTable_and_Synth_cache_pres (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables) (fuel : Nat) (stEnd : MonoState)
    (hembEnd : MonoTables.Embedded stEnd prog tbl)
    (hcohEnd : MonoState.CachesCoherent T bundle stEnd)
    (hle : stEnd.nextVTableId ≤ UInt32.size)
    (hassigned : ∀ k nm, (k, nm) ∈ stEnd.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hshims : ∀ k nm, (k, nm) ∈ stEnd.vtableMethodShims → ∃ fn, prog.functions.get nm = some fn)
    (hdrops : ∀ k nm, (k, nm) ∈ stEnd.dropShims → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog stEnd) :
    (∀ (pending : List VTableName) (globalId : Nat) (vtEnv : MonoEnv)
      (st0 st1 : MonoState) (vtName : VTableName),
      AssignedByFunSub st0 →
      internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1) →
      MonoState.RawSub st1 stEnd →
      st1.nextVTableId ≤ stEnd.nextVTableId →
      (∀ nm v, st1.vtables.get nm = some v → prog.vtables.get nm = some v) →
      (∀ vtNm ∈ pending, ∃ vt, prog.vtables.get vtNm = some vt) →
      VtBelow st0 →
      VTableCacheWfPending T bundle prog tbl pending st0 →
      VTableCacheWfPending T bundle prog tbl pending st1 ∧ VtBelow st1) ∧
    (∀ (pending : List VTableName) (implId : Nat) (vtEnv : MonoEnv)
      (st0 st1 : MonoState) (vtName : VTableName),
      AssignedByFunSub st0 →
      internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1) →
      MonoState.RawSub st1 stEnd →
      st1.nextVTableId ≤ stEnd.nextVTableId →
      (∀ nm v, st1.vtables.get nm = some v → prog.vtables.get nm = some v) →
      (∀ vtNm ∈ pending, ∃ vt, prog.vtables.get vtNm = some vt) →
      VtBelow st0 →
      VTableCacheWfPending T bundle prog tbl pending st0 →
      VTableCacheWfPending T bundle prog tbl pending st1 ∧ VtBelow st1) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ h; unfold internVTable? at h; cases h
    · intro _ _ _ _ _ _ _ h; unfold internSynthesizedVTable? at h; cases h
  | succ fuel' ih =>
    constructor
    · intro pending globalId vtEnv st0 st1 vtName habf0 hint hrawEnd hnext1 hvt1_prog hpending hbelow0 hcache0
      have hmStep := (internVTable_and_Synth_vtMonotone T bundle (fuel' + 1)).1 globalId vtEnv st0 st1 vtName hint
      have hbelow1 := hmStep.below hbelow0
      rcases internVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨vtd, rSelf, sz, al, cells, selfDestructRef?, res1, res2,
          hvtd, hrSelf, hlay, hcells, _, hfor1, hfor2, rfl, rfl⟩
      · exact ⟨hcache0, hbelow0⟩
      · let curVtName : VTableName := ⟨mkName st0.nextVTableId⟩
        let cur0 : MonoState := {
          st0 with
            vtableAssigned := ({ globalId, env := vtEnv }, curVtName) :: st0.vtableAssigned
            nextVTableId := st0.nextVTableId + 1
        }
        let vt0 : VTable := {
          trait_name := ⟨mkName vtd.traitId⟩, size := sz, align := al, cells := cells, methods := res2.2
        }
        let stFinal : MonoState := { res2.1 with vtables := (res2.1.vtables.insert curVtName vt0).2 }
        have hvtCurProg : prog.vtables.get curVtName = some vt0 :=
          hvt1_prog curVtName vt0 (specMap_get_insert_self _ _ _)
        have hpendNext : ∀ vtNm ∈ curVtName :: pending, ∃ vt, prog.vtables.get vtNm = some vt := by
          intro vtNm hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact ⟨vt0, hvtCurProg⟩
          · exact hpending vtNm htail
        have hcur0Raw : MonoState.RawSub st0 cur0 :=
          { MonoState.RawSub.refl st0 with nextVt_le := Nat.le_succ _, vt_ext := ⟨[_], rfl⟩ }
        have hcur0Below : VtBelow cur0 := by
          refine ⟨fun nm vt hget => ?_, fun k nm hm => ?_, fun k nm hm => ?_, fun k nm hm => ?_⟩
          · rcases hbelow0.1 nm vt hget with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          · rcases hbelow0.2.1 k nm hm with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          · rcases List.mem_cons.mp hm with ⟨_, rfl⟩ | htail
            · exact ⟨st0.nextVTableId, Nat.lt_succ_self _, rfl⟩
            · rcases hbelow0.2.2.1 k nm htail with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          · rcases hbelow0.2.2.2 k nm hm with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
        have hcur0Cache : VTableCacheWfPending T bundle prog tbl (curVtName :: pending) cur0 := by
          have hw := vtableCacheWfPending_weaken (vtName := curVtName) hcache0
          refine ⟨hw.1, fun k nm hm => ?_, hw.2.2⟩
          rcases List.mem_cons.mp hm with hhead | htail
          · cases hhead; exact Or.inl (List.mem_cons_self ..)
          · exact hw.2.1 k nm htail
        let R : MonoState → MonoState → Prop := fun a b => MonoState.RawSub a b ∧ VtMonotone a b
        have hR_refl : ∀ s, R s s := fun s => ⟨MonoState.RawSub.refl s, VtMonotone.refl s⟩
        have hR_trans : ∀ a b c, R a b → R b c → R a c :=
          fun _ _ _ h1 h2 => ⟨MonoState.RawSub.trans h1.1 h2.1, VtMonotone.trans h1.2 h2.2⟩
        let Inv1 : MonoState × SpecMap TraitMethodName FnName → Prop := fun p =>
          MonoState.RawSub st0 p.1 ∧ VtMonotone cur0 p.1 ∧ VtBelow p.1 ∧
          VTableCacheWfPending T bundle prog tbl (curVtName :: pending) p.1 ∧ AssignedByFunSub p.1
        have hinv1 : Inv1 res1 := by
          refine list_forIn_except_inv _ (cur0, SpecMap.empty) res1 _ Inv1
            ⟨hcur0Raw, VtMonotone.refl cur0, hcur0Below, hcur0Cache, habf0⟩
            (fun item _ p hp _ hstep => by
              try dsimp only at hstep
              obtain ⟨r, hrc, hstep⟩ := except_bind_ok hstep; cases hstep
              have hsc := resolveCallee?_sameVtCaches hrc
              rcases resolveCallee?_fun_spec hp.2.2.2.2 hrc with ⟨_, _, _, habfR⟩
              exact ⟨MonoState.RawSub.trans hp.1 (resolveCallee?_rawSub T bundle vtEnv (.Fun item.2) p.1 r.2 r.1 hrc),
                VtMonotone.trans hp.2.1 hsc.to_vtMonotone,
                hsc.to_vtMonotone.below hp.2.2.1,
                vtableCacheWfPending_sameVtCaches hsc hp.2.2.2.1,
                habfR⟩)
            hfor1
        have hmCur2 : VtMonotone cur0 res2.1 := by
          refine VtMonotone.trans hinv1.2.1
            (list_forIn_except_rel _ res1 res2 _ R hR_refl hR_trans
              (fun ss _ p stepOut hstep => by
                rcases vtableSuperSlot_step_cases hstep with
                  ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
                · exact ⟨_, rfl,
                    MonoState.RawSub.trans (internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs)
                      (internSuperVTableGetter?_rawSub sv _ ns),
                    VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').1 gid env _ _ _ hs)
                      (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                · exact ⟨_, rfl,
                    MonoState.RawSub.trans (internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs)
                      (internSuperVTableGetter?_rawSub sv _ ns),
                    VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').2 iid env _ _ _ hs)
                      (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                · exact ⟨_, rfl,
                    MonoState.RawSub.trans (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs)
                      (internSuperVTableGetter?_rawSub sv _ ns),
                    VtMonotone.trans (internBuiltinSizedVTable?_vtMonotone hs)
                      (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩)
              hfor2).2
        have hnextRes2 : res2.1.nextVTableId ≤ stEnd.nextVTableId := hnext1
        have hleRes2 : res2.1.nextVTableId ≤ UInt32.size := Nat.le_trans hnextRes2 hle
        have hcurLtRes2 : st0.nextVTableId < res2.1.nextVTableId :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur2.next_le
        have hcurNeq : ∀ {id : Nat}, id < res2.1.nextVTableId → id ≠ st0.nextVTableId →
            (⟨mkName id⟩ : VTableName) ≠ curVtName := by
          intro id hid hne heq
          exact hne (mkName_inj (Nat.lt_of_lt_of_le hid hleRes2)
            (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq))
        have hres2_prog : ∀ nm v, res2.1.vtables.get nm = some v → prog.vtables.get nm = some v := by
          intro nm v hget
          apply hvt1_prog nm v
          have hne : nm ≠ curVtName := by
            rcases hmCur2.vt_range nm v hget with ⟨vtC, hC, _⟩ | ⟨id, hid0, hid1, rfl⟩
            · rcases hbelow0.1 nm vtC hC with ⟨id, hid, rfl⟩
              exact hcurNeq (Nat.lt_trans hid hcurLtRes2) (Nat.ne_of_lt hid)
            · exact hcurNeq hid1 (Nat.ne_of_gt hid0)
          exact (specMap_get_insert_ne _ hne.symm vt0).trans hget
        let Inv2 : MonoState × SpecMap TraitMethodName FnName → Prop := fun p =>
          MonoState.RawSub st0 p.1 ∧ VtBelow p.1 ∧
          VTableCacheWfPending T bundle prog tbl (curVtName :: pending) p.1 ∧ AssignedByFunSub p.1
        have hinv2 : Inv2 res2 := by
          refine (list_forIn_except_inv_rel _ res1 res2 _ R hR_refl hR_trans
            (fun ss _ p stepOut hstep => by
              rcases vtableSuperSlot_step_cases hstep with
                ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
              · exact ⟨_, rfl,
                  MonoState.RawSub.trans (internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs)
                    (internSuperVTableGetter?_rawSub sv _ ns),
                  VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').1 gid env _ _ _ hs)
                    (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
              · exact ⟨_, rfl,
                  MonoState.RawSub.trans (internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs)
                    (internSuperVTableGetter?_rawSub sv _ ns),
                  VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').2 iid env _ _ _ hs)
                    (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
              · exact ⟨_, rfl,
                  MonoState.RawSub.trans (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs)
                    (internSuperVTableGetter?_rawSub sv _ ns),
                  VtMonotone.trans (internBuiltinSizedVTable?_vtMonotone hs)
                    (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩)
            Inv2 ⟨hinv1.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2⟩
            (fun ss _ p p' hp hstep hrestR => by
              rcases vtableSuperSlot_step_cases hstep with
                ⟨sv, ns, hstepEq, hsupCase, _⟩
              have hp' := ForInStep.yield.inj hstepEq
              cases hp'
              have hgetRaw := internSuperVTableGetter?_rawSub sv ss.superTraitId ns
              have hscGet := internSuperVTableGetter?_sameVtCaches' sv ss.superTraitId ns
              have hrawRes2End : MonoState.RawSub res2.1 stEnd :=
                MonoState.RawSub.trans (rawSub_with_vtables _ _) hrawEnd
              have hrawSupEnd : MonoState.RawSub ns stEnd :=
                MonoState.RawSub.trans hgetRaw (MonoState.RawSub.trans hrestR.1 hrawRes2End)
              have hmSupRes2 : VtMonotone ns res2.1 :=
                VtMonotone.trans hscGet.to_vtMonotone hrestR.2
              rcases hsupCase with ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩
              · have hrawSup := internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs
                have hmSup := (internVTable_and_Synth_vtMonotone T bundle fuel').1 gid env _ _ _ hs
                have hbSup : VtBelow ns := hmSup.below hp.2.1
                have hnextSup : ns.nextVTableId ≤ stEnd.nextVTableId :=
                  Nat.le_trans hmSupRes2.next_le hnextRes2
                have hvtSup_prog : ∀ nm v, ns.vtables.get nm = some v → prog.vtables.get nm = some v :=
                  fun nm v hg => hres2_prog nm v (hmSupRes2.vt_sub hbSup hleRes2 nm v hg)
                have hcSup := ih.1 (curVtName :: pending) gid env p.1 ns sv hp.2.2.2 hs
                  hrawSupEnd hnextSup hvtSup_prog hpendNext hp.2.1 hp.2.2.1
                have habfNs := (internVTable_and_Synth_assignedByFunSub T bundle fuel').1 gid env p.1 ns sv hp.2.2.2 hs
                exact ⟨MonoState.RawSub.trans hp.1 (MonoState.RawSub.trans hrawSup hgetRaw),
                  hscGet.to_vtMonotone.below hcSup.2,
                  vtableCacheWfPending_sameVtCaches hscGet hcSup.1,
                  internSuperVTableGetter?_assignedByFunSub habfNs⟩
              · have hrawSup := internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs
                have hmSup := (internVTable_and_Synth_vtMonotone T bundle fuel').2 iid env _ _ _ hs
                have hbSup : VtBelow ns := hmSup.below hp.2.1
                have hnextSup : ns.nextVTableId ≤ stEnd.nextVTableId :=
                  Nat.le_trans hmSupRes2.next_le hnextRes2
                have hvtSup_prog : ∀ nm v, ns.vtables.get nm = some v → prog.vtables.get nm = some v :=
                  fun nm v hg => hres2_prog nm v (hmSupRes2.vt_sub hbSup hleRes2 nm v hg)
                have hcSup := ih.2 (curVtName :: pending) iid env p.1 ns sv hp.2.2.2 hs
                  hrawSupEnd hnextSup hvtSup_prog hpendNext hp.2.1 hp.2.2.1
                have habfNs := (internVTable_and_Synth_assignedByFunSub T bundle fuel').2 iid env p.1 ns sv hp.2.2.2 hs
                exact ⟨MonoState.RawSub.trans hp.1 (MonoState.RawSub.trans hrawSup hgetRaw),
                  hscGet.to_vtMonotone.below hcSup.2,
                  vtableCacheWfPending_sameVtCaches hscGet hcSup.1,
                  internSuperVTableGetter?_assignedByFunSub habfNs⟩
              · have hrawSup := internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs
                have hmSup := internBuiltinSizedVTable?_vtMonotone hs
                have hbSup : VtBelow ns := hmSup.below hp.2.1
                have hvtSup_prog : ∀ nm v, ns.vtables.get nm = some v → prog.vtables.get nm = some v :=
                  fun nm v hg => hres2_prog nm v (hmSupRes2.vt_sub hbSup hleRes2 nm v hg)
                have hcSup := builtinSizedVTable_cache_pres hs hrawSupEnd hembEnd hcohEnd
                  hvtSup_prog hp.2.2.1 hp.2.1 hdrops
                have habfNs := internBuiltinSizedVTable?_assignedByFunSub hp.2.2.2 hs
                exact ⟨MonoState.RawSub.trans hp.1 (MonoState.RawSub.trans hrawSup hgetRaw),
                  hscGet.to_vtMonotone.below hcSup.2,
                  vtableCacheWfPending_sameVtCaches hscGet hcSup.1,
                  internSuperVTableGetter?_assignedByFunSub habfNs⟩)
            hfor2).1
        have hfresh : stFinal.nextVTableId ≠ st0.nextVTableId := Nat.ne_of_gt hcurLtRes2
        have hvts_prog : ∀ vtNm,
            ((∃ k, (k, vtNm) ∈ stFinal.vtableAssigned) ∨
             (∃ k, (k, vtNm) ∈ stFinal.synthVTables) ∨
             (∃ k, (k, vtNm) ∈ stFinal.builtinSizedVTables)) →
            ∃ vt, prog.vtables.get vtNm = some vt := by
          intro vtNm hmem
          rcases hmem with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
          · rcases hinv2.2.2.1.2.1 k vtNm hk with hpend | ⟨_, vt, hvt, _⟩
            · exact hpendNext vtNm hpend
            · exact ⟨vt, hvt⟩
          · rcases hinv2.2.2.1.2.2 k.1 k.2 vtNm hk with hpend | ⟨_, vt, hvt, _⟩
            · exact hpendNext vtNm hpend
            · exact ⟨vt, hvt⟩
          · rcases hinv2.2.2.1.1 k.1 k.2.1 k.2.2 vtNm hk with hpend | ⟨vt, hvt, _⟩
            · exact hpendNext vtNm hpend
            · exact ⟨vt, hvt⟩
        have hinst := (internVTable_and_Synth_fresh_core T bundle prog (fuel' + 1)).1
          globalId vtEnv st0 stFinal curVtName vt0 habf0 hint hfresh hvt1_prog hvtCurProg
        rcases declaredVTableInst_contentOk hinst hrawEnd hembEnd hcohEnd hassigned hsupers hvts_prog with
          ⟨rSelf', hok'⟩
        refine ⟨⟨?_, ?_, ?_⟩, hbelow1⟩
        · intro tid' pi' dRef' nm' hmem
          rcases (hinv2.2.2.1.1 tid' pi' dRef' nm' hmem) with hpend | hokPrev
          · rcases List.mem_cons.mp hpend with rfl | htail
            · exfalso
              rcases hmCur2.builtin_range ((tid', pi', dRef')) curVtName hmem with hC | ⟨id, hid0, hid1, heq⟩
              · rcases hbelow0.2.1 _ _ hC with ⟨id, hid, heq⟩
                exact absurd (mkName_inj (Nat.lt_of_lt_of_le (Nat.lt_trans hid hcurLtRes2) hleRes2)
                  (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq.symm)) (Nat.ne_of_lt hid)
              · exact absurd (mkName_inj (Nat.lt_of_lt_of_le hid1 hleRes2)
                  (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq.symm)) (Nat.ne_of_gt hid0)
            · exact Or.inl htail
          · exact Or.inr hokPrev
        · intro k nm' hmem
          rcases (hinv2.2.2.1.2.1 k nm' hmem) with hpend | hokPrev
          · rcases List.mem_cons.mp hpend with rfl | htail
            · have hcurK : k = { globalId, env := vtEnv } := by
                rcases hmCur2.vtAssigned_range k curVtName hmem with hC | ⟨id, hid0, hid1, heq⟩
                · rcases List.mem_cons.mp hC with hhead | htail0
                  · cases hhead; rfl
                  · exfalso
                    rcases hbelow0.2.2.1 _ _ htail0 with ⟨id, hid, heq⟩
                    exact absurd (mkName_inj (Nat.lt_of_lt_of_le (Nat.lt_trans hid hcurLtRes2) hleRes2)
                      (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq.symm)) (Nat.ne_of_lt hid)
                · exfalso
                  exact absurd (mkName_inj (Nat.lt_of_lt_of_le hid1 hleRes2)
                    (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq.symm)) (Nat.ne_of_gt hid0)
              subst hcurK
              exact Or.inr ⟨rSelf', vt0, hvtCurProg, hok'⟩
            · exact Or.inl htail
          · exact Or.inr hokPrev
        · intro iid' env' nm' hmem
          rcases (hinv2.2.2.1.2.2 iid' env' nm' hmem) with hpend | hokPrev
          · rcases List.mem_cons.mp hpend with rfl | htail
            · exfalso
              rcases hmCur2.synth_range (iid', env') curVtName hmem with hC | ⟨id, hid0, hid1, heq⟩
              · rcases hbelow0.2.2.2 _ _ hC with ⟨id, hid, heq⟩
                exact absurd (mkName_inj (Nat.lt_of_lt_of_le (Nat.lt_trans hid hcurLtRes2) hleRes2)
                  (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq.symm)) (Nat.ne_of_lt hid)
              · exact absurd (mkName_inj (Nat.lt_of_lt_of_le hid1 hleRes2)
                  (Nat.lt_of_lt_of_le hcurLtRes2 hleRes2) (VTableName.mk.inj heq.symm)) (Nat.ne_of_gt hid0)
            · exact Or.inl htail
          · exact Or.inr hokPrev
    · intro pending implId vtEnv st0 st1 vtName habf0 hint hrawEnd hnext1 hvt1_prog hpending hbelow0 hcache0
      have hmStep := (internVTable_and_Synth_vtMonotone T bundle (fuel' + 1)).2 implId vtEnv st0 st1 vtName hint
      have hbelow1 := hmStep.below hbelow0
      rcases internSynthesizedVTable?_cases hint with ⟨rfl, _⟩ |
        ⟨timpl, td, selfPolyTy, rSelf, sz, al, cells, selfDestructRef?, res,
          htimpl, htd, hselfTy, hrSelf, hlay, hcells, _, hfor, rfl, rfl⟩
      · exact ⟨hcache0, hbelow0⟩
      · let curVtName : VTableName := ⟨mkName st0.nextVTableId⟩
        let cur0 : MonoState := {
          st0 with
            synthVTables := ((implId, vtEnv), curVtName) :: st0.synthVTables
            nextVTableId := st0.nextVTableId + 1
        }
        let vt0 : VTable := {
          trait_name := ⟨mkName td.id⟩, size := sz, align := al, cells := cells, methods := res.2
        }
        let stFinal : MonoState := { res.1 with vtables := (res.1.vtables.insert curVtName vt0).2 }
        have hvtCurProg : prog.vtables.get curVtName = some vt0 :=
          hvt1_prog curVtName vt0 (specMap_get_insert_self _ _ _)
        have hpendNext : ∀ vtNm ∈ curVtName :: pending, ∃ vt, prog.vtables.get vtNm = some vt := by
          intro vtNm hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact ⟨vt0, hvtCurProg⟩
          · exact hpending vtNm htail
        have hcur0Raw : MonoState.RawSub st0 cur0 :=
          { MonoState.RawSub.refl st0 with nextVt_le := Nat.le_succ _, synth_ext := ⟨[_], rfl⟩ }
        have hcur0Below : VtBelow cur0 := by
          refine ⟨fun nm vt hget => ?_, fun k nm hm => ?_, fun k nm hm => ?_, fun k nm hm => ?_⟩
          · rcases hbelow0.1 nm vt hget with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          · rcases hbelow0.2.1 k nm hm with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          · rcases hbelow0.2.2.1 k nm hm with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
          · rcases List.mem_cons.mp hm with ⟨_, rfl⟩ | htail
            · exact ⟨st0.nextVTableId, Nat.lt_succ_self _, rfl⟩
            · rcases hbelow0.2.2.2 k nm htail with ⟨id, hid, hnm⟩; exact ⟨id, Nat.lt_succ_of_lt hid, hnm⟩
        have hcur0Cache : VTableCacheWfPending T bundle prog tbl (curVtName :: pending) cur0 := by
          have hw := vtableCacheWfPending_weaken (vtName := curVtName) hcache0
          refine ⟨hw.1, hw.2.1, fun iid env nm hm => ?_⟩
          rcases List.mem_cons.mp hm with hhead | htail
          · cases hhead; exact Or.inl (List.mem_cons_self ..)
          · exact hw.2.2 iid env nm htail
        let R : MonoState → MonoState → Prop := fun a b => MonoState.RawSub a b ∧ VtMonotone a b
        have hR_refl : ∀ s, R s s := fun s => ⟨MonoState.RawSub.refl s, VtMonotone.refl s⟩
        have hR_trans : ∀ a b c, R a b → R b c → R a c :=
          fun _ _ _ h1 h2 => ⟨MonoState.RawSub.trans h1.1 h2.1, VtMonotone.trans h1.2 h2.2⟩
        have hmCur : VtMonotone cur0 res.1 :=
          (list_forIn_except_rel _ (cur0, SpecMap.empty) res _ R hR_refl hR_trans
            (fun slotIdx _ p stepOut hstep => by
              try dsimp only at hstep
              split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep
                exact ⟨_, rfl, internVTableMethodShim?_rawSub T bundle _ _ _ _ p.1 r.2 r.1 hs,
                  (internVTableMethodShim?_sameVtCaches hs).to_vtMonotone⟩
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep
                  exact ⟨_, rfl, internVTableMethodShim?_rawSub T bundle _ _ _ _ p.1 r.2 r.1 hs,
                    (internVTableMethodShim?_sameVtCaches hs).to_vtMonotone⟩
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    obtain ⟨r, hd, hstep⟩ := except_bind_ok hstep; cases hstep
                    exact ⟨_, rfl, internDropShimForDestruct?_rawSub T bundle _ _ _ p.1 r.2 r.1 hd,
                      (internDropShimForDestruct?_sameVtCaches hd).to_vtMonotone⟩
                  · split at hstep
                    · split at hstep <;> try (cases hstep; done)
                      rcases synthSuperSlot_step_cases hstep with
                        ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
                      · exact ⟨_, rfl,
                          MonoState.RawSub.trans (internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs)
                            (internSuperVTableGetter?_rawSub sv _ ns),
                          VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').1 gid env _ _ _ hs)
                            (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                      · exact ⟨_, rfl,
                          MonoState.RawSub.trans (internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs)
                            (internSuperVTableGetter?_rawSub sv _ ns),
                          VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').2 iid env _ _ _ hs)
                            (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                      · exact ⟨_, rfl,
                          MonoState.RawSub.trans (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs)
                            (internSuperVTableGetter?_rawSub sv _ ns),
                          VtMonotone.trans (internBuiltinSizedVTable?_vtMonotone hs)
                            (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                    · cases hstep)
            hfor).2
        have hnextRes : res.1.nextVTableId ≤ stEnd.nextVTableId := hnext1
        have hleRes : res.1.nextVTableId ≤ UInt32.size := Nat.le_trans hnextRes hle
        have hcurLtRes : st0.nextVTableId < res.1.nextVTableId :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmCur.next_le
        have hcurNeq : ∀ {id : Nat}, id < res.1.nextVTableId → id ≠ st0.nextVTableId →
            (⟨mkName id⟩ : VTableName) ≠ curVtName := by
          intro id hid hne heq
          exact hne (mkName_inj (Nat.lt_of_lt_of_le hid hleRes)
            (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq))
        have hres_prog : ∀ nm v, res.1.vtables.get nm = some v → prog.vtables.get nm = some v := by
          intro nm v hget
          apply hvt1_prog nm v
          have hne : nm ≠ curVtName := by
            rcases hmCur.vt_range nm v hget with ⟨vtC, hC, _⟩ | ⟨id, hid0, hid1, rfl⟩
            · rcases hbelow0.1 nm vtC hC with ⟨id, hid, rfl⟩
              exact hcurNeq (Nat.lt_trans hid hcurLtRes) (Nat.ne_of_lt hid)
            · exact hcurNeq hid1 (Nat.ne_of_gt hid0)
          exact (specMap_get_insert_ne _ hne.symm vt0).trans hget
        let Inv : MonoState × SpecMap TraitMethodName FnName → Prop := fun p =>
          MonoState.RawSub st0 p.1 ∧ VtBelow p.1 ∧
          VTableCacheWfPending T bundle prog tbl (curVtName :: pending) p.1 ∧ AssignedByFunSub p.1
        have hinv : Inv res := by
          refine (list_forIn_except_inv_rel _ (cur0, SpecMap.empty) res _ R hR_refl hR_trans
            (fun slotIdx _ p stepOut hstep => by
              try dsimp only at hstep
              split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep
                exact ⟨_, rfl, internVTableMethodShim?_rawSub T bundle _ _ _ _ p.1 r.2 r.1 hs,
                  (internVTableMethodShim?_sameVtCaches hs).to_vtMonotone⟩
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep
                  exact ⟨_, rfl, internVTableMethodShim?_rawSub T bundle _ _ _ _ p.1 r.2 r.1 hs,
                    (internVTableMethodShim?_sameVtCaches hs).to_vtMonotone⟩
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    obtain ⟨r, hd, hstep⟩ := except_bind_ok hstep; cases hstep
                    exact ⟨_, rfl, internDropShimForDestruct?_rawSub T bundle _ _ _ p.1 r.2 r.1 hd,
                      (internDropShimForDestruct?_sameVtCaches hd).to_vtMonotone⟩
                  · split at hstep
                    · split at hstep <;> try (cases hstep; done)
                      rcases synthSuperSlot_step_cases hstep with
                        ⟨sv, ns, rfl, ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩, _⟩
                      · exact ⟨_, rfl,
                          MonoState.RawSub.trans (internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs)
                            (internSuperVTableGetter?_rawSub sv _ ns),
                          VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').1 gid env _ _ _ hs)
                            (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                      · exact ⟨_, rfl,
                          MonoState.RawSub.trans (internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs)
                            (internSuperVTableGetter?_rawSub sv _ ns),
                          VtMonotone.trans ((internVTable_and_Synth_vtMonotone T bundle fuel').2 iid env _ _ _ hs)
                            (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                      · exact ⟨_, rfl,
                          MonoState.RawSub.trans (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs)
                            (internSuperVTableGetter?_rawSub sv _ ns),
                          VtMonotone.trans (internBuiltinSizedVTable?_vtMonotone hs)
                            (internSuperVTableGetter?_sameVtCaches' sv _ ns).to_vtMonotone⟩
                    · cases hstep)
            Inv ⟨hcur0Raw, hcur0Below, hcur0Cache, habf0⟩
            (fun slotIdx _ p p' hp hstep hrestR => by
              try dsimp only at hstep
              split at hstep
              · split at hstep <;> try (cases hstep; done)
                obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep
                have hsc := internVTableMethodShim?_sameVtCaches hs
                rcases internVTableMethodShim?_spec hp.2.2.2 hs with ⟨_, _, _, _, _, _, _, _, habfR⟩
                exact ⟨MonoState.RawSub.trans hp.1 (internVTableMethodShim?_rawSub T bundle _ _ _ _ p.1 r.2 r.1 hs),
                  hsc.to_vtMonotone.below hp.2.1,
                  vtableCacheWfPending_sameVtCaches hsc hp.2.2.1,
                  habfR⟩
              · split at hstep
                · split at hstep <;> try (cases hstep; done)
                  obtain ⟨r, hs, hstep⟩ := except_bind_ok hstep; cases hstep
                  have hsc := internVTableMethodShim?_sameVtCaches hs
                  rcases internVTableMethodShim?_spec hp.2.2.2 hs with ⟨_, _, _, _, _, _, _, _, habfR⟩
                  exact ⟨MonoState.RawSub.trans hp.1 (internVTableMethodShim?_rawSub T bundle _ _ _ _ p.1 r.2 r.1 hs),
                    hsc.to_vtMonotone.below hp.2.1,
                    vtableCacheWfPending_sameVtCaches hsc hp.2.2.1,
                    habfR⟩
                · split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    obtain ⟨r, hd, hstep⟩ := except_bind_ok hstep; cases hstep
                    have hsc := internDropShimForDestruct?_sameVtCaches hd
                    have habfR := internDropShimForDestruct?_assignedByFunSub hp.2.2.2 hd
                    exact ⟨MonoState.RawSub.trans hp.1 (internDropShimForDestruct?_rawSub T bundle _ _ _ p.1 r.2 r.1 hd),
                      hsc.to_vtMonotone.below hp.2.1,
                      vtableCacheWfPending_sameVtCaches hsc hp.2.2.1,
                      habfR⟩
                  · split at hstep
                    · rename_i supFst impIdx superTraitId _
                      split at hstep <;> try (cases hstep; done)
                      rcases synthSuperSlot_step_cases hstep with
                        ⟨sv, ns, hstepEq, hsupCase, _⟩
                      have hp' := ForInStep.yield.inj hstepEq
                      cases hp'
                      have hgetRaw := internSuperVTableGetter?_rawSub sv superTraitId ns
                      have hscGet := internSuperVTableGetter?_sameVtCaches' sv superTraitId ns
                      have hrawResEnd : MonoState.RawSub res.1 stEnd :=
                        MonoState.RawSub.trans (rawSub_with_vtables _ _) hrawEnd
                      have hrawSupEnd : MonoState.RawSub ns stEnd :=
                        MonoState.RawSub.trans hgetRaw (MonoState.RawSub.trans hrestR.1 hrawResEnd)
                      have hmSupRes : VtMonotone ns res.1 :=
                        VtMonotone.trans hscGet.to_vtMonotone hrestR.2
                      rcases hsupCase with ⟨gid, env, hs⟩ | ⟨iid, env, hs⟩ | ⟨sTid, hs⟩
                      · have hrawSup := internVTable?_rawSub T bundle gid env p.1 ns sv fuel' hs
                        have hmSup := (internVTable_and_Synth_vtMonotone T bundle fuel').1 gid env _ _ _ hs
                        have hbSup : VtBelow ns := hmSup.below hp.2.1
                        have hnextSup : ns.nextVTableId ≤ stEnd.nextVTableId :=
                          Nat.le_trans hmSupRes.next_le hnextRes
                        have hvtSup_prog : ∀ nm v, ns.vtables.get nm = some v → prog.vtables.get nm = some v :=
                          fun nm v hg => hres_prog nm v (hmSupRes.vt_sub hbSup hleRes nm v hg)
                        have hcSup := ih.1 (curVtName :: pending) gid env p.1 ns sv hp.2.2.2 hs
                          hrawSupEnd hnextSup hvtSup_prog hpendNext hp.2.1 hp.2.2.1
                        have habfNs := (internVTable_and_Synth_assignedByFunSub T bundle fuel').1 gid env p.1 ns sv hp.2.2.2 hs
                        exact ⟨MonoState.RawSub.trans hp.1 (MonoState.RawSub.trans hrawSup hgetRaw),
                          hscGet.to_vtMonotone.below hcSup.2,
                          vtableCacheWfPending_sameVtCaches hscGet hcSup.1,
                          internSuperVTableGetter?_assignedByFunSub habfNs⟩
                      · have hrawSup := internSynthesizedVTable?_rawSub T bundle iid env p.1 ns sv fuel' hs
                        have hmSup := (internVTable_and_Synth_vtMonotone T bundle fuel').2 iid env _ _ _ hs
                        have hbSup : VtBelow ns := hmSup.below hp.2.1
                        have hnextSup : ns.nextVTableId ≤ stEnd.nextVTableId :=
                          Nat.le_trans hmSupRes.next_le hnextRes
                        have hvtSup_prog : ∀ nm v, ns.vtables.get nm = some v → prog.vtables.get nm = some v :=
                          fun nm v hg => hres_prog nm v (hmSupRes.vt_sub hbSup hleRes nm v hg)
                        have hcSup := ih.2 (curVtName :: pending) iid env p.1 ns sv hp.2.2.2 hs
                          hrawSupEnd hnextSup hvtSup_prog hpendNext hp.2.1 hp.2.2.1
                        have habfNs := (internVTable_and_Synth_assignedByFunSub T bundle fuel').2 iid env p.1 ns sv hp.2.2.2 hs
                        exact ⟨MonoState.RawSub.trans hp.1 (MonoState.RawSub.trans hrawSup hgetRaw),
                          hscGet.to_vtMonotone.below hcSup.2,
                          vtableCacheWfPending_sameVtCaches hscGet hcSup.1,
                          internSuperVTableGetter?_assignedByFunSub habfNs⟩
                      · have hrawSup := internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? p.1 ns sv hs
                        have hmSup := internBuiltinSizedVTable?_vtMonotone hs
                        have hbSup : VtBelow ns := hmSup.below hp.2.1
                        have hvtSup_prog : ∀ nm v, ns.vtables.get nm = some v → prog.vtables.get nm = some v :=
                          fun nm v hg => hres_prog nm v (hmSupRes.vt_sub hbSup hleRes nm v hg)
                        have hcSup := builtinSizedVTable_cache_pres hs hrawSupEnd hembEnd hcohEnd
                          hvtSup_prog hp.2.2.1 hp.2.1 hdrops
                        have habfNs := internBuiltinSizedVTable?_assignedByFunSub hp.2.2.2 hs
                        exact ⟨MonoState.RawSub.trans hp.1 (MonoState.RawSub.trans hrawSup hgetRaw),
                          hscGet.to_vtMonotone.below hcSup.2,
                          vtableCacheWfPending_sameVtCaches hscGet hcSup.1,
                          internSuperVTableGetter?_assignedByFunSub habfNs⟩
                    · cases hstep)
            hfor).1
        have hfresh : stFinal.nextVTableId ≠ st0.nextVTableId := Nat.ne_of_gt hcurLtRes
        have hvts_prog : ∀ vtNm,
            ((∃ k, (k, vtNm) ∈ stFinal.vtableAssigned) ∨
             (∃ k, (k, vtNm) ∈ stFinal.synthVTables) ∨
             (∃ k, (k, vtNm) ∈ stFinal.builtinSizedVTables)) →
            ∃ vt, prog.vtables.get vtNm = some vt := by
          intro vtNm hmem
          rcases hmem with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
          · rcases hinv.2.2.1.2.1 k vtNm hk with hpend | ⟨_, vt, hvt, _⟩
            · exact hpendNext vtNm hpend
            · exact ⟨vt, hvt⟩
          · rcases hinv.2.2.1.2.2 k.1 k.2 vtNm hk with hpend | ⟨_, vt, hvt, _⟩
            · exact hpendNext vtNm hpend
            · exact ⟨vt, hvt⟩
          · rcases hinv.2.2.1.1 k.1 k.2.1 k.2.2 vtNm hk with hpend | ⟨vt, hvt, _⟩
            · exact hpendNext vtNm hpend
            · exact ⟨vt, hvt⟩
        have hinst := (internVTable_and_Synth_fresh_core T bundle prog (fuel' + 1)).2
          implId vtEnv st0 stFinal curVtName vt0 habf0 hint hfresh hvt1_prog hvtCurProg
        rcases synthesizedVTableInst_contentOk hinst hrawEnd hembEnd hcohEnd hassigned hshims hdrops hsupers hvts_prog with
          ⟨rSelf', hok'⟩
        refine ⟨⟨?_, ?_, ?_⟩, hbelow1⟩
        · intro tid' pi' dRef' nm' hmem
          rcases (hinv.2.2.1.1 tid' pi' dRef' nm' hmem) with hpend | hokPrev
          · rcases List.mem_cons.mp hpend with rfl | htail
            · exfalso
              rcases hmCur.builtin_range ((tid', pi', dRef')) curVtName hmem with hC | ⟨id, hid0, hid1, heq⟩
              · rcases hbelow0.2.1 _ _ hC with ⟨id, hid, heq⟩
                exact absurd (mkName_inj (Nat.lt_of_lt_of_le (Nat.lt_trans hid hcurLtRes) hleRes)
                  (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq.symm)) (Nat.ne_of_lt hid)
              · exact absurd (mkName_inj (Nat.lt_of_lt_of_le hid1 hleRes)
                  (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq.symm)) (Nat.ne_of_gt hid0)
            · exact Or.inl htail
          · exact Or.inr hokPrev
        · intro k nm' hmem
          rcases (hinv.2.2.1.2.1 k nm' hmem) with hpend | hokPrev
          · rcases List.mem_cons.mp hpend with rfl | htail
            · exfalso
              rcases hmCur.vtAssigned_range k curVtName hmem with hC | ⟨id, hid0, hid1, heq⟩
              · rcases hbelow0.2.2.1 _ _ hC with ⟨id, hid, heq⟩
                exact absurd (mkName_inj (Nat.lt_of_lt_of_le (Nat.lt_trans hid hcurLtRes) hleRes)
                  (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq.symm)) (Nat.ne_of_lt hid)
              · exact absurd (mkName_inj (Nat.lt_of_lt_of_le hid1 hleRes)
                  (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq.symm)) (Nat.ne_of_gt hid0)
            · exact Or.inl htail
          · exact Or.inr hokPrev
        · intro iid' env' nm' hmem
          rcases (hinv.2.2.1.2.2 iid' env' nm' hmem) with hpend | hokPrev
          · rcases List.mem_cons.mp hpend with rfl | htail
            · have hcurK : (iid', env') = (implId, vtEnv) := by
                rcases hmCur.synth_range (iid', env') curVtName hmem with hC | ⟨id, hid0, hid1, heq⟩
                · rcases List.mem_cons.mp hC with hhead | htail0
                  · exact (Prod.mk.inj hhead).1
                  · exfalso
                    rcases hbelow0.2.2.2 _ _ htail0 with ⟨id, hid, heq⟩
                    exact absurd (mkName_inj (Nat.lt_of_lt_of_le (Nat.lt_trans hid hcurLtRes) hleRes)
                      (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq.symm)) (Nat.ne_of_lt hid)
                · exfalso
                  exact absurd (mkName_inj (Nat.lt_of_lt_of_le hid1 hleRes)
                    (Nat.lt_of_lt_of_le hcurLtRes hleRes) (VTableName.mk.inj heq.symm)) (Nat.ne_of_gt hid0)
              rcases Prod.mk.inj hcurK with ⟨rfl, rfl⟩
              exact Or.inr ⟨rSelf', vt0, hvtCurProg, hok'⟩
            · exact Or.inl htail
          · exact Or.inr hokPrev

/-- Combined cache-hit and cache-miss content soundness for `internVTable?`: yields key-indexed
    `DeclaredVTableOk` (linked into `tbl.vtOfKey` and `prog.vtables`) and preserves
    `VTableCacheWf` and `VtBelow`. -/
theorem internVTable?_contentOk {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {globalId : Nat} {vtEnv : MonoEnv}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable} {fuel : Nat}
    (habf0 : AssignedByFunSub st0)
    (hint : internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hcoh1 : MonoState.CachesCoherent T bundle st1)
    (hle : st1.nextVTableId ≤ UInt32.size)
    (hvt : prog.vtables.get vtName = some vt)
    (hcache : VTableCacheWf T bundle prog tbl st0)
    (hbelow : VtBelow st0)
    (hassigned : ∀ k nm, (k, nm) ∈ st1.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hshims : ∀ k nm, (k, nm) ∈ st1.vtableMethodShims → ∃ fn, prog.functions.get nm = some fn)
    (hdrops : ∀ k nm, (k, nm) ∈ st1.dropShims → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog st1) :
    ∃ (env' : MonoEnv) (rSelf : ResolvedTy),
      env' == vtEnv ∧
      tbl.vtOfKey { globalId := globalId, env := vtEnv } = some vtName ∧
      DeclaredVTableOk T bundle prog tbl globalId env' rSelf vt ∧
      VTableCacheWf T bundle prog tbl st1 ∧ VtBelow st1 := by
  have ⟨hcache1, hbelow1⟩ :=
    (internVTable_and_Synth_cache_pres T bundle prog tbl fuel st1 hemb hcoh1 hle
      hassigned hshims hdrops hsupers).1
      [] globalId vtEnv st0 st1 vtName habf0 hint (MonoState.RawSub.refl st1)
      (Nat.le_refl _) hemb.vtables_sub (fun _ h => by cases h) hbelow hcache
  rcases (internVTable_and_Synth_mem_cache T bundle fuel).1 globalId vtEnv st0 st1 vtName hint with
    ⟨env', henv', hmem⟩
  have htblVt := vtAssigned_mem_to_tbl hemb hcoh1 (MonoState.RawSub.refl st1) hmem henv'
  rcases (hcache1.2.1 { globalId, env := env' } vtName hmem).resolve_left (by simp) with
    ⟨rSelf, vt', hvt', hok⟩
  rw [hvt] at hvt'; cases hvt'
  exact ⟨env', rSelf, henv', htblVt, hok, hcache1, hbelow1⟩

/-- Combined cache-hit and cache-miss content soundness for `internSynthesizedVTable?`: yields
    key-indexed `SynthesizedVTableOk` (linked into `tbl.synthVtOf` and `prog.vtables`) and
    preserves `VTableCacheWf` and `VtBelow`. -/
theorem internSynthesizedVTable?_contentOk {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {implId : Nat} {vtEnv : MonoEnv}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable} {fuel : Nat}
    (habf0 : AssignedByFunSub st0)
    (hint : internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hcoh1 : MonoState.CachesCoherent T bundle st1)
    (hle : st1.nextVTableId ≤ UInt32.size)
    (hvt : prog.vtables.get vtName = some vt)
    (hcache : VTableCacheWf T bundle prog tbl st0)
    (hbelow : VtBelow st0)
    (hassigned : ∀ k nm, (k, nm) ∈ st1.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hshims : ∀ k nm, (k, nm) ∈ st1.vtableMethodShims → ∃ fn, prog.functions.get nm = some fn)
    (hdrops : ∀ k nm, (k, nm) ∈ st1.dropShims → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog st1) :
    ∃ (env' : MonoEnv) (rSelf : ResolvedTy),
      env' == vtEnv ∧
      tbl.synthVtOf implId vtEnv = some vtName ∧
      SynthesizedVTableOk T bundle prog tbl implId env' rSelf vt ∧
      VTableCacheWf T bundle prog tbl st1 ∧ VtBelow st1 := by
  have ⟨hcache1, hbelow1⟩ :=
    (internVTable_and_Synth_cache_pres T bundle prog tbl fuel st1 hemb hcoh1 hle
      hassigned hshims hdrops hsupers).2
      [] implId vtEnv st0 st1 vtName habf0 hint (MonoState.RawSub.refl st1)
      (Nat.le_refl _) hemb.vtables_sub (fun _ h => by cases h) hbelow hcache
  rcases (internVTable_and_Synth_mem_cache T bundle fuel).2 implId vtEnv st0 st1 vtName hint with
    ⟨env', henv', hmem⟩
  have htblVt := synthVt_mem_to_tbl hemb hcoh1 (MonoState.RawSub.refl st1) hmem henv'
  rcases (hcache1.2.2 implId env' vtName hmem).resolve_left (by simp) with
    ⟨rSelf, vt', hvt', hok⟩
  rw [hvt] at hvt'; cases hvt'
  exact ⟨env', rSelf, henv', htblVt, hok, hcache1, hbelow1⟩

/-- Non-vacuity witness: a concrete empty `MonoState` satisfies `MonoState.CachesCoherent`,
    `AssignedByFunSub`, `VtBelow`, `VTableCacheWf`, `SuperGetterCacheWf`, `MonoTables.Embedded`
    into `MonoTables.ofState`, and `VTableTableWf` unconditionally for any `T`, `bundle`, `prog`, `tbl`. -/
theorem emptyMonoState_vtable_invariants (T : Type) [Target T] (bundle : PolyBundle)
    (prog : Program) (tbl : MonoTables) :
    let st0 : MonoState := { worklist := [], assigned := [], functions := SpecMap.empty, nextFnId := 0 }
    MonoState.CachesCoherent T bundle st0 ∧
    AssignedByFunSub st0 ∧
    VtBelow st0 ∧
    VTableCacheWf T bundle prog tbl st0 ∧
    SuperGetterCacheWf prog st0 ∧
    MonoTables.Embedded st0 prog (MonoTables.ofState st0 []) ∧
    VTableTableWf T bundle prog (MonoTables.ofState st0 []) := by
  intro st0
  have hcoh : MonoState.CachesCoherent T bundle st0 := {
    assignedByFun_sub := fun fid p hp => by simp [st0] at hp
    assignedByFun_compl := fun p hp => by cases hp
    assigned_beq_pw := List.Pairwise.nil
    vtAssigned_beq_pw := List.Pairwise.nil
    synthVt_beq_pw := List.Pairwise.nil
    builtinVt_beq_pw := List.Pairwise.nil
    dropShims_beq_pw := List.Pairwise.nil
    vtableMethodShims_nodup := List.nodup_nil
    superGetters_nodup := List.nodup_nil
    dynTramp_nodup := List.nodup_nil
    builtinCopyClones_beq_pw := List.Pairwise.nil
    staticGetters_nodup := List.nodup_nil
    staticInitAddrs_nodup := List.nodup_nil
    constInitCaches_beq_pw := List.Pairwise.nil
    staticInitData_nodup := List.nodup_nil
    promoted_ids := fun _ hp => by cases hp
    promoted_nodup := List.nodup_nil
    staticInitLock_prom := fun _ h => by cases h
    staticInitData_prom := fun _ _ _ h => by cases h
    constInitCaches_prom := fun _ _ _ _ h => by cases h
    promoted_cache_disj := by simp [st0]
  }
  have habf := AssignedByFunSub.of_cachesCoherent hcoh
  have hbelow := VtBelow.of_empty st0 rfl rfl rfl rfl
  have hcache := VTableCacheWf.of_empty T bundle prog tbl st0 rfl rfl rfl
  have hsuper := SuperGetterCacheWf.of_empty prog st0 rfl
  have hemb : MonoTables.Embedded st0 prog (MonoTables.ofState st0 []) := {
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
    used_globals_sub := fun _ h => by cases h
    promoted_sub := fun _ _ h => by cases h
    funs_sub := fun _ _ h => by cases h
    vtables_sub := fun _ _ h => by cases h
  }
  have htbl := VTableTableWf.of_ofState (prog := prog)
    (VTableCacheWf.of_empty T bundle prog (MonoTables.ofState st0 []) st0 rfl rfl rfl)
  exact ⟨hcoh, habf, hbelow, hcache, hsuper, hemb, htbl⟩

/-- Non-vacuity wiring corollary instantiating `internVTable?_contentOk` directly from an initial
    state satisfying `MonoState.CachesCoherent` and empty vtable caches (`VTableCacheWf.of_empty`,
    `VtBelow.of_empty`, `AssignedByFunSub.of_cachesCoherent`). -/
theorem internVTable?_contentOk_from_empty {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {globalId : Nat} {vtEnv : MonoEnv}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable} {fuel : Nat}
    (hcoh0 : MonoState.CachesCoherent T bundle st0)
    (hvt0 : st0.vtables = SpecMap.empty)
    (hb0 : st0.builtinSizedVTables = [])
    (hva0 : st0.vtableAssigned = [])
    (hs0 : st0.synthVTables = [])
    (hint : internVTable? T bundle globalId vtEnv st0 fuel = .ok (vtName, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hcoh1 : MonoState.CachesCoherent T bundle st1)
    (hle : st1.nextVTableId ≤ UInt32.size)
    (hvt : prog.vtables.get vtName = some vt)
    (hassigned : ∀ k nm, (k, nm) ∈ st1.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hshims : ∀ k nm, (k, nm) ∈ st1.vtableMethodShims → ∃ fn, prog.functions.get nm = some fn)
    (hdrops : ∀ k nm, (k, nm) ∈ st1.dropShims → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog st1) :
    ∃ (env' : MonoEnv) (rSelf : ResolvedTy),
      env' == vtEnv ∧
      tbl.vtOfKey { globalId := globalId, env := vtEnv } = some vtName ∧
      DeclaredVTableOk T bundle prog tbl globalId env' rSelf vt ∧
      VTableCacheWf T bundle prog tbl st1 ∧ VtBelow st1 :=
  internVTable?_contentOk (AssignedByFunSub.of_cachesCoherent hcoh0) hint hemb hcoh1 hle hvt
    (VTableCacheWf.of_empty T bundle prog tbl st0 hb0 hva0 hs0)
    (VtBelow.of_empty st0 hvt0 hb0 hva0 hs0)
    hassigned hshims hdrops hsupers

/-- Non-vacuity wiring corollary instantiating `internSynthesizedVTable?_contentOk` directly from an
    initial state satisfying `MonoState.CachesCoherent` and empty vtable caches (`VTableCacheWf.of_empty`,
    `VtBelow.of_empty`, `AssignedByFunSub.of_cachesCoherent`). -/
theorem internSynthesizedVTable?_contentOk_from_empty {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    {implId : Nat} {vtEnv : MonoEnv}
    {st0 st1 : MonoState} {vtName : VTableName} {vt : VTable} {fuel : Nat}
    (hcoh0 : MonoState.CachesCoherent T bundle st0)
    (hvt0 : st0.vtables = SpecMap.empty)
    (hb0 : st0.builtinSizedVTables = [])
    (hva0 : st0.vtableAssigned = [])
    (hs0 : st0.synthVTables = [])
    (hint : internSynthesizedVTable? T bundle implId vtEnv st0 fuel = .ok (vtName, st1))
    (hemb : MonoTables.Embedded st1 prog tbl)
    (hcoh1 : MonoState.CachesCoherent T bundle st1)
    (hle : st1.nextVTableId ≤ UInt32.size)
    (hvt : prog.vtables.get vtName = some vt)
    (hassigned : ∀ k nm, (k, nm) ∈ st1.assigned → ∃ fn, prog.functions.get nm = some fn)
    (hshims : ∀ k nm, (k, nm) ∈ st1.vtableMethodShims → ∃ fn, prog.functions.get nm = some fn)
    (hdrops : ∀ k nm, (k, nm) ∈ st1.dropShims → ∃ fn, prog.functions.get nm = some fn)
    (hsupers : SuperGetterCacheWf prog st1) :
    ∃ (env' : MonoEnv) (rSelf : ResolvedTy),
      env' == vtEnv ∧
      tbl.synthVtOf implId vtEnv = some vtName ∧
      SynthesizedVTableOk T bundle prog tbl implId env' rSelf vt ∧
      VTableCacheWf T bundle prog tbl st1 ∧ VtBelow st1 :=
  internSynthesizedVTable?_contentOk (AssignedByFunSub.of_cachesCoherent hcoh0) hint hemb hcoh1 hle hvt
    (VTableCacheWf.of_empty T bundle prog tbl st0 hb0 hva0 hs0)
    (VtBelow.of_empty st0 hvt0 hb0 hva0 hs0)
    hassigned hshims hdrops hsupers

end VTableContentSection

end LLBC.Poly
