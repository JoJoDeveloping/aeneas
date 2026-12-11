import Proofs.LLBC.Poly.MonoSound

/-!
# Cycle-Stub Freedom and Canonical `dyn`-Key `BEq` Equality for `resolvePoly?`

Compact companion module importing only `LLBC.Poly.MonoSound` (avoiding the ~9.8k-line
`LLBC.Poly.ResolvePolyWf`). Proves:
- `EnvNoCycleStubs.empty`
- `resolvePoly?_noCycleStubs`
- `resolveTraitRef?_noCycleStubs`
- Canonical `dynAssocArgKeys` / `dynAssocValKeys` and `rawUnpin?` / `rawUnsafeUnpin?`
  predicates (`DynAssocValDynKeysNorm`, `ResolvedTyDynKeysNorm`, `TraitRefDynKeysNorm`,
  `EnvDynKeysNorm` in `LLBC/Poly/MonoSound.lean`), preserved unconditionally by
  `resolvePoly?` and `resolveTraitRef?`
- `monoEnv_eq_of_beq_noCycleStubs_norm`: under `EnvNoCycleStubs` and `EnvDynKeysNorm`,
  `(env1 == env2) = true` implies propositional equality `env1 = env2`, giving immediate
  `resolvePolyTy?_eq_of_beq_noCycleStubs_norm`.
-/

namespace LLBC.Poly

open MiniRust (IntType PointerMetaKind TraitName Ty Target)
open MiniRust.Poly

/-! ## Section 1: Private List / `Except` / Oracle Helpers -/

private theorem except_bind_ok {α β : Type} {e : Except String α} {k : α → Except String β} {b : β}
    (h : (e >>= k) = .ok b) : ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ite_ok_mem {α : Type} {c : Bool} {a b r : α}
    (h : (if c = true then (pure a : Except String α) else pure b) = .ok r) :
    r = a ∨ r = b := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact Or.inr h.symm
  · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm

private theorem findSome?_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (b : β), xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], _, h => by cases h
  | x :: xs, b, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some v =>
      rw [hx] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨x, List.Mem.head _, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := findSome?_mem f xs b h
      exact ⟨y, List.Mem.tail _ hy, hfy⟩

private theorem forIn_list_append_all {α β : Type} (xs : List α) (f : α → Except String β)
    (P : β → Prop) (hf : ∀ x ∈ xs, ∀ b, f x = .ok b → P b) :
    ∀ acc : List β, (∀ y ∈ acc, P y) → ∀ res,
      (forIn xs acc (fun x a => do let r ← f x; pure (ForInStep.yield (a ++ [r]))) : Except String _) = .ok res →
      ∀ y ∈ res, P y := by
  induction xs with
  | nil =>
    intro acc hacc res hfor
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hacc
  | cons hd tl ih =>
    intro acc hacc res hfor
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    cases hr : f hd with
    | error err => rw [hr] at hfor; cases hfor
    | ok r =>
      rw [hr] at hfor; dsimp only [pure, Except.pure] at hfor
      refine ih (fun x hx => hf x (List.Mem.tail _ hx)) (acc ++ [r]) (fun y hy => ?_) res hfor
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact hacc y hy
      · simp only [hy]; exact hf hd (List.Mem.head _) r hr

private theorem forIn_list_append_zipIdx_step {α β : Type} (xs : List (α × Nat))
    (step : α × Nat → List β → Except String (ForInStep (List β))) (P : β → Prop)
    (hstep : ∀ p acc st, p ∈ xs → step p acc = .ok st →
      ∃ r, P r ∧ st = ForInStep.yield (acc ++ [r])) :
    ∀ acc : List β, (∀ y ∈ acc, P y) → ∀ res,
      (forIn xs acc step : Except String _) = .ok res →
      ∀ y ∈ res, P y := by
  induction xs with
  | nil =>
    intro acc hacc res hfor
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hacc
  | cons hd tl ih =>
    intro acc hacc res hfor
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    cases hs : step hd acc with
    | error err => rw [hs] at hfor; cases hfor
    | ok st =>
      rw [hs] at hfor
      obtain ⟨r, hr, rfl⟩ := hstep hd acc st (List.Mem.head _) hs
      dsimp only at hfor
      refine ih (fun q acc' st' hq hst => hstep q acc' st' (List.Mem.tail _ hq) hst)
        (acc ++ [r]) (fun y hy => ?_) res hfor
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact hacc y hy
      · simp only [hy]; exact hr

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
        | cons _ _ =>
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
    | none =>
      exact hgrp true _ (fun q hq => hmem_idx q (List.mem_filter.mp hq).1) h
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
  cases hk : lookupDynAssocWithArgsKey? eq entries argKeys valKeys tid aid sp qk with
  | none => rw [hk] at h; cases h
  | some p =>
    rw [hk] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact lookupDynAssocWithArgsKey?_mem hk

private theorem ite_some_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : a = b := by
  cases c <;> simp at h; exact h

private theorem oracle_lookup?_mem {oracle : LayoutOracle} {declId : Nat}
    {mTys : List Ty} {mConsts : List Int} {mPts : List MiniRust.PointeeInfo}
    {rTraits : List ResolvedTraitRef} {mPo : List Bool} {mNt : List ReprCNicheTree}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDaArgKeys : List (List (Option DynTraitArgKey))}
    {mDaValKeys : List (List NominalTyKey)} {mNomKeys : List NominalTyKey}
    {mRawMarkers : List (Option (Bool × Bool))}
    {entry : OracleEntry}
    (h : oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers = some entry) :
    entry ∈ oracle.entries := by
  unfold LayoutOracle.lookup? at h
  cases hf : oracle.entries.find? _ with
  | some e =>
    rw [hf] at h; simp only [Option.some.injEq] at h; subst h
    exact List.mem_of_find?_eq_some hf
  | none =>
    rw [hf] at h; dsimp only at h
    cases hc : oracle.entries.filter _ with
    | nil => rw [hc] at h; cases h
    | cons e rest =>
      rw [hc] at h
      have hmem : e ∈ e :: rest := List.Mem.head _
      rw [← hc] at hmem
      have hmem' : e ∈ oracle.entries := (List.mem_filter.mp hmem).1
      have heq := ite_some_eq_some h
      subst heq; exact hmem'

private theorem scalarResolved_eq_ok (T : Type) [Target T] (ty : Ty) (inh : Bool) {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy) = .ok r) :
    ∃ layout, ty.layout? T = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, pure, Except.pure, Except.ok.injEq] at hr; exact ⟨lay, rfl, hr.symm⟩

private theorem forIn_list_append_pair_rel {α β γ : Type} (xs : List α)
    (f : α → Except String (β × γ)) (R : β → γ → Prop)
    (hf : ∀ x ∈ xs, ∀ b c, f x = .ok (b, c) → R b c) :
    ∀ (acc1 : List β) (acc2 : List γ),
      acc2.length = acc1.length →
      (∀ p ∈ acc1.zip acc2, R p.1 p.2) →
      ∀ res1 res2,
        (forIn xs (acc1, acc2) (fun x a => do
          let (b, c) ← f x
          pure (ForInStep.yield (a.1 ++ [b], a.2 ++ [c]))) : Except String _) = .ok (res1, res2) →
        res2.length = res1.length ∧ (∀ p ∈ res1.zip res2, R p.1 p.2) := by
  induction xs with
  | nil =>
    intro acc1 acc2 hlen hzip res1 res2 hfor
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
    rcases hfor with ⟨rfl, rfl⟩
    exact ⟨hlen, hzip⟩
  | cons hd tl ih =>
    intro acc1 acc2 hlen hzip res1 res2 hfor
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    cases hr : f hd with
    | error _ => rw [hr] at hfor; cases hfor
    | ok pr =>
      rcases pr with ⟨b, c⟩
      rw [hr] at hfor; dsimp only [pure, Except.pure] at hfor
      refine ih (fun x hx => hf x (List.Mem.tail _ hx)) (acc1 ++ [b]) (acc2 ++ [c])
        (by simp [hlen]) (fun p hp => ?_) res1 res2 hfor
      rw [List.zip_append (by omega)] at hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hzip p hp
      · exact hf hd (List.Mem.head _) b c hr

private theorem mem_left_of_zip_rel {β γ : Type} {xs : List β} {ys : List γ}
    {P : β → Prop} {R : β → γ → Prop}
    (hlen : ys.length = xs.length) (hzip : ∀ p ∈ xs.zip ys, R p.1 p.2)
    (hPR : ∀ b c, R b c → P b) : ∀ b ∈ xs, P b := by
  induction xs generalizing ys with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hzip
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hPR b y hzip.1
      · exact ih hlen hzip.2 b hb

private theorem mem_right_of_zip_rel {β γ : Type} {xs : List β} {ys : List γ}
    {Q : γ → Prop} {R : β → γ → Prop}
    (hlen : ys.length = xs.length) (hzip : ∀ p ∈ xs.zip ys, R p.1 p.2)
    (hQR : ∀ b c, R b c → Q c) : ∀ c ∈ ys, Q c := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro _ h; cases h
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hzip
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hQR x c hzip.1
      · exact ih hlen hzip.2 c hc

private theorem option_forIn_list_inv {α σ : Type} (xs : List α) (init res : σ)
    (step : α → σ → Option (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ x ∈ xs, ∀ s st, Inv s → step x s = some st →
      Inv (match st with | .done s' => s' | .yield s' => s'))
    (hRun : (forIn xs init step : Option σ) = some res) :
    Inv res := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Option.some.injEq] at hRun
    subst hRun; exact hInit
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at hRun
    cases hs : step x init with
    | none => simp [hs] at hRun
    | some st =>
      have h1 := hStep x (List.Mem.head _) init st hInit hs
      simp only [hs, Option.bind_some] at hRun
      cases st with
      | done s' =>
        simp only [pure, Option.some.injEq] at hRun
        subst hRun; exact h1
      | yield s' =>
        exact ih s' h1 (fun y hy => hStep y (List.Mem.tail _ hy)) hRun

private theorem id_forIn_list_inv {α σ : Type} (xs : List α) (init : σ)
    (step : α → σ → Id (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ x ∈ xs, ∀ s, Inv s →
      Inv (Id.run (step x s)).value) :
    Inv (Id.run (forIn (m := Id) xs init step)) := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons x tl ih =>
    simp only [List.forIn_cons, bind]
    have h1 := hStep x (List.Mem.head _) init hInit
    cases hs : step x init with
    | done s' => simpa [hs, pure, Id.run, ForInStep.value] using h1
    | yield s' =>
      have h1' : Inv s' := by simpa [hs, Id.run, ForInStep.value] using h1
      exact ih s' h1' (fun y hy => hStep y (List.Mem.tail _ hy))

private theorem id_forIn_array_inv {α σ : Type} (arr : Array α) (init : σ)
    (step : α → σ → Id (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ x ∈ arr.toList, ∀ s, Inv s →
      Inv (Id.run (step x s)).value) :
    Inv (Id.run (forIn (m := Id) arr init step)) := by
  rw [← Array.forIn_toList]
  exact id_forIn_list_inv arr.toList init step Inv hInit hStep

private theorem id_forIn_range_inv {σ : Type} (range : Std.Legacy.Range) (init : σ)
    (step : Nat → σ → Id (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ i, ∀ s, Inv s →
      Inv (Id.run (step i s)).value) :
    Inv (Id.run (forIn (m := Id) range init step)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact id_forIn_list_inv _ init step Inv hInit (fun i _ s hs => hStep i s hs)

/-! ### `TraitParentWitness` Structural & Canonicality Helpers -/

private theorem traitParentWitnessAll_mono {R1 R2 : ResolvedTraitRef → Prop}
    (h : ∀ tr, R1 tr → R2 tr) :
    ∀ w, TraitParentWitnessAll R1 w → TraitParentWitnessAll R2 w
  | .empty, _ => trivial
  | .mk bp ia, ⟨hbp, hia⟩ =>
    ⟨traitParentBuiltinListAll_mono h bp hbp, traitParentListAll_mono h ia hia⟩
where
  traitParentBuiltinListAll_mono {R1 R2 : ResolvedTraitRef → Prop}
      (h : ∀ tr, R1 tr → R2 tr) :
      ∀ bp, TraitParentBuiltinListAll R1 bp → TraitParentBuiltinListAll R2 bp
    | [], _ => trivial
    | (tr, w) :: rest, ⟨h1, h2, h3⟩ =>
      ⟨h tr h1, traitParentWitnessAll_mono h w h2, traitParentBuiltinListAll_mono h rest h3⟩
  traitParentListAll_mono {R1 R2 : ResolvedTraitRef → Prop}
      (h : ∀ tr, R1 tr → R2 tr) :
      ∀ ws, TraitParentListAll R1 ws → TraitParentListAll R2 ws
    | [], _ => trivial
    | w :: rest, ⟨h1, h2⟩ =>
      ⟨traitParentWitnessAll_mono h w h1, traitParentListAll_mono h rest h2⟩

private theorem traitParentWitnessAll_iff {R1 R2 : ResolvedTraitRef → Prop}
    (h : ∀ tr, R1 tr ↔ R2 tr) (w : TraitParentWitness) :
    TraitParentWitnessAll R1 w ↔ TraitParentWitnessAll R2 w :=
  ⟨traitParentWitnessAll_mono (fun tr => (h tr).mp) w,
   traitParentWitnessAll_mono (fun tr => (h tr).mpr) w⟩

private theorem ofBuiltin_all {R : ResolvedTraitRef → Prop}
    {bp : List (ResolvedTraitRef × TraitParentWitness)}
    (h : ∀ p ∈ bp, R p.1 ∧ TraitParentWitnessAll R p.2) :
    TraitParentWitnessAll R (TraitParentWitness.ofBuiltin bp) := by
  unfold TraitParentWitness.ofBuiltin
  split
  · trivial
  · exact ⟨traitParentBuiltinListAll_iff.mpr h, trivial⟩

private theorem normTraitArgParents_all {R : ResolvedTraitRef → Prop}
    {ws : List TraitParentWitness}
    (h : ∀ w ∈ ws, TraitParentWitnessAll R w) :
    ∀ w ∈ normTraitArgParents ws, TraitParentWitnessAll R w := by
  unfold normTraitArgParents TraitParentWitness.normList
  split
  · intro _ hm; cases hm
  · exact h

private theorem ofImpl_all {R : ResolvedTraitRef → Prop}
    {ws : List TraitParentWitness}
    (h : ∀ w ∈ ws, TraitParentWitnessAll R w) :
    TraitParentWitnessAll R (TraitParentWitness.ofImpl ws) := by
  unfold TraitParentWitness.ofImpl
  dsimp only
  split
  · trivial
  · exact ⟨trivial, traitParentListAll_iff.mpr (normTraitArgParents_all h)⟩

theorem implArgsList_all {R : ResolvedTraitRef → Prop} {w : TraitParentWitness}
    (hw : TraitParentWitnessAll R w) :
    ∀ sub ∈ normTraitArgParents w.implArgsList, TraitParentWitnessAll R sub := by
  apply normTraitArgParents_all
  cases w with
  | empty => intro _ hm; cases hm
  | mk _ ia => exact traitParentListAll_iff.mp hw.2

private theorem builtinParentsList_all {R : ResolvedTraitRef → Prop} {w : TraitParentWitness}
    (hw : TraitParentWitnessAll R w) :
    ∀ p ∈ w.builtinParentsList, R p.1 ∧ TraitParentWitnessAll R p.2 := by
  cases w with
  | empty => intro _ hm; cases hm
  | mk bp _ => exact traitParentBuiltinListAll_iff.mp hw.1

private theorem getD_empty_all {R : ResolvedTraitRef → Prop} {ws : List TraitParentWitness}
    (hws : ∀ w ∈ ws, TraitParentWitnessAll R w) (cid : Nat) :
    TraitParentWitnessAll R (ws.getD cid .empty) := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : ws[cid]? with
  | none => trivial
  | some w => exact hws w (List.mem_of_getElem? hg)

theorem appendTraitArgParents_all {R : ResolvedTraitRef → Prop}
    (n1 : Nat) {ps1 : List TraitParentWitness} (n2 : Nat) {ps2 : List TraitParentWitness}
    (h1 : ∀ w ∈ ps1, TraitParentWitnessAll R w)
    (h2 : ∀ w ∈ ps2, TraitParentWitnessAll R w) :
    ∀ w ∈ appendTraitArgParents n1 ps1 n2 ps2, TraitParentWitnessAll R w := by
  unfold appendTraitArgParents
  split
  · intro _ hm; cases hm
  · apply normTraitArgParents_all
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact getD_empty_all h1 i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact getD_empty_all h2 i

private theorem ofBuiltin_shape (tid : Nat) (assocs : List (Nat × ResolvedTy)) (cc : Bool)
    {bp : List (ResolvedTraitRef × TraitParentWitness)}
    (hbp : ∀ p ∈ bp, TraitWitnessShape p.1 p.2) :
    TraitWitnessShape (.Builtin tid assocs cc) (TraitParentWitness.ofBuiltin bp) := by
  unfold TraitParentWitness.ofBuiltin
  cases he : bp.isEmpty with
  | true => simp only [↓reduceIte]; trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : bp ≠ [] := fun h => by subst h; cases he
    exact Or.inl ⟨hne, rfl, ⟨tid, assocs, cc, rfl⟩, traitWitnessBuiltinListShape_iff.mpr hbp⟩

private theorem normTraitArgParents_canonical {trs : List ResolvedTraitRef}
    {ws : List TraitParentWitness} (hzip : TraitWitnessZipShape trs ws) :
    EnvTraitParentsCanonical trs (normTraitArgParents ws) := by
  rw [envTraitParentsCanonical_iff_zip]
  unfold normTraitArgParents TraitParentWitness.normList
  cases he : TraitParentWitness.listIsEmpty ws with
  | true => simp only [↓reduceIte]; exact Or.inl trivial
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨he, hzip⟩

private theorem ofImpl_shape (implId : Nat) (ts : List ResolvedTy) (cs : List Int)
    {trArgs : List ResolvedTraitRef} {ws : List TraitParentWitness}
    (hzip : TraitWitnessZipShape trArgs ws) :
    TraitWitnessShape (.Impl implId ts cs trArgs) (TraitParentWitness.ofImpl ws) := by
  unfold TraitParentWitness.ofImpl TraitParentWitness.normList
  dsimp only
  cases he : TraitParentWitness.listIsEmpty ws with
  | true => simp only [↓reduceIte]; trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : ws.isEmpty = false := by
      cases ws with
      | nil => cases he
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact Or.inr ⟨rfl, he, implId, ts, cs, trArgs, rfl, hzip⟩

theorem implArgsList_canonical {implId : Nat} {ts : List ResolvedTy} {cs : List Int}
    {implTrs : List ResolvedTraitRef} {baseW : TraitParentWitness}
    (hshape : TraitWitnessShape (.Impl implId ts cs implTrs) baseW) :
    EnvTraitParentsCanonical implTrs (normTraitArgParents baseW.implArgsList) := by
  cases baseW with
  | empty => exact Or.inl rfl
  | mk bp ia =>
    rcases hshape with ⟨_, _, ⟨_, _, _, habs⟩, _⟩ | ⟨_, _, _, _, _, _, heq, hzip⟩
    · cases habs
    · injection heq with _ _ _ htrs
      subst htrs
      exact normTraitArgParents_canonical hzip

private theorem builtinParentsList_shape {tid : Nat} {assocs : List (Nat × ResolvedTy)} {cc : Bool}
    {baseW : TraitParentWitness}
    (hshape : TraitWitnessShape (.Builtin tid assocs cc) baseW) :
    ∀ p ∈ baseW.builtinParentsList, TraitWitnessShape p.1 p.2 := by
  cases baseW with
  | empty => intro _ hm; cases hm
  | mk bp ia =>
    rcases hshape with ⟨_, _, _, hbp⟩ | ⟨_, _, _, _, _, _, habs, _⟩
    · exact traitWitnessBuiltinListShape_iff.mp hbp
    · cases habs

private theorem getD_empty_shape {trs : List ResolvedTraitRef} {ws : List TraitParentWitness}
    (hcan : EnvTraitParentsCanonical trs ws) {cid : Nat} {tr : ResolvedTraitRef}
    (hget : trs[cid]? = some tr) :
    TraitWitnessShape tr (ws.getD cid .empty) := by
  rcases hcan with rfl | ⟨_, hlen, hzip⟩
  · rw [List.getD_eq_getElem?_getD]; simp [TraitWitnessShape]
  · have hlt : cid < trs.length := (List.getElem?_eq_some_iff.mp hget).1
    have hltW : cid < ws.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW, Option.getD_some]
    have htrEq : trs[cid] = tr := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
    have hmemZip : (trs[cid], ws[cid]) ∈ trs.zip ws := by
      rw [List.mem_iff_getElem]
      exact ⟨cid, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hlt, hltW⟩, List.getElem_zip⟩
    simpa [htrEq] using hzip (trs[cid], ws[cid]) hmemZip

private theorem traitWitnessZipShape_append :
    ∀ {trs1 trs2 : List ResolvedTraitRef} {ws1 ws2 : List TraitParentWitness},
      TraitWitnessZipShape trs1 ws1 →
      TraitWitnessZipShape trs2 ws2 →
      TraitWitnessZipShape (trs1 ++ trs2) (ws1 ++ ws2)
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => by cases h1
  | _ :: _, _, [], _, h1, _ => by cases h1
  | _ :: _, _, _ :: _, _, ⟨hhd, htl⟩, h2 => ⟨hhd, traitWitnessZipShape_append htl h2⟩

private theorem padTraitWitness_zipShape_of_zip {trs : List ResolvedTraitRef}
    {ws : List TraitParentWitness} (hzip : TraitWitnessZipShape trs ws) :
    TraitWitnessZipShape trs ((List.range trs.length).map (ws.getD · .empty)) := by
  rw [traitWitnessZipShape_iff] at hzip ⊢
  refine ⟨by simp, ?_⟩
  intro p hp
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self] at hi
  rw [← heq, List.getElem_zip]
  simp only [List.getElem_map, List.getElem_range]
  have hltW : i < ws.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW, Option.getD_some]
  have hmemZip : (trs[i], ws[i]) ∈ trs.zip ws := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hi, hltW⟩, List.getElem_zip⟩
  exact hzip.2 (trs[i], ws[i]) hmemZip

private theorem padTraitWitness_zipShape (trs : List ResolvedTraitRef)
    {ws : List TraitParentWitness} (hcan : EnvTraitParentsCanonical trs ws) :
    TraitWitnessZipShape trs ((List.range trs.length).map (ws.getD · .empty)) := by
  rw [envTraitParentsCanonical_iff_zip] at hcan
  rcases hcan with rfl | ⟨_, hzip⟩
  · rw [traitWitnessZipShape_iff]
    refine ⟨by simp, ?_⟩
    intro p hp
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
    rw [← heq, List.getElem_zip]
    simp [List.getD_eq_getElem?_getD, TraitWitnessShape]
  · exact padTraitWitness_zipShape_of_zip hzip

theorem appendTraitArgParents_canonical {trs1 trs2 : List ResolvedTraitRef}
    {ps1 ps2 : List TraitParentWitness}
    (h1 : EnvTraitParentsCanonical trs1 ps1)
    (h2 : TraitWitnessZipShape trs2 ps2) :
    EnvTraitParentsCanonical (trs1 ++ trs2)
      (appendTraitArgParents trs1.length ps1 trs2.length ps2) := by
  unfold appendTraitArgParents
  split
  · exact Or.inl rfl
  · exact normTraitArgParents_canonical
      (traitWitnessZipShape_append (padTraitWitness_zipShape trs1 h1)
        (padTraitWitness_zipShape_of_zip h2))

theorem appendTraitArgParents_canonical' {trs1 trs2 : List ResolvedTraitRef}
    {ps1 ps2 : List TraitParentWitness}
    (h1 : EnvTraitParentsCanonical trs1 ps1)
    (h2 : EnvTraitParentsCanonical trs2 ps2) :
    EnvTraitParentsCanonical (trs1 ++ trs2)
      (appendTraitArgParents trs1.length ps1 trs2.length ps2) := by
  unfold appendTraitArgParents
  split
  · exact Or.inl rfl
  · exact normTraitArgParents_canonical
      (traitWitnessZipShape_append (padTraitWitness_zipShape trs1 h1)
        (padTraitWitness_zipShape trs2 h2))

theorem resolveTraitRefWithParents?_shape (T : Type) [Target T] (bundle : PolyBundle) :
    ∀ (fuel : Nat) (env : MonoEnv) (id : TraitRefId) (tr : ResolvedTraitRef) (w : TraitParentWitness),
      EnvTraitParentsCanonical env.traitArgs env.traitArgParents →
      resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w) →
      TraitWitnessShape tr w
  | 0, _, _, _, _, _, h => by
    simp [resolveTraitRefWithParents?, throw, throwThe, MonadExceptOf.throw] at h
  | fuel' + 1, env, id, tr, w, hcan, h => by
    have ih := resolveTraitRefWithParents?_shape T bundle fuel'
    unfold resolveTraitRefWithParents? at h
    obtain ⟨trDef, _, hdef⟩ := except_bind_ok h
    cases trDef with
    | Clause depth cid _ =>
      dsimp only at hdef
      split at hdef
      · simp [throw, throwThe, MonadExceptOf.throw] at hdef
      · cases hget : env.traitArgs[cid]? with
        | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hdef
        | some tr0 =>
          simp only [hget, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdef
          rcases hdef with ⟨rfl, rfl⟩
          exact getD_empty_shape hcan hget
    | BuiltinOrAuto tid isNoop parents assocTypes pointeeSelfTy? isCopyClone =>
      dsimp only at hdef
      cases isNoop with
      | true =>
        simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdef
        rcases hdef with ⟨rfl, rfl⟩; trivial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdef
        have hjp : ∀ (a : List (Nat × ResolvedTy)) (rp : List (ResolvedTraitRef × TraitParentWitness)),
            (pure (ResolvedTraitRef.Builtin tid a isCopyClone, TraitParentWitness.ofBuiltin rp) : Except String _) = .ok (tr, w) →
            (∀ p ∈ rp, TraitWitnessShape p.1 p.2) → TraitWitnessShape tr w := by
          intro a rp hpeq hrp
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpeq
          rcases hpeq with ⟨rfl, rfl⟩
          exact ofBuiltin_shape tid a isCopyClone hrp
        have hrp : ∀ p ∈ (match parents.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
            | .ok ps => ps | .error _ => []), TraitWitnessShape p.1 p.2 := by
          have hmapM : ∀ (xs : List TraitRefId) (ys : List (ResolvedTraitRef × TraitParentWitness)),
              xs.mapM (resolveTraitRefWithParents? T bundle env · fuel') = .ok ys →
              ∀ q ∈ ys, TraitWitnessShape q.1 q.2 := by
            intro xs
            induction xs with
            | nil =>
              intro ys hm _ hq
              simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
              subst hm; cases hq
            | cons x tl ihL =>
              intro ys hm q hq
              simp only [List.mapM_cons, bind, Except.bind] at hm
              cases hx : resolveTraitRefWithParents? T bundle env x fuel' with
              | error _ => rw [hx] at hm; cases hm
              | ok px =>
                rw [hx] at hm; dsimp only at hm
                cases htl : tl.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
                | error _ => rw [htl] at hm; cases hm
                | ok ptl =>
                  rw [htl] at hm
                  simp only [pure, Except.pure, Except.ok.injEq] at hm
                  subst hm
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact ih env x q.1 q.2 hcan hx
                  · exact ihL ptl htl q hq
          cases hmp : parents.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
          | error _ => intro _ hm; cases hm
          | ok ps => exact hmapM parents ps hmp
        cases hps : pointeeSelfTy? with
        | none =>
          rw [hps] at hdef
          exact hjp _ _ hdef hrp
        | some selfPolyTy =>
          rw [hps] at hdef; dsimp only at hdef
          split at hdef
          · split at hdef
            · split at hdef
              · split at hdef
                · split at hdef <;> exact hjp _ _ hdef hrp
                · exact hjp _ _ hdef hrp
              · exact hjp _ _ hdef hrp
            · split at hdef
              · split at hdef <;> exact hjp _ _ hdef hrp
              · exact hjp _ _ hdef hrp
          · exact hjp _ _ hdef hrp
    | ParentClause baseId cid _ _ _ =>
      dsimp only at hdef
      obtain ⟨⟨baseTr, baseW⟩, hbase, hrest⟩ := except_bind_ok hdef
      have hbaseShape := ih env baseId baseTr baseW hcan hbase
      cases baseTr with
      | Impl implId implTys implConsts implTrs =>
        dsimp only at hrest
        obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
        split at hrest1
        · exact ih _ _ tr w (implArgsList_canonical hbaseShape) hrest1
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
      | Builtin bTid bAssocs bCc =>
        dsimp only at hrest
        obtain ⟨trDef0, _, hrest0⟩ := except_bind_ok hrest
        have hfb : (match baseW.builtinParentsList[cid]? with
            | some pw => (pure pw : Except String _)
            | none => do
              let r ← resolveTraitRef? T bundle env id fuel'
              pure (r, .empty)) = .ok (tr, w) → TraitWitnessShape tr w := by
          intro hf
          cases hbp : baseW.builtinParentsList[cid]? with
          | some pw =>
            rw [hbp] at hf
            simp only [pure, Except.pure, Except.ok.injEq] at hf
            subst hf
            exact builtinParentsList_shape hbaseShape (tr, w) (List.mem_of_getElem? hbp)
          | none =>
            rw [hbp] at hf
            obtain ⟨_, _, hret⟩ := except_bind_ok hf
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
            rcases hret with ⟨_, rfl⟩; trivial
        cases trDef0 with
        | BuiltinOrAuto _ _ parents _ _ _ =>
          dsimp only at hrest0
          cases hp : parents[cid]? with
          | some parentId =>
            simp only [hp, pure, Except.pure, bind, Except.bind] at hrest0
            exact ih env parentId tr w hcan hrest0
          | none =>
            simp only [hp, pure, Except.pure, bind, Except.bind] at hrest0
            exact hfb hrest0
        | _ =>
          dsimp only [pure, Except.pure, bind, Except.bind] at hrest0
          exact hfb hrest0
      | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ | Dyn _ _ _ _ _ _ _ _ _ =>
        dsimp only at hrest
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨_, rfl⟩; trivial
    | ItemClause baseId assocId cid _ extraTys extraConsts extraTrs _ _ =>
      dsimp only at hdef
      obtain ⟨⟨baseTr, baseW⟩, hbase, hrest⟩ := except_bind_ok hdef
      have hbaseShape := ih env baseId baseTr baseW hcan hbase
      cases baseTr with
      | Impl implId implTys implConsts implTrs =>
        dsimp only at hrest
        obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
        obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
        obtain ⟨⟨rExtraTrs, rExtraParents⟩, h3, hrest4⟩ := except_bind_ok hrest3
        obtain ⟨hlenE, hzipE⟩ := forIn_list_append_pair_rel extraTrs
          (resolveTraitRefWithParents? T bundle env · fuel') TraitWitnessShape
          (fun x _ b c hbc => ih env x b c hcan hbc) [] [] rfl (fun _ hm => by cases hm)
          rExtraTrs rExtraParents h3
        split at hrest4
        · split at hrest4
          · exact ih _ _ tr w
              (appendTraitArgParents_canonical (implArgsList_canonical hbaseShape)
                (traitWitnessZipShape_iff.mpr ⟨hlenE, hzipE⟩))
              hrest4
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
      | Builtin _ _ _ | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ | Dyn _ _ _ _ _ _ _ _ _ =>
        dsimp only at hrest
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨_, rfl⟩; trivial
    | TraitImpl implId _ tArgs cArgs trArgs =>
      dsimp only at hdef
      obtain ⟨rTys, _, hrest1⟩ := except_bind_ok hdef
      obtain ⟨mConsts, _, hrest2⟩ := except_bind_ok hrest1
      obtain ⟨⟨mTrs, mTrWitnesses⟩, h3, hret⟩ := except_bind_ok hrest2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl⟩
      obtain ⟨hlenM, hzipM⟩ := forIn_list_append_pair_rel trArgs
        (resolveTraitRefWithParents? T bundle env · fuel') TraitWitnessShape
        (fun x _ b c hbc => ih env x b c hcan hbc) [] [] rfl (fun _ hm => by cases hm)
        mTrs mTrWitnesses h3
      exact ofImpl_shape implId rTys mConsts (traitWitnessZipShape_iff.mpr ⟨hlenM, hzipM⟩)
    | Unsupported _ =>
      dsimp only at hdef; simp [throw, throwThe, MonadExceptOf.throw] at hdef
    | SelfId _ | Dyn _ _ _ =>
      dsimp only at hdef
      obtain ⟨_, _, hret⟩ := except_bind_ok hdef
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨_, rfl⟩; trivial

theorem resolveTraitRefsWithParents?_canonical (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hcan : EnvTraitParentsCanonical env.traitArgs env.traitArgParents)
    (ids : List TraitRefId) (fuel : Nat)
    (rTrs : List ResolvedTraitRef) (rParents : List TraitParentWitness)
    (h : resolveTraitRefsWithParents? T bundle env ids fuel = .ok (rTrs, rParents)) :
    EnvTraitParentsCanonical rTrs rParents := by
  unfold resolveTraitRefsWithParents? at h
  obtain ⟨pairs, hmap, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  have hpairs : ∀ (xs : List TraitRefId) (ys : List (ResolvedTraitRef × TraitParentWitness)),
      xs.mapM (resolveTraitRefWithParents? T bundle env · fuel) = .ok ys →
      ∀ q ∈ ys, TraitWitnessShape q.1 q.2 := by
    intro xs
    induction xs with
    | nil =>
      intro ys hm _ hq
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
      subst hm; cases hq
    | cons x tl ih =>
      intro ys hm q hq
      simp only [List.mapM_cons, bind, Except.bind] at hm
      cases hx : resolveTraitRefWithParents? T bundle env x fuel with
      | error _ => rw [hx] at hm; cases hm
      | ok px =>
        rw [hx] at hm; dsimp only at hm
        cases htl : tl.mapM (resolveTraitRefWithParents? T bundle env · fuel) with
        | error _ => rw [htl] at hm; cases hm
        | ok ptl =>
          rw [htl] at hm
          simp only [pure, Except.pure, Except.ok.injEq] at hm
          subst hm
          rcases List.mem_cons.mp hq with rfl | hq
          · exact resolveTraitRefWithParents?_shape T bundle fuel env x q.1 q.2 hcan hx
          · exact ih ptl htl q hq
  have hpairs' := hpairs ids pairs hmap
  rcases hret with ⟨rfl, rfl⟩
  apply normTraitArgParents_canonical
  have hzipPairs : ∀ (ps : List (ResolvedTraitRef × TraitParentWitness)),
      (∀ q ∈ ps, TraitWitnessShape q.1 q.2) →
      TraitWitnessZipShape (ps.map Prod.fst) (ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => intro _; trivial
    | cons q qs ih =>
      intro hq
      exact ⟨hq q (List.Mem.head _), ih (fun z hz => hq z (List.Mem.tail _ hz))⟩
  exact hzipPairs pairs hpairs'

mutual
  theorem traitWitnessShape_of_sameWitnessSkeleton :
      ∀ {tr1 tr2 : ResolvedTraitRef} {w : TraitParentWitness},
        tr1.sameWitnessSkeleton tr2 = true →
        TraitWitnessShape tr1 w →
        TraitWitnessShape tr2 w
    | _, _, .empty, _, _ => trivial
    | tr1, tr2, .mk bp ia, hskel, hsh => by
      rcases hsh with ⟨hbp, rfl, ⟨tid1, as1, cc1, rfl⟩, hbs⟩ |
        ⟨rfl, hia, ⟨id1, ts1, cs1, trs1, rfl, hzip⟩⟩
      · cases tr2 <;> try (cases hskel; done)
        rename_i tid2 as2 cc2
        exact Or.inl ⟨hbp, rfl, ⟨tid2, as2, cc2, rfl⟩, hbs⟩
      · cases tr2 <;> try (cases hskel; done)
        rename_i id2 ts2 cs2 trs2
        simp only [ResolvedTraitRef.sameWitnessSkeleton, Bool.and_eq_true] at hskel
        exact Or.inr ⟨rfl, hia, id2, ts2, cs2, trs2, rfl,
          traitWitnessZipShape_of_sameWitnessSkeletonList hskel.2 hzip⟩

  theorem traitWitnessZipShape_of_sameWitnessSkeletonList :
      ∀ {trs1 trs2 : List ResolvedTraitRef} {ws : List TraitParentWitness},
        ResolvedTraitRef.sameWitnessSkeletonList trs1 trs2 = true →
        TraitWitnessZipShape trs1 ws →
        TraitWitnessZipShape trs2 ws
    | [], [], [], _, _ => trivial
    | _ :: _, _ :: _, _ :: _, hskel, ⟨h1, h2⟩ => by
      simp only [ResolvedTraitRef.sameWitnessSkeletonList, Bool.and_eq_true] at hskel
      exact ⟨traitWitnessShape_of_sameWitnessSkeleton hskel.1 h1,
             traitWitnessZipShape_of_sameWitnessSkeletonList hskel.2 h2⟩
    | [], [], _ :: _, _, hz => False.elim hz
    | _ :: _, _ :: _, [], _, hz => False.elim hz
    | [], _ :: _, _, hskel, _ => by cases hskel
    | _ :: _, [], _, hskel, _ => by cases hskel
end

theorem extractDirectImplTrParents_canonical (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hcan : EnvTraitParentsCanonical env.traitArgs env.traitArgParents)
    (trId : TraitRefId) (implId : Nat) (implTrs : List ResolvedTraitRef) (fuel : Nat) :
    EnvTraitParentsCanonical implTrs
      (extractDirectImplTrParents T bundle env trId implId implTrs fuel) := by
  cases fuel with
  | zero => exact Or.inl rfl
  | succ fuel' =>
    unfold extractDirectImplTrParents
    cases h : resolveTraitRefWithParents? T bundle env trId fuel' with
    | error _ => exact Or.inl rfl
    | ok pr =>
      rcases pr with ⟨tr', w⟩
      cases tr' with
      | Impl id' ts' cs' trs' =>
        dsimp only
        split
        · rename_i hcond
          have hsh' := resolveTraitRefWithParents?_shape T bundle fuel' env trId (.Impl id' ts' cs' trs') w hcan h
          have hsh : TraitWitnessShape (.Impl implId ts' cs' implTrs) w :=
            traitWitnessShape_of_sameWitnessSkeleton
              (by simpa [ResolvedTraitRef.sameWitnessSkeleton] using hcond) hsh'
          exact implArgsList_canonical hsh
        · exact Or.inl rfl
      | _ => exact Or.inl rfl

/-! ## Section 2: Parametric Structural Invariant Preservation for `resolvePoly?` / `resolveTraitRef?` -/

private def TraitRefInv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop) : ResolvedTraitRef → Prop
  | .Impl _ tArgs _ trArgs =>
    (∀ r ∈ tArgs, P r) ∧ (∀ tr ∈ trArgs, TraitRefInv P Q tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, P p.2
  | .Dyn _ tArgs _ assocs _ _ ak vk _ =>
    (∀ r ∈ tArgs, P r) ∧ (∀ p ∈ assocs, ∀ r, p.2.2.2 = some r → P r) ∧ Q ak vk
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True

private def EnvInv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop) (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, P r) ∧
  (∀ tr ∈ env.traitArgs, TraitRefInv P Q tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → TraitRefInv P Q tr) ∧
  (∀ w ∈ env.traitArgParents, TraitParentWitnessAll (TraitRefInv P Q) w)

private theorem EnvInv.empty (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop) :
    EnvInv P Q { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem assocDestructInfo_toResolvedTraitRef_inv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop) (info : AssocDestructInfo) :
    TraitRefInv P Q info.toResolvedTraitRef := by
  cases info <;> simp [AssocDestructInfo.toResolvedTraitRef, TraitRefInv]

private theorem scalarResolved_toOption_some (T : Type) [Target T] (ty : Ty) (inh : Bool) {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy).toOption = some r) :
    ∃ layout, ty.layout? T = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw, Except.toOption] at hr
  | some lay =>
    simp only [hlay, pure, Except.pure, Except.toOption, Option.some.injEq] at hr
    exact ⟨lay, rfl, hr.symm⟩

private theorem option_bind_some {α β : Type} {x : Option α} {k : α → Option β} {b : β}
    (h : (x >>= k) = some b) : ∃ a, x = some a ∧ k a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem option_orElse_some {α : Type} {a : Option α} {b : Unit → Option α} {r : α}
    (h : HOrElse.hOrElse a b = some r) : a = some r ∨ b () = some r := by
  cases a with
  | some v => simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h; exact Or.inl (congrArg some h)
  | none => simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h; exact Or.inr h

private theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {k : Option α} {r : α}
    (h : (if c then none else k) = some r) : k = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simpa [hc] using h

private theorem ite_none_some_cond {α : Type} {c : Prop} [Decidable c] {k : Option α} {r : α}
    (h : (if c then none else k) = some r) : ¬ c ∧ k = some r := by
  by_cases hc : c
  · simp [hc] at h
  · exact ⟨hc, by simpa [hc] using h⟩

private theorem match_except_opt_some {ε α β : Type} {e : Except ε α} {f : α → Option β} {r : β}
    (h : (match e with | .error _ => none | .ok d => f d) = some r) :
    ∃ d, e = .ok d ∧ f d = some r := by
  cases e with
  | error _ => cases h
  | ok d => exact ⟨d, rfl, h⟩

private theorem ite_some_elim {α : Type} {c : Prop} [Decidable c]
    {a b : Option α} {r : α} (h : (if c then a else b) = some r) :
    a = some r ∨ b = some r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private theorem match_opt_opt_some {α : Type} {o : Option (Option α)} {rest : Option α} {r : α}
    (h : (match o with | some res => res | none => rest) = some r) :
    o = some (some r) ∨ rest = some r := by
  cases o with
  | some _ => exact Or.inl (congrArg some h)
  | none => exact Or.inr h

private theorem resolveNominalTyKey?_inv (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop) (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly nicheTree isCycleStub poTree nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, nicheTree, isCycleStub, poTree, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nicheTree poTree nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nicheTree, poTree, nominalKey }) :
    ∀ (fuel : Nat) (nk : NominalTyKey) (r : ResolvedTy),
      resolveNominalTyKey? T bundle nk fuel = some r → P r
  | 0, _, _, h => by simp [resolveNominalTyKey?] at h
  | fuel' + 1, nk, r, h => by
    have ih := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd fuel'
    unfold resolveNominalTyKey? at h
    cases nk with
    | int it =>
      dsimp only at h
      split at h <;> try cases h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T (.Int it) true hsr
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | bool =>
      dsimp only [Option.map_eq_some_iff] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T .Bool true hsr
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | char =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T IntType.charType true hsr
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | rawByte =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T rawByteTy true hsr
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | never =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T neverTy false hsr
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | dynMetadata pKey =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsr
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | ref mutbl pKey =>
      dsimp only at h
      obtain ⟨rPt, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ rPt.pointee.inhabited hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | box pKey allocKey? =>
      dsimp only at h
      split at h <;> try cases h
      obtain ⟨rPt, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ rPt.pointee.inhabited hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | nonNull pKey =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ true hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | ptrMetadata pKey =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      replace h1 := ite_none_some h1
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ true hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
    | array elemKey mCount =>
      dsimp only at h
      replace h := ite_none_some h
      obtain ⟨rElem, hrE, h1⟩ := option_bind_some h
      have hEM := hP_M rElem (ih elemKey rElem hrE)
      replace h1 := ite_none_some h1
      obtain ⟨lay, _, h2⟩ := option_bind_some h1
      cases lay <;> try (cases h2; done)
      replace h2 := ite_none_some h2
      split at h2 <;> try (cases h2; done)
      split at h2 <;> try (cases h2; done)
      simp only [pure, Option.some.injEq] at h2; subst h2
      exact hBasic _ _ false _ false _ _ _ _ hC_false hEM.1 hEM.2
    | slice elemKey =>
      dsimp only at h
      obtain ⟨rElem, hrE, h1⟩ := option_bind_some h
      have hEM := hP_M rElem (ih elemKey rElem hrE)
      replace h1 := ite_none_some h1
      obtain ⟨_, _, h2⟩ := option_bind_some h1
      split at h2 <;> try (cases h2; done)
      simp only [pure, Option.some.injEq] at h2; subst h2
      exact hBasic _ _ false .none false _ _ _ _ hC_false hEM.1 hEM.2
    | pattern baseKey patOpt =>
      dsimp only at h
      obtain ⟨rBase, hrB, h1⟩ := option_bind_some h
      have hB := ih baseKey rBase hrB
      cases patOpt with
      | none =>
        simp only [pure, Option.some.injEq] at h1; subst h1
        exact hUpd rBase rBase.ty rBase.pointee rBase.nicheTree rBase.poTree _ rfl hB
      | some _ =>
        dsimp only at h1
        replace h1 := ite_none_some h1
        simp only [pure, Option.some.injEq] at h1; subst h1
        exact hUpd rBase _ _ rBase.nicheTree rBase.poTree _ rfl hB
    | adt declId subNoms subConsts =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      obtain ⟨_, _, h2⟩ := option_bind_some h1
      split at h2
      · cases h2
      · split at h2
        · replace h2 := ite_none_some h2
          simp only [pure, Option.some.injEq] at h2; subst h2
          exact hBasic _ _ _ _ false _ _ _ _ hC_false (hM_norm _ _) (hM_norm _ _)
        · cases h2
    | unknown => cases h

private theorem recoverSubResolvedTy?_inv (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop) (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly nicheTree isCycleStub poTree nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, nicheTree, isCycleStub, poTree, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nicheTree poTree nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nicheTree, poTree, nominalKey }) :
    ∀ (fuel : Nat) (nk : NominalTyKey) (hintTy? : Option Ty) (r : ResolvedTy),
      recoverSubResolvedTy? T bundle nk hintTy? fuel = some r → P r
  | 0, _, _, _, h => by simp [recoverSubResolvedTy?] at h
  | fuel' + 1, nk, hintTy?, r, h => by
    have ih := recoverSubResolvedTy?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd fuel'
    unfold recoverSubResolvedTy? at h
    cases hrn : resolveNominalTyKey? T bundle nk fuel' with
    | some r0 =>
      rw [hrn] at h; simp only [Option.some.injEq] at h; subst h
      exact resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd fuel' nk r0 hrn
    | none =>
      rw [hrn] at h; dsimp only at h
      cases hintTy? with
      | none => cases h
      | some hty =>
        dsimp only at h
        replace h := ite_none_some h
        cases nk with
        | unknown =>
          dsimp only at h
          have hsc : ∀ ty0, ((do
              let some layout := ty0.layout? T | throw s!"cannot compute layout for {repr ty0}"
              return ({ ty := ty0, pointee := { layout := layout, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy).toOption = some r → P r := by
            intro ty0 hs
            obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T ty0 true hs
            exact hBasic _ _ false .none false .plain .unknown none none hC_false (hM_none _) (hM_none _)
          split at h
          · rename_i mk; exact hsc (.Ptr (.Raw mk)) h
          · exact hsc (.Ptr .FnPtr) h
          · rename_i tn; exact hsc (.Ptr (.VTablePtr tn)) h
          · split at h
            · exact hsc unitTy h
            · cases h
        | array elemKey mCount =>
          dsimp only at h
          replace h := ite_none_some h
          split at h <;> try (cases h; done)
          replace h := ite_none_some h
          obtain ⟨rElem, hrE, h1⟩ := option_bind_some h
          have hEM := hP_M rElem (ih elemKey _ rElem hrE)
          replace h1 := ite_none_some h1
          obtain ⟨lay, _, h2⟩ := option_bind_some h1
          cases lay <;> try (cases h2; done)
          replace h2 := ite_none_some h2
          split at h2 <;> try (cases h2; done)
          split at h2 <;> try (cases h2; done)
          replace h2 := ite_none_some h2
          simp only [pure, Option.some.injEq] at h2; subst h2
          exact hBasic _ _ false _ false _ _ _ _ hC_false hEM.1 hEM.2
        | adt dId subNoms subConsts =>
          dsimp only at h
          split at h
          · split at h <;> try (cases h; done)
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact hBasic _ _ false .none false .plain _ _ _ hC_false (hM_norm _ _) (hM_norm _ _)
            · cases h
          · obtain ⟨_, _, h1⟩ := option_bind_some h
            replace h1 := ite_none_some h1
            split at h1 <;> try (cases h1; done)
            replace h1 := ite_none_some h1
            obtain ⟨_, _, h2⟩ := option_bind_some h1
            replace h2 := ite_none_some h2
            obtain ⟨_, _, h3⟩ := option_bind_some h2
            replace h3 := ite_none_some h3
            simp only [pure, Option.some.injEq] at h3; subst h3
            exact hBasic _ _ false _ false _ _ none none hC_false (hM_none _) (hM_none _)
        | _ => cases h

private theorem array_setIfInBounds_some_mem {α : Type} {arr : Array (Option α)}
    {i : Nat} {v : α} {P : α → Prop}
    (harr : ∀ x, some x ∈ arr.toList → P x) (hv : P v) :
    ∀ x, some x ∈ (arr.set! i (some v)).toList → P x := by
  intro x hx
  have hx' : some x ∈ arr.toList.set i (some v) := by
    simpa [Array.set!_eq_setIfInBounds] using hx
  rcases List.mem_or_eq_of_mem_set hx' with hmem | heq
  · exact harr x hmem
  · injection heq with hxeq; subst hxeq; exact hv

private theorem unifyImplPolyPattern?_inv (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop) (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly nicheTree isCycleStub poTree nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, nicheTree, isCycleStub, poTree, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nicheTree poTree nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nicheTree, poTree, nominalKey })
    (hBasicNorm : ∀ ty pointee nicheTree rawArgKeys rawValKeys nominalKey rawUnpin? rawUnsafeUnpin?,
      M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly := false, nicheTree, isCycleStub := false,
          dynAssocs := [],
          dynAssocArgKeys := normDynAssocArgKeys rawArgKeys,
          dynAssocValKeys := normDynAssocValKeys rawValKeys,
          nominalKey, rawUnpin?, rawUnsafeUnpin? }) :
    ∀ (fuel : Nat) (patId : PolyTyId) (rArg : ResolvedTy)
      (tb tb' : Array (Option ResolvedTy)) (cb cb' : Array (Option Int)),
      P rArg →
      (∀ x, some x ∈ tb.toList → P x) →
      unifyImplPolyPattern? T bundle patId rArg tb cb fuel = some (tb', cb') →
      ∀ x, some x ∈ tb'.toList → P x
  | 0, _, _, _, _, _, _, _, _, h => by simp [unifyImplPolyPattern?] at h
  | fuel' + 1, patId, rArg, tb, tb', cb, cb', hrArg, htb, h => by
    have ih := unifyImplPolyPattern?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd hBasicNorm fuel'
    have hNom := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd fuel'
    have hRec := recoverSubResolvedTy?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd fuel'
    conv at h => lhs; whnf
    split at h
    · cases h
    · split at h
      · rcases ite_some_elim h with h | h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact array_setIfInBounds_some_mem htb hrArg
          · rcases ite_some_elim h with h | h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩; exact htb
            · cases h
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        replace h := ite_none_some h
        cases hrn : resolveNominalTyKey? T bundle _ fuel' with
        | none => rw [hrn] at h; cases h
        | some rPt => rw [hrn] at h; exact ih _ rPt tb tb' cb cb' (hNom _ rPt hrn) htb h
      · cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        split at h <;> try (cases h; done)
        rename_i cb1 rElem _ hrE
        exact ih _ rElem tb tb' cb1 cb' (hRec _ _ rElem hrE) htb h
      · cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        cases hrn : resolveNominalTyKey? T bundle _ fuel' with
        | none => rw [hrn] at h; cases h
        | some rElem => rw [hrn] at h; exact ih _ rElem tb tb' cb cb' (hNom _ rElem hrn) htb h
      · cases hnk : rArg.nominalKey with
        | nonNull ptNom =>
          rw [hnk] at h; dsimp only at h
          replace h := ite_none_some h
          split at h <;> try (cases h; done)
          rename_i ptPat rPt _ hrn
          exact ih ptPat rPt tb tb' cb cb' (hNom _ rPt hrn) htb h
        | pattern baseNom patOpt2 =>
          rw [hnk] at h; dsimp only at h
          replace h := ite_none_some h
          cases hrn : resolveNominalTyKey? T bundle baseNom fuel' with
          | none => rw [hrn] at h; cases h
          | some rBase => rw [hrn] at h; exact ih _ rBase tb tb' cb cb' (hNom _ rBase hrn) htb h
        | _ => rw [hnk] at h; cases h
      · cases hnk : rArg.nominalKey with
        | adt d2 subNoms subConsts =>
          rw [hnk] at h; dsimp only at h
          replace h := ite_none_some h
          obtain ⟨cb0, _, hfor⟩ := option_bind_some h
          obtain ⟨⟨cbRes, tbRes⟩, hloop, hret⟩ := option_bind_some hfor
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at hret
          rcases hret with ⟨rfl, rfl⟩
          refine option_forIn_list_inv (_ : List ((PolyTyId × NominalTyKey) × Nat)) (cb0, tb) (cbRes, tbRes) _
            (fun p => ∀ x, some x ∈ p.2.toList → P x) htb ?_ hloop
          rintro ⟨⟨tPat, sNom⟩, i⟩ _ ⟨curCb, curTb⟩ st hcur hstep
          dsimp only at hstep
          obtain ⟨rSub, hrSubOpt, hstep2⟩ := option_bind_some hstep
          obtain ⟨⟨tbNxt, cbNxt⟩, hunif, hstep3⟩ := option_bind_some hstep2
          simp only [pure, Option.some.injEq] at hstep3; subst hstep3
          have hrSub : P rSub := by
            rcases option_orElse_some hrSubOpt with h1 | h23
            · exact hNom sNom rSub h1
            · rcases option_orElse_some h23 with h2 | h3
              · split at h2
                · rename_i oe0 restOes _
                  split at h2 <;> try (cases h2; done)
                  rename_i r0 hrec0
                  rcases ite_some_elim h2 with h2 | h2
                  · simp only [Option.some.injEq] at h2; subst r0
                    obtain ⟨hpoDa, hrec0⟩ := ite_none_some_cond hrec0
                    have ⟨hpo0, hda0⟩ : oe0.typeArgPointeeOnly.getD i false = false ∧ oe0.typeArgDynAssocs.getD i [] = [] := by
                      cases hb1 : oe0.typeArgPointeeOnly.getD i false <;>
                        cases hl2 : oe0.typeArgDynAssocs.getD i [] <;>
                        simp_all [List.isEmpty]
                    obtain ⟨tySub, _, hrec1⟩ := option_bind_some hrec0
                    obtain ⟨piSub, _, hrec2⟩ := option_bind_some hrec1
                    replace hrec2 := ite_none_some hrec2
                    simp only [pure, Option.some.injEq] at hrec2; subst rSub
                    rw [hpo0, hda0]
                    cases oe0.typeArgRawMarkers.getD i none with
                    | none => exact hBasicNorm _ _ _ _ _ _ none none (hM_none _) (hM_none _)
                    | some pr =>
                      rcases pr with ⟨ru, ruu⟩
                      exact hBasicNorm _ _ _ _ _ _ _ _ (hM_norm piSub.unpin (some ru)) (hM_norm piSub.unpin (some ruu))
                  · cases h2
                · cases h2
              · exact hRec sNom _ rSub h3
          exact ih tPat rSub curTb tbNxt curCb cbNxt hrSub hcur hunif
        | _ => rw [hnk] at h; cases h
      · cases h

private theorem resolveBuiltinParentForTys?_step (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop)
    (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly nicheTree isCycleStub poTree nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, nicheTree, isCycleStub, poTree, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nicheTree poTree nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nicheTree, poTree, nominalKey })
    (hBasicNorm : ∀ ty pointee nicheTree rawArgKeys rawValKeys nominalKey rawUnpin? rawUnsafeUnpin?,
      M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly := false, nicheTree, isCycleStub := false,
          dynAssocs := [],
          dynAssocArgKeys := normDynAssocArgKeys rawArgKeys,
          dynAssocValKeys := normDynAssocValKeys rawValKeys,
          nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (fuel' : Nat)
    (ihB : ∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir tr,
      (∀ r ∈ rTargetTys, P r) →
      resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? fuel' wantDk? isDir = some tr →
      TraitRefInv P Q tr)
    (ihT : ∀ env id tr, EnvInv P Q env → resolveTraitRef? T bundle env id fuel' = .ok tr → TraitRefInv P Q tr)
    (ihP : ∀ env id allowPo nst nnt r, EnvInv P Q env → resolvePoly? T bundle env id allowPo fuel' nst nnt = .ok r → P r) :
    ∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir tr,
      (∀ r ∈ rTargetTys, P r) →
      resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? (fuel' + 1) wantDk? isDir = some tr →
      TraitRefInv P Q tr := by
  intro baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir tr hrTys h
  have hNom := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd fuel'
  have hUnif := unifyImplPolyPattern?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hUpd hBasicNorm fuel'
  conv at h => lhs; whnf
  have hTrivImpl0 : ∀ id0, TraitRefInv P Q (.Impl id0 [] [] []) := fun _ => by simp [TraitRefInv]
  have hTrivNoop : TraitRefInv P Q .NoopDestruct := by simp [TraitRefInv]
  have hTrivBuiltinNil : ∀ t b, TraitRefInv P Q (.Builtin t [] b) := fun _ _ => by simp [TraitRefInv]
  replace h := ite_none_some h
  dsimp only at h
  rcases ite_some_elim h with h | h
  · injection h with h; subst h; exact hTrivBuiltinNil _ _
  · have hIteJoin : ∀ {c : Prop} [Decidable c] {a b : Option ResolvedTraitRef},
        ((b = some tr → TraitRefInv P Q tr) → a = some tr → TraitRefInv P Q tr) →
        (b = some tr → TraitRefInv P Q tr) →
        (if c then a else b) = some tr →
        TraitRefInv P Q tr := by
      intro c _ a b ha hb h0
      rcases ite_some_elim h0 with h0 | h0
      · exact ha hb h0
      · exact hb h0
    have hCidJoin : ∀ (F : Option Nat → Option ResolvedTraitRef),
        ((F none = some tr → TraitRefInv P Q tr) → ∀ c, F (some c) = some tr → TraitRefInv P Q tr) →
        (F none = some tr → TraitRefInv P Q tr) →
        ∀ cOpt, F cOpt = some tr → TraitRefInv P Q tr := by
      intro F hS hN cOpt hm
      cases cOpt with
      | some c => exact hS hN c hm
      | none => exact hN hm
    have hTier2C : ∀ {c1 c2 c3 : Bool},
        (if c1 then if c2 then some (ResolvedTraitRef.Builtin tid [] true) else none
         else if c3 then some (ResolvedTraitRef.Builtin tid [] false) else none) = some tr →
        TraitRefInv P Q tr := by
      intro c1 c2 c3 hc
      rcases ite_some_elim hc with hc | hc
      · rcases ite_some_elim hc with hc | hc
        · injection hc with hc; subst hc; exact hTrivBuiltinNil _ _
        · cases hc
      · rcases ite_some_elim hc with hc | hc
        · injection hc with hc; subst hc; exact hTrivBuiltinNil _ _
        · cases hc
    refine hIteJoin (fun hRest1 hD => ?_) (fun h1 => ?_) h
    · cases rTargetTys with
      | nil => exact hRest1 hD
      | cons rSelf tl =>
        cases tl with
        | cons _ _ => exact hRest1 hD
        | nil =>
          dsimp only at hD
          rcases ite_some_elim hD with hD | hD
          · injection hD with hD; subst hD; exact hTrivNoop
          · cases hnk : rSelf.nominalKey <;> rw [hnk] at hD <;> dsimp only at hD <;> try (exact hRest1 hD)
            · rcases ite_some_elim hD with hD | hD
              · injection hD with hD; subst hD; exact hTrivNoop
              · cases hrec : recoverSubResolvedTy? T bundle _ _ fuel' with
                | none => rw [hrec] at hD; exact hRest1 hD
                | some rElem =>
                  rw [hrec] at hD; dsimp only at hD
                  rcases ite_some_elim hD with hD | hD
                  · injection hD with hD; subst hD; exact hTrivNoop
                  · exact hRest1 hD
            · cases hrn : resolveNominalTyKey? T bundle _ fuel' with
              | none => rw [hrn] at hD; exact hRest1 hD
              | some rBase =>
                rw [hrn] at hD; dsimp only at hD
                cases hrib : resolveBuiltinParentForTys? T bundle baseTid none tid [rBase] [] none fuel' none false with
                | none => rw [hrib] at hD; exact hRest1 hD
                | some res =>
                  rw [hrib] at hD; dsimp only at hD
                  injection hD with hD; subst res
                  exact ihB baseTid none tid [rBase] [] none none false tr
                    (fun z hz => by simp only [List.mem_singleton] at hz; rw [hz]; exact hNom _ rBase hrn)
                    hrib
            · rcases ite_some_elim hD with hD | hD
              · injection hD with hD; subst hD; exact hTrivNoop
              · rcases ite_some_elim hD with hD | hD
                · cases hfind : bundle.traitImpls.find? _ with
                  | some cand =>
                    rw [hfind] at hD; dsimp only at hD
                    injection hD with hD; subst hD; exact hTrivImpl0 _
                  | none =>
                    rw [hfind] at hD; dsimp only at hD
                    rcases ite_some_elim hD with hD | hD
                    · injection hD with hD; subst hD; exact hTrivNoop
                    · exact hRest1 hD
                · rcases ite_some_elim hD with hD | hD
                  · injection hD with hD; subst hD; exact hTrivNoop
                  · exact hRest1 hD
    · generalize hcOpt : cid? = cOpt at h1
      clear hcOpt
      revert cOpt h1
      refine hCidJoin _ (fun hRest2 cid h1S => ?_) (fun h2 => ?_)
      · dsimp only [bind, Monad.toBind, Id.instMonad, pure, Id.run] at h1S
        cases hcm : (forIn (m := Id) bundle.traitRefs ([] : List ResolvedTraitRef) _) with
        | nil => rw [hcm] at h1S; exact hRest2 h1S
        | cons only tl =>
          rw [hcm] at h1S
          cases tl with
          | cons _ _ => exact hRest2 h1S
          | nil =>
            dsimp only at h1S
            injection h1S with h1S; subst only
            refine id_forIn_array_inv bundle.traitRefs ([] : List ResolvedTraitRef) _
              (fun cms => ∀ cm ∈ cms, TraitRefInv P Q cm)
              (fun _ hm0 => by cases hm0)
              (fun trDef _ cms hcms => ?_)
              tr (by dsimp only [Id.run]; rw [hcm]; exact List.Mem.head _)
            have hStepIte1 : ∀ {c : Bool} {a : ForInStep (List ResolvedTraitRef)},
                (∀ cm ∈ a.value, TraitRefInv P Q cm) →
                ∀ cm ∈ (if c then a else ForInStep.yield cms).value, TraitRefInv P Q cm := by
              intro c a ha; cases c
              · exact hcms
              · exact ha
            dsimp only [Id.run, pure, bind, Monad.toBind, Id.instMonad]
            split
            · rename_i bTid parents _ _ _ _
              refine hStepIte1 ?_
              cases parents[cid]? with
              | none => exact hcms
              | some pTrId =>
                refine hStepIte1 ?_
                cases hcand : resolveTraitRef? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } pTrId fuel' with
                | error _ => exact hcms
                | ok candRef =>
                  have hcandInv := ihT _ pTrId candRef (EnvInv.empty P Q) hcand
                  cases candRef <;> try exact hcms
                  rename_i implId iTys iConsts iTrs
                  dsimp only
                  cases findTraitImpl? bundle implId with
                  | error _ => exact hcms
                  | ok timpl =>
                    dsimp only
                    refine hStepIte1 (hStepIte1 (hStepIte1 ?_))
                    dsimp only [ForInStep.value]
                    intro cm hcm
                    rcases List.mem_append.mp hcm with hcm | hcm
                    · exact hcms cm hcm
                    · simp only [List.mem_singleton] at hcm; subst cm; exact hcandInv
            · exact hcms
      · refine hIteJoin (fun hRest3 h2A => ?_) (fun h3 => ?_) h2
        · dsimp only [bind, Monad.toBind, Id.instMonad, pure, Id.run] at h2A
          cases hdk : wantDk? with
          | some wantDsk =>
            rw [hdk] at h2A; dsimp only at h2A
            cases hex : List.filter (fun (c : PolyTraitImpl) => c.discSelfKind? == some wantDsk) _ with
            | cons only tl =>
              rw [hex] at h2A
              cases tl <;> (dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _)
            | nil =>
              rw [hex] at h2A; dsimp only at h2A
              cases hco : List.filter (fun (c : PolyTraitImpl) => c.discSelfKind?.isNone) _ with
              | nil => rw [hco] at h2A; exact hRest3 h2A
              | cons o2 tl2 =>
                rw [hco] at h2A
                cases tl2 with
                | nil => dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _
                | cons _ _ =>
                  dsimp only at h2A
                  cases hpref : (if (wantDsk == DiscSelfKind.usize && _) = true then (_ : Option PolyTraitImpl) else _) with
                  | some pref => rw [hpref] at h2A; dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _
                  | none => rw [hpref] at h2A; exact hRest3 h2A
          | none =>
            rw [hdk] at h2A; dsimp only at h2A
            cases hzc : (forIn (m := Id) bundle.traitImpls ([] : List PolyTraitImpl) _) with
            | nil => rw [hzc] at h2A; exact hRest3 h2A
            | cons only tl =>
              rw [hzc] at h2A
              cases tl with
              | nil => dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _
              | cons hdTl tlTl =>
                dsimp only at h2A
                cases huc : List.filter _ (only :: hdTl :: tlTl) with
                | nil =>
                  rw [huc] at h2A; dsimp only at h2A
                  cases hp2 : ((_ : Option PolyTraitImpl) <|> _) with
                  | some pref => rw [hp2] at h2A; dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _
                  | none => rw [hp2] at h2A; exact hRest3 h2A
                | cons ou utl =>
                  rw [huc] at h2A
                  cases utl with
                  | nil => dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _
                  | cons _ _ =>
                    dsimp only at h2A
                    cases hp2 : ((_ : Option PolyTraitImpl) <|> _) with
                    | some pref => rw [hp2] at h2A; dsimp only at h2A; injection h2A with h2A; subst h2A; exact hTrivImpl0 _
                    | none => rw [hp2] at h2A; exact hRest3 h2A
        · refine hIteJoin (fun hRest4 h2B => ?_) (fun h4 => hTier2C h4) h3
          dsimp only [bind, Monad.toBind, Id.instMonad, pure, Id.run] at h2B
          cases hrun : (forIn (m := Id) bundle.traitImpls (none, PUnit.unit) _).1 with
          | none =>
            rw [hrun] at h2B; dsimp only at h2B
            exact hRest4 h2B
          | some res =>
            rw [hrun] at h2B; dsimp only at h2B
            refine id_forIn_array_inv bundle.traitImpls (none, PUnit.unit) _
              (fun s => ∀ res0 x, s.1 = some res0 → res0 = some x → TraitRefInv P Q x)
              (fun _ _ h0 => by cases h0)
              (fun cand _ _ _ => ?_)
              (some tr) tr (by dsimp only [Id.run]; rw [hrun, h2B]) rfl
            have hStepIte2B : ∀ {c : Bool} {a : ForInStep (Option (Option ResolvedTraitRef) × PUnit)},
                (∀ res0 x, a.value.1 = some res0 → res0 = some x → TraitRefInv P Q x) →
                ∀ res0 x, (if c then a else ForInStep.yield (none, ())).value.1 = some res0 → res0 = some x → TraitRefInv P Q x := by
              intro c a ha; cases c
              · intro _ _ h0; cases h0
              · exact ha
            dsimp only [Id.run, pure, bind, Monad.toBind, Id.instMonad]
            refine hStepIte2B (hStepIte2B (hStepIte2B (hStepIte2B (hStepIte2B ?_))))
            dsimp only [ForInStep.value]
            intro res0 x h1 h2
            injection h1 with h1; rw [← h1] at h2
            injection h2 with h2; rw [← h2]
            have hElemGoal : ∀ (fU : _) (fC : _),
                (∀ x0, some x0 ∈ (forIn (m := Id) (cand.implTypeArgs.zip rTargetTys)
                  (Array.replicate cand.numTypeVars (none : Option ResolvedTy),
                   Array.replicate cand.numConstVars (none : Option Int), true) fU).1.toList → P x0) →
                ((∀ r0 ∈ (forIn (m := Id) (cand.implTypeArgs.zip rTargetTys)
                    (Array.replicate cand.numTypeVars (none : Option ResolvedTy),
                     Array.replicate cand.numConstVars (none : Option Int), true) fU).1.toList.filterMap id, P r0) →
                  ∀ ctr ∈ (forIn (m := Id) [0:cand.numTraitClauses] (([] : List ResolvedTraitRef), true) fC).1, TraitRefInv P Q ctr) →
                TraitRefInv P Q (.Impl cand.id
                  ((forIn (m := Id) (cand.implTypeArgs.zip rTargetTys)
                    (Array.replicate cand.numTypeVars (none : Option ResolvedTy),
                     Array.replicate cand.numConstVars (none : Option Int), true) fU).1.toList.filterMap id)
                  ((forIn (m := Id) (cand.implTypeArgs.zip rTargetTys)
                    (Array.replicate cand.numTypeVars (none : Option ResolvedTy),
                     Array.replicate cand.numConstVars (none : Option Int), true) fU).2.1.toList.filterMap id)
                  (forIn (m := Id) [0:cand.numTraitClauses] (([] : List ResolvedTraitRef), true) fC).1) := by
              intro fU fC hU hC
              have hE : ∀ r0 ∈ (forIn (m := Id) (cand.implTypeArgs.zip rTargetTys)
                  (Array.replicate cand.numTypeVars (none : Option ResolvedTy),
                   Array.replicate cand.numConstVars (none : Option Int), true) fU).1.toList.filterMap id, P r0 := by
                intro r0 hr0
                obtain ⟨optR, hmemOpt, hidEq⟩ := List.mem_filterMap.mp hr0
                cases optR with
                | none => cases hidEq
                | some r1 =>
                  simp only [id, Option.some.injEq] at hidEq; subst r1
                  exact hU r0 hmemOpt
              unfold TraitRefInv
              exact ⟨hE, hC hE⟩
            refine hElemGoal _ _ ?_ (fun hElemP => ?_)
            · exact id_forIn_list_inv (cand.implTypeArgs.zip rTargetTys)
                (Array.replicate cand.numTypeVars (none : Option ResolvedTy),
                 Array.replicate cand.numConstVars (none : Option Int), true)
                _
                (fun stU => ∀ x, some x ∈ stU.1.toList → P x)
                (fun x hx => by simp [Array.toList_replicate, List.mem_replicate] at hx)
                (fun ⟨pPat, rArg⟩ hmem ⟨tb0, cb0, uOk⟩ htb0 => by
                  have hrArg : P rArg := hrTys rArg (List.of_mem_zip hmem).2
                  dsimp only [Id.run, pure]
                  cases uOk
                  · exact htb0
                  · cases hu : unifyImplPolyPattern? T bundle pPat rArg tb0 cb0 fuel' with
                    | none => exact htb0
                    | some pair =>
                      exact hUnif pPat rArg tb0 pair.1 cb0 pair.2 hrArg htb0 hu)
            · exact id_forIn_range_inv [0:cand.numTraitClauses]
                (([] : List ResolvedTraitRef), true)
                _
                (fun stC => ∀ ctr ∈ stC.1, TraitRefInv P Q ctr)
                (fun _ hm0 => by cases hm0)
                (fun ci ⟨cTrs, cOk⟩ hcTrs => by
                  dsimp only [Id.run, pure]
                  cases cOk with
                  | false => exact hcTrs
                  | true =>
                    rw [ite_eq_left_iff.mpr (fun h0 => absurd rfl h0)]
                    split
                    · exact hcTrs
                    · rename_i cTid _
                      split
                      · rename_i cTargetTys hct
                        cases cTargetTys.isEmpty
                        · cases hrib : resolveBuiltinParentForTys? T bundle baseTid none cTid cTargetTys [] none fuel' none false with
                          | none => exact hcTrs
                          | some ctr =>
                            have hcTysP : ∀ r ∈ cTargetTys, P r := by
                              cases hcta : cand.clauseTypeArgs[ci]? with
                              | some cPolyTys =>
                                rw [hcta] at hct; dsimp only at hct
                                have hmapOpt : ∀ (env0 : MonoEnv), EnvInv P Q env0 →
                                    ∀ (pts : List PolyTyId) (rs : List ResolvedTy),
                                      pts.mapM (fun pt => (resolvePoly? T bundle env0 pt true fuel').toOption) = some rs →
                                      ∀ y ∈ rs, P y := by
                                  intro env0 henv0 pts
                                  induction pts with
                                  | nil =>
                                    intro rs hm y hy
                                    simp only [List.mapM_nil, pure, Option.some.injEq] at hm
                                    subst rs; cases hy
                                  | cons pt tl ihPts =>
                                    intro rs hm y hy
                                    simp only [List.mapM_cons, bind] at hm
                                    obtain ⟨rHd, hrHd, hm2⟩ := option_bind_some hm
                                    obtain ⟨rTl, hrTl, hm3⟩ := option_bind_some hm2
                                    simp only [pure, Option.some.injEq] at hm3; subst rs
                                    rcases List.mem_cons.mp hy with rfl | hy
                                    · cases hresP : resolvePoly? T bundle env0 pt true fuel' with
                                      | error _ => simp [hresP, Except.toOption] at hrHd
                                      | ok rOk =>
                                        simp only [hresP, Except.toOption, Option.some.injEq] at hrHd
                                        subst rOk
                                        exact ihP env0 pt true true true y henv0 hresP
                                    · exact ihPts rTl hrTl y hy
                                exact hmapOpt _ ⟨hElemP, hcTrs, (fun _ h0 => by cases h0), (fun _ h0 => by cases h0)⟩ cPolyTys cTargetTys hct
                              | none =>
                                rw [hcta] at hct; dsimp only at hct
                                rcases ite_some_elim hct with hct | hct
                                · simp only [Option.map_eq_some_iff] at hct
                                  obtain ⟨r0, hr0, rfl⟩ := hct
                                  intro r hr; simp only [List.mem_singleton] at hr; subst r
                                  exact hElemP r0 (List.mem_of_getElem? hr0)
                                · cases hct
                            dsimp only [ForInStep.value]
                            intro x hx
                            rcases List.mem_append.mp hx with hx | hx
                            · exact hcTrs x hx
                            · simp only [List.mem_singleton] at hx; subst x
                              exact ihB baseTid none cTid cTargetTys [] none none false ctr hcTysP hrib
                        · exact hcTrs
                      · exact hcTrs)

private theorem resolvePoly?_inv_aux (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop)
    (C : Bool → Prop)
    (M : Bool → Option Bool → Prop)
    (hQ_nil : Q [] [])
    (hP_Q : ∀ r, P r → Q r.dynAssocArgKeys r.dynAssocValKeys)
    (hP_C : ∀ r, P r → C r.isCycleStub)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false)
    (hC_or : ∀ a b, C a → C b → C (a || b))
    (hC_entry : ∀ e ∈ bundle.oracle.entries, C e.isCycleStub ∧ C e.isCycleScratch)
    (hM_none : ∀ u, M u none)
    (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly nicheTree isCycleStub poTree nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, nicheTree, isCycleStub, poTree, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hDyn : ∀ tn pointee assocCyc dynAssocs dynAssocDestructs rawArgKeys rawValKeys rawUnpin? rawUnsafeUnpin?,
      C assocCyc → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      (∀ p ∈ dynAssocs, ∀ v, p.2.2.2 = some v → ∃ r, P r ∧ v = r.toDynAssocVal) →
      P { ty := .TraitObject tn, pointee, isCycleStub := assocCyc, dynAssocs, dynAssocDestructs,
          dynAssocArgKeys := normDynAssocArgKeys rawArgKeys,
          dynAssocValKeys := normDynAssocValKeys rawValKeys,
          rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nicheTree poTree nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nicheTree, poTree, nominalKey })
    (hToRes : ∀ r, P r → ∀ p ∈ r.dynAssocs, ∀ v, p.2.2.2 = some v → P v.toResolvedTy)
    (hBasicNorm : ∀ ty pointee nicheTree rawArgKeys rawValKeys nominalKey rawUnpin? rawUnsafeUnpin?,
      M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly := false, nicheTree, isCycleStub := false,
          dynAssocs := [],
          dynAssocArgKeys := normDynAssocArgKeys rawArgKeys,
          dynAssocValKeys := normDynAssocValKeys rawValKeys,
          nominalKey, rawUnpin?, rawUnsafeUnpin? }) :
    ∀ fuel : Nat,
      (∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir tr,
        (∀ r ∈ rTargetTys, P r) →
        resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? fuel wantDk? isDir = some tr →
        TraitRefInv P Q tr) ∧
      (∀ env id tr,
        EnvInv P Q env →
        resolveTraitRef? T bundle env id fuel = .ok tr →
        TraitRefInv P Q tr) ∧
      (∀ env id tr w,
        EnvInv P Q env →
        resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w) →
        TraitRefInv P Q tr ∧ TraitParentWitnessAll (TraitRefInv P Q) w) ∧
      (∀ env id allowPo needSelfTrees needNicheTree r,
        EnvInv P Q env →
        resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r →
        P r) := by
  have hC_tv : ∀ env (pid : PolyTyId), EnvInv P Q env →
      C (match bundle.polyTypes[pid]? with
         | some (PolyTyDef.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
         | _ => false) := by
    intro env pid henv
    cases hpt : bundle.polyTypes[pid]? with
    | none => exact hC_false
    | some d =>
      cases d with
      | TypeVar depth vid =>
        cases depth with
        | succ _ => exact hC_false
        | zero =>
          cases hget : env.tyArgs[vid]? with
          | none => simp only [hget]; exact hC_false
          | some r1 => simp only [hget]; exact hP_C r1 (henv.1 r1 (List.mem_of_getElem? hget))
      | _ => exact hC_false
  have hC_any : ∀ rs : List ResolvedTy, (∀ r ∈ rs, P r) → C (rs.any (·.isCycleStub)) := by
    intro rs hrs
    induction rs with
    | nil => exact hC_false
    | cons hd tl ih =>
      simp only [List.any_cons]
      exact hC_or _ _ (hP_C hd (hrs hd (List.Mem.head _))) (ih fun x hx => hrs x (List.Mem.tail _ hx))
  intro fuel
  apply Nat.strongRecOn (motive := fun fuel =>
    (∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir tr,
      (∀ r ∈ rTargetTys, P r) →
      resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? fuel wantDk? isDir = some tr →
      TraitRefInv P Q tr) ∧
    (∀ env id tr,
      EnvInv P Q env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefInv P Q tr) ∧
    (∀ env id tr w,
      EnvInv P Q env →
      resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w) →
      TraitRefInv P Q tr ∧ TraitParentWitnessAll (TraitRefInv P Q) w) ∧
    (∀ env id allowPo needSelfTrees needNicheTree r,
      EnvInv P Q env →
      resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r →
      P r)) fuel
  clear fuel
  intro fuel ih
  cases fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [resolveBuiltinParentForTys?] at h
    · intro _ _ _ _ h; simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at h
    · intro _ _ _ _ _ h; simp [resolveTraitRefWithParents?, throw, throwThe, MonadExceptOf.throw] at h
    · intro _ _ _ _ _ _ _ h; simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' =>
    obtain ⟨ihB, ihT, ihTW, ihP⟩ := ih fuel' (Nat.lt_succ_self _)
    have hforTys : ∀ env (xs : List PolyTyId) rTys,
        EnvInv P Q env →
        forIn xs ([] : List ResolvedTy) (fun t acc => do
          let r ← resolvePoly? T bundle env t true fuel'
          pure (ForInStep.yield (acc ++ [r]))) = .ok rTys →
        ∀ r ∈ rTys, P r := fun env xs rTys henv hfor =>
      forIn_list_append_all xs (fun t => resolvePoly? T bundle env t true fuel') P
        (fun x _ b hb => ihP env x true true true b henv hb) [] (fun _ h => by cases h) rTys hfor
    have hforTrs : ∀ env (xs : List TraitRefId) rTrs,
        EnvInv P Q env →
        forIn xs ([] : List ResolvedTraitRef) (fun tr acc => do
          let r ← resolveTraitRef? T bundle env tr fuel'
          pure (ForInStep.yield (acc ++ [r]))) = .ok rTrs →
        ∀ tr ∈ rTrs, TraitRefInv P Q tr := fun env xs rTrs henv hfor =>
      forIn_list_append_all xs (fun tr => resolveTraitRef? T bundle env tr fuel') (TraitRefInv P Q)
        (fun x _ b hb => ihT env x b henv hb) [] (fun _ h => by cases h) rTrs hfor
    have hforTrsWP : ∀ env (xs : List TraitRefId) rTrs rPs,
        EnvInv P Q env →
        forIn xs (([] : List ResolvedTraitRef), ([] : List TraitParentWitness)) (fun tr acc => do
          let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
          pure (ForInStep.yield (acc.1 ++ [rtr], acc.2 ++ [rps]))) = .ok (rTrs, rPs) →
        (∀ tr ∈ rTrs, TraitRefInv P Q tr) ∧
        (∀ w ∈ rPs, TraitParentWitnessAll (TraitRefInv P Q) w) := by
      intro env xs rTrs rPs henv hfor
      obtain ⟨hlen, hzip⟩ := forIn_list_append_pair_rel xs
        (fun tr => resolveTraitRefWithParents? T bundle env tr fuel')
        (fun rtr rps => TraitRefInv P Q rtr ∧ TraitParentWitnessAll (TraitRefInv P Q) rps)
        (fun tr _ rtr rps hok => ihTW env tr rtr rps henv hok)
        [] [] rfl (fun _ h => by cases h) rTrs rPs hfor
      exact ⟨mem_left_of_zip_rel (R := fun rtr rps => TraitRefInv P Q rtr ∧ TraitParentWitnessAll (TraitRefInv P Q) rps) hlen hzip (fun _ _ h => h.1),
             mem_right_of_zip_rel (R := fun rtr rps => TraitRefInv P Q rtr ∧ TraitParentWitnessAll (TraitRefInv P Q) rps) hlen hzip (fun _ _ h => h.2)⟩
    have hmapAssocs : ∀ r0, P r0 →
        ∀ p ∈ r0.dynAssocs.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.map DynAssocVal.toResolvedTy)),
          ∀ r, p.2.2.2 = some r → P r := by
      intro r0 hr0 p hp r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      cases hqv : q.2.2.2 with
      | none => simp [hqv] at hr
      | some v =>
        simp only [hqv, Option.map_some, Option.some.injEq] at hr; subst hr
        exact hToRes r0 hr0 q hq v hqv
    have hFilterAssocs : ∀ env (assocTypes : List (Nat × PolyTyId)),
        EnvInv P Q env →
        ∀ p ∈ assocTypes.filterMap (fun x =>
          match resolvePoly? T bundle env x.2 false fuel' with
          | .ok r => some (x.1, r)
          | .error _ =>
            match resolvePoly? T bundle env x.2 true fuel' with
            | .ok r => some (x.1, r)
            | .error _ => none), P p.2 := by
      intro env assocTypes henv p hp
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
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact resolveBuiltinParentForTys?_step T bundle P Q C M
        hP_M hC_false hM_none hM_norm hBasic hUpd hBasicNorm fuel' ihB ihT ihP
    · intro env id tr henv h
      unfold resolveTraitRef? at h
      obtain ⟨trDef, _, hdef⟩ := except_bind_ok h
      cases trDef with
      | TraitImpl implId _ tArgs cArgs trArgs =>
        dsimp only at hdef
        obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hdef
        obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨mTrs, h3, hret⟩ := except_bind_ok hrest2
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        simp only [TraitRefInv]
        exact ⟨hforTys env tArgs rTys henv h1, hforTrs env trArgs mTrs henv h3⟩
      | Clause depth cid _ =>
        dsimp only at hdef
        split at hdef
        · simp [throw, throwThe, MonadExceptOf.throw] at hdef
        · cases hget : env.traitArgs[cid]? with
          | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hdef
          | some tr0 =>
            simp only [hget, pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            exact henv.2.1 tr0 (List.mem_of_getElem? hget)
      | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
        dsimp only at hdef
        cases isNoop with
        | true =>
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
          simp [TraitRefInv]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hdef
          have hall1 := hFilterAssocs env assocTypes henv
          cases hps : pointeeSelfTy? with
          | none =>
            rw [hps] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
            simp only [TraitRefInv]; exact hall1
          | some selfPolyTy =>
            rw [hps] at hdef; dsimp only at hdef
            split at hdef
            · split at hdef
              · split at hdef
                · split at hdef
                  · split at hdef
                    · rename_i rDisc hsc
                      obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
                      simp only [Except.ok.injEq] at hdef; subst hdef
                      simp only [TraitRefInv]
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hp
                      · exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
                      · exact hall1 p hp
                    · simp only [Except.ok.injEq] at hdef; subst hdef; simp only [TraitRefInv]; exact hall1
                  · simp only [Except.ok.injEq] at hdef; subst hdef; simp only [TraitRefInv]; exact hall1
                · simp only [Except.ok.injEq] at hdef; subst hdef; simp only [TraitRefInv]; exact hall1
              · cases hmk : resolveMetaKind? T bundle env selfPolyTy fuel' with
                | error _ =>
                  rw [hmk] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
                  simp only [TraitRefInv]; exact hall1
                | ok mk =>
                  rw [hmk] at hdef; dsimp only at hdef
                  split at hdef
                  · rename_i rMeta hsc
                    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
                    simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [TraitRefInv]
                    intro p hp
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
                    · exact hall1 p hp
                  · simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [TraitRefInv]; exact hall1
            · simp only [Except.ok.injEq] at hdef; subst hdef
              simp only [TraitRefInv]; exact hall1
      | SelfId tid =>
        dsimp only at hdef
        let matchSelf : ResolvedTraitRef → Option ResolvedTraitRef
          | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
          | tr@(.Impl implId _ _ _) =>
            match findTraitImpl? bundle implId with
            | .ok timpl => if timpl.traitId == tid then some tr else none
            | .error _ => none
          | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
          | _ => none
        have hmatchSelf : ∀ x tr0, TraitRefInv P Q x → matchSelf x = some tr0 → TraitRefInv P Q tr0 := by
          intro x tr0 hxAll hfx
          cases x with
          | Dyn dynTid _ _ _ _ _ _ _ _ =>
            dsimp only [matchSelf] at hfx
            split at hfx
            · simp only [Option.some.injEq] at hfx; subst hfx; exact hxAll
            · cases hfx
          | Impl implId _ _ _ =>
            dsimp only [matchSelf] at hfx
            cases htimpl : findTraitImpl? bundle implId with
            | error _ => rw [htimpl] at hfx; cases hfx
            | ok timpl =>
              rw [htimpl] at hfx; dsimp only at hfx
              split at hfx
              · simp only [Option.some.injEq] at hfx; subst hfx; exact hxAll
              · cases hfx
          | Builtin bTid _ _ =>
            dsimp only [matchSelf] at hfx
            split at hfx
            · simp only [Option.some.injEq] at hfx; subst hfx; exact hxAll
            · cases hfx
          | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => cases hfx
        cases hself : env.selfTraitRef? with
        | some selfTr =>
          rw [hself] at hdef; dsimp only at hdef
          split at hdef
          · rename_i tr0 hms
            simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            exact hmatchSelf selfTr tr0 (henv.2.2.1 selfTr hself) hms
          · simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            simp [TraitRefInv]
        | none =>
          rw [hself] at hdef; dsimp only at hdef
          split at hdef
          · rename_i tr0 hfs
            simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            obtain ⟨x, hxMem, hfx⟩ := findSome?_mem _ _ _ hfs
            exact hmatchSelf x tr0 (henv.2.1 x hxMem) hfx
          · simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            simp [TraitRefInv]
      | Dyn tid tArgs cArgs =>
        dsimp only at hdef
        obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hdef
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest1
        have hrTys := hforTys env tArgs rTys henv h1
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        simp only [TraitRefInv]
        cases hr0 : rTys[0]? with
        | none => dsimp only; exact ⟨hrTys, (fun _ hp _ _ => by cases hp), hQ_nil⟩
        | some r0 =>
          dsimp only
          have hr0P := hrTys r0 (List.mem_of_getElem? hr0)
          exact ⟨hrTys, hmapAssocs r0 hr0P, hP_Q r0 hr0P⟩
      | ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        dsimp only at hdef
        obtain ⟨⟨baseTr, baseW⟩, hbase, hrest⟩ := except_bind_ok hdef
        have ⟨hbaseAll, hbaseW⟩ := ihTW env baseId baseTr baseW henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨⟨rExtraTrs, rExtraParents⟩, h3, hrest4⟩ := except_bind_ok hrest3
          have ⟨hExtraTrAll, hExtraPAll⟩ := hforTrsWP env extraTrs rExtraTrs rExtraParents henv h3
          split at hrest4
          · split at hrest4
            · rename_i clauseId _
              refine ihT _ clauseId tr ⟨?_, ?_, (fun _ h => by cases h),
                appendTraitArgParents_all _ _ (implArgsList_all hbaseW) hExtraPAll⟩ hrest4
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.1 y hy
                · exact hforTys env extraTys rExtra henv h1 y hy
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.2 y hy
                · exact hExtraTrAll y hy
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
        | Builtin _ _ _ | NoopDestruct | UnknownDestruct =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
        | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
          · split at hrest <;> (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
        | Dyn baseTid _ _ dynAssocs _ dynSuperPath dynArgKeys dynValKeys baseNonSelfArgKey? =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
          · split at hrest
            · cases hst : traitTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; dsimp only at hrest
                split at hrest
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                  exact assocDestructInfo_toResolvedTraitRef_inv P Q _
                · cases hlk : lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
                  | none =>
                    rw [hlk] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                  | some r0 =>
                    rw [hlk] at hrest
                    obtain ⟨p, hp, hpeq⟩ := lookupDynAssocWithArgs?_mem hlk
                    have hr0 := hbaseAll.2.1 p hp r0 hpeq
                    cases hty : r0.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                    case TraitObject =>
                      subst hrest; simp only [TraitRefInv]
                      exact ⟨fun z hz => by simp at hz; subst hz; exact hr0, (fun _ hx _ _ => by cases hx), hQ_nil⟩
                    all_goals (subst hrest; simp [TraitRefInv])
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                  exact assocDestructInfo_toResolvedTraitRef_inv P Q _
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env sp true true true rSelf henv hsp
                  cases hty : rSelf.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                  case TraitObject =>
                    subst hrest; simp only [TraitRefInv]
                    exact ⟨fun z hz => by simp at hz; subst hz; exact hrSelf, (fun _ hx _ _ => by cases hx), hQ_nil⟩
                  all_goals (subst hrest; exact assocDestructInfo_toResolvedTraitRef_inv P Q _)
            · cases hst : traitTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; dsimp only at hrest
                cases hlk : lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
                | none =>
                  rw [hlk] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | some r0 =>
                  rw [hlk] at hrest
                  obtain ⟨p, hp, hpeq⟩ := lookupDynAssocWithArgs?_mem hlk
                  have hr0 := hbaseAll.2.1 p hp r0 hpeq
                  cases hty : r0.ty <;> simp only [hty] at hrest
                  case TraitObject =>
                    obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
                    simp only [TraitRefInv]
                    refine ⟨forIn_list_append_all (traitTypeArgs.drop 1)
                      (fun t => resolvePoly? T bundle env t true fuel') P
                      (fun x _ b hb => ihP env x true true true b henv hb)
                      [r0] (fun z hz => by simp at hz; subst hz; exact hr0) supTys hsup,
                      hmapAssocs r0 hr0, hP_Q r0 hr0⟩
                  all_goals (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env sp true true true rSelf henv hsp
                  cases hty : rSelf.ty <;> simp only [hty] at hrest
                  case TraitObject =>
                    obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
                    simp only [TraitRefInv]
                    refine ⟨forIn_list_append_all (traitTypeArgs.drop 1)
                      (fun t => resolvePoly? T bundle env t true fuel') P
                      (fun x _ b hb => ihP env x true true true b henv hb)
                      [rSelf] (fun z hz => by simp at hz; subst hz; exact hrSelf) supTys hsup,
                      hmapAssocs rSelf hrSelf, hP_Q rSelf hrSelf⟩
                  all_goals (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
      | ParentClause baseId cid tid pTypeArgs pConstArgs =>
        dsimp only at hdef
        obtain ⟨⟨baseTr, baseW⟩, hbase, hrest⟩ := except_bind_ok hdef
        have ⟨hbaseAll, hbaseW⟩ := ihTW env baseId baseTr baseW henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          split at hrest1
          · rename_i parentId _
            exact ihT _ parentId tr
              ⟨hbaseAll.1, hbaseAll.2, (fun _ h => by cases h),
               implArgsList_all hbaseW⟩ hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin baseTid assocTypes _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨trDef0, _, hrest00⟩ := except_bind_ok hrest
          rcases (show (∃ pid, resolveTraitRef? T bundle env pid fuel' = .ok tr) ∨ _ from by
            cases trDef0 with
            | BuiltinOrAuto _ _ parents _ _ _ =>
              dsimp only [bind, Except.bind, pure, Except.pure] at hrest00
              cases hp : parents[cid]? with
              | some pid => rw [hp] at hrest00; exact Or.inl ⟨pid, hrest00⟩
              | none => rw [hp] at hrest00; exact Or.inr hrest00
            | _ =>
              dsimp only [bind, Except.bind, pure, Except.pure] at hrest00
              exact Or.inr hrest00) with ⟨parentId, hpar⟩ | hrest0
          · exact ihT env parentId tr henv hpar
          · dsimp only at hrest0
            cases hbp : baseW.builtinParentsList[cid]? with
            | some pw =>
              rw [hbp] at hrest0; rcases pw with ⟨p, _⟩
              simp only [Except.ok.injEq] at hrest0; subst hrest0
              exact (builtinParentsList_all hbaseW _ (List.mem_of_getElem? hbp)).1
            | none =>
              rw [hbp] at hrest0; dsimp only at hrest0
              obtain ⟨⟨rTargetTys0, tysOk0⟩, hforPTys, hrest1⟩ := except_bind_ok hrest0
              have hrTys0 : ∀ r0 ∈ rTargetTys0, P r0 := by
                have hloopPT : ∀ (xs : List PolyTyId) (acc res : List ResolvedTy × Bool),
                    (∀ r0 ∈ acc.1, P r0) →
                    (forIn xs acc (fun pt s =>
                      match resolvePoly? T bundle env pt true fuel' with
                      | .ok rt => pure (ForInStep.yield (s.1 ++ [rt], s.2))
                      | .error _ => pure (ForInStep.yield (s.1, false))) : Except String _) = .ok res →
                    ∀ r0 ∈ res.1, P r0 := by
                  intro xs
                  induction xs with
                  | nil =>
                    intro acc res hacc hfor
                    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
                    subst res; exact hacc
                  | cons pt tl ihXs =>
                    intro acc res hacc hfor
                    simp only [List.forIn_cons, bind, Except.bind] at hfor
                    cases hrp : resolvePoly? T bundle env pt true fuel' with
                    | error _ =>
                      rw [hrp] at hfor; dsimp only [pure, Except.pure] at hfor
                      exact ihXs (acc.1, false) res hacc hfor
                    | ok rt =>
                      rw [hrp] at hfor; dsimp only [pure, Except.pure] at hfor
                      refine ihXs (acc.1 ++ [rt], acc.2) res (fun r0 hr0 => ?_) hfor
                      rcases List.mem_append.mp hr0 with hr0 | hr0
                      · exact hacc r0 hr0
                      · simp only [List.mem_singleton] at hr0; subst r0
                        exact ihP env pt true true true rt henv hrp
                exact hloopPT pTypeArgs ([], true) (rTargetTys0, tysOk0) (fun _ h0 => by cases h0) hforPTys
              obtain ⟨⟨mTargetConsts, constsOk⟩, _, hrest2⟩ := except_bind_ok hrest1
              dsimp only at hrest2
              by_cases hfb : ((!tysOk0 || rTargetTys0.isEmpty) &&
                  (((bundle.traits.find? (fun x => x.id == baseTid)).bind (fun x => x.langItem)) == some "PointeeTrait" ||
                   ((bundle.traits.find? (fun x => x.id == baseTid)).bind (fun x => x.langItem)) == some "DiscriminantKind")) = true
              · simp only [hfb, ↓reduceIte] at hrest2
                cases hfa : assocTypes.find? (fun p => p.1 == 0) with
                | some pr =>
                  rw [hfa] at hrest2; rcases pr with ⟨_, rAssoc⟩; dsimp only at hrest2
                  have hrAssoc : ∀ r0 ∈ [rAssoc], P r0 := by
                    intro r0 hr0; simp only [List.mem_singleton] at hr0; subst r0
                    exact hbaseAll _ (List.mem_of_find?_eq_some hfa)
                  by_cases hc : (true && constsOk && ![rAssoc].isEmpty) = true
                  · simp only [hc, ↓reduceIte] at hrest2
                    cases hrib : resolveBuiltinParentForTys? T bundle baseTid (some cid) tid [rAssoc] mTargetConsts _ fuel' _ with
                    | some rRes =>
                      rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst rRes
                      exact ihB baseTid (some cid) tid [rAssoc] mTargetConsts _ _ true tr hrAssoc hrib
                    | none =>
                      rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst tr
                      simp [TraitRefInv]
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hrest2
                    subst tr; simp [TraitRefInv]
                | none =>
                  rw [hfa] at hrest2; dsimp only at hrest2
                  by_cases hc : (tysOk0 && constsOk && !rTargetTys0.isEmpty) = true
                  · simp only [hc, ↓reduceIte] at hrest2
                    cases hrib : resolveBuiltinParentForTys? T bundle baseTid (some cid) tid rTargetTys0 mTargetConsts _ fuel' _ with
                    | some rRes =>
                      rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst rRes
                      exact ihB baseTid (some cid) tid rTargetTys0 mTargetConsts _ _ true tr hrTys0 hrib
                    | none =>
                      rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst tr
                      simp [TraitRefInv]
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hrest2
                    subst tr; simp [TraitRefInv]
              · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hrest2
                by_cases hc : (tysOk0 && constsOk && !rTargetTys0.isEmpty) = true
                · simp only [hc, ↓reduceIte] at hrest2
                  cases hrib : resolveBuiltinParentForTys? T bundle baseTid (some cid) tid rTargetTys0 mTargetConsts _ fuel' _ with
                  | some rRes =>
                    rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst rRes
                    exact ihB baseTid (some cid) tid rTargetTys0 mTargetConsts _ _ true tr hrTys0 hrib
                  | none =>
                    rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst tr
                    simp [TraitRefInv]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hrest2
                  subst tr; simp [TraitRefInv]
        | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
          · split at hrest <;> (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
        | NoopDestruct | UnknownDestruct =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
        | Dyn baseTid dynTys _ dynAssocs _ _ _ _ _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
          · split at hrest
            · cases hst : pTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                simp only [TraitRefInv]; exact hbaseAll
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; dsimp only at hrest
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [TraitRefInv]; exact hbaseAll
                    · simp [TraitRefInv]
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                    exact assocDestructInfo_toResolvedTraitRef_inv P Q _
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env sp true true true rSelf henv hsp
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [TraitRefInv]
                      refine ⟨fun x hx => ?_, hbaseAll.2⟩
                      simp only [List.mem_singleton] at hx; subst hx
                      cases hhd : dynTys[0]? with
                      | none => exact hrSelf
                      | some d0 => exact hbaseAll.1 d0 (List.mem_of_getElem? hhd)
                    · simp only [TraitRefInv]
                      exact ⟨fun z hz => by simp at hz; subst hz; exact hrSelf, (fun _ hx _ _ => by cases hx), hQ_nil⟩
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                    exact assocDestructInfo_toResolvedTraitRef_inv P Q _
            · cases hst : pTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                simp only [TraitRefInv]; exact hbaseAll
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; dsimp only at hrest
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [TraitRefInv]; exact hbaseAll
                    · simp [TraitRefInv]
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env sp true true true rSelf henv hsp
                  split at hrest
                  · obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    have hsupAll : ∀ x ∈ supTys, P x := by
                      refine forIn_list_append_all (pTypeArgs.drop 1)
                        (fun t => resolvePoly? T bundle env t true fuel') P
                        (fun x _ b hb => ihP env x true true true b henv hb) _ (fun z hz => ?_) supTys hsup
                      simp only [List.mem_singleton] at hz; subst hz
                      have hite : ∀ (b : Bool) (x y : ResolvedTy), P x → P y → P (if b = true then x else y) :=
                        fun b x y hx hy => by cases b <;> assumption
                      refine hite _ _ _ ?_ hrSelf
                      cases hhd : dynTys[0]? with
                      | none => exact hrSelf
                      | some d0 => exact hbaseAll.1 d0 (List.mem_of_getElem? hhd)
                    rcases ite_ok_mem hret with rfl | rfl
                    · simp only [TraitRefInv]; exact ⟨hsupAll, hbaseAll.2⟩
                    · simp only [TraitRefInv]; exact ⟨hsupAll, hmapAssocs rSelf hrSelf, hP_Q rSelf hrSelf⟩
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
      | Unsupported _ =>
        dsimp only at hdef; simp [throw, throwThe, MonadExceptOf.throw] at hdef
    · intro env id tr w henv h
      unfold resolveTraitRefWithParents? at h
      obtain ⟨trDef, _, hdef⟩ := except_bind_ok h
      cases trDef with
      | Clause depth cid _ =>
        dsimp only at hdef
        split at hdef
        · simp [throw, throwThe, MonadExceptOf.throw] at hdef
        · cases hget : env.traitArgs[cid]? with
          | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hdef
          | some tr0 =>
            simp only [hget, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdef
            rcases hdef with ⟨rfl, rfl⟩
            exact ⟨henv.2.1 tr0 (List.mem_of_getElem? hget), getD_empty_all henv.2.2.2 cid⟩
      | BuiltinOrAuto tid isNoop parents assocTypes pointeeSelfTy? isCopyClone =>
        dsimp only at hdef
        cases isNoop with
        | true =>
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdef
          rcases hdef with ⟨rfl, rfl⟩
          exact ⟨by simp [TraitRefInv], trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hdef
          have hall1 := hFilterAssocs env assocTypes henv
          have hParents : TraitParentWitnessAll (TraitRefInv P Q)
              (TraitParentWitness.ofBuiltin
                (match parents.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
                 | .ok ps => ps
                 | .error _ => [])) := by
            apply ofBuiltin_all
            cases hmap : parents.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
            | error _ => intro _ hm; cases hm
            | ok ps =>
              have hmapAll : ∀ (ids : List TraitRefId) (out : List (ResolvedTraitRef × TraitParentWitness)),
                  ids.mapM (resolveTraitRefWithParents? T bundle env · fuel') = .ok out →
                  ∀ q ∈ out, TraitRefInv P Q q.1 ∧ TraitParentWitnessAll (TraitRefInv P Q) q.2 := by
                intro ids
                induction ids with
                | nil =>
                  intro out hm _ hq
                  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
                  subst out; cases hq
                | cons hd tl ihIds =>
                  intro out hm q hq
                  simp only [List.mapM_cons, bind, Except.bind] at hm
                  cases hhd : resolveTraitRefWithParents? T bundle env hd fuel' with
                  | error _ => rw [hhd] at hm; cases hm
                  | ok pr =>
                    rw [hhd] at hm; dsimp only at hm
                    cases htl : tl.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
                    | error _ => rw [htl] at hm; cases hm
                    | ok tlPs =>
                      rw [htl] at hm
                      simp only [pure, Except.pure, Except.ok.injEq] at hm; subst out
                      rcases List.mem_cons.mp hq with rfl | hq
                      · exact ihTW env hd q.1 q.2 henv hhd
                      · exact ihIds tlPs htl q hq
              exact hmapAll parents ps hmap
          cases hps : pointeeSelfTy? with
          | none =>
            rw [hps] at hdef
            simp only [Except.ok.injEq, Prod.mk.injEq] at hdef
            rcases hdef with ⟨rfl, rfl⟩
            exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
          | some selfPolyTy =>
            rw [hps] at hdef; dsimp only at hdef
            split at hdef
            · split at hdef
              · split at hdef
                · split at hdef
                  · split at hdef
                    · rename_i rDisc hsc
                      obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hdef
                      rcases hdef with ⟨rfl, rfl⟩
                      refine ⟨by simp only [TraitRefInv]; intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _); exact hall1 p hp, hParents⟩
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at hdef; rcases hdef with ⟨rfl, rfl⟩
                      exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
                  · simp only [Except.ok.injEq, Prod.mk.injEq] at hdef; rcases hdef with ⟨rfl, rfl⟩
                    exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
                · simp only [Except.ok.injEq, Prod.mk.injEq] at hdef; rcases hdef with ⟨rfl, rfl⟩
                  exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
              · cases hmk : resolveMetaKind? T bundle env selfPolyTy fuel' with
                | error _ =>
                  rw [hmk] at hdef; simp only [Except.ok.injEq, Prod.mk.injEq] at hdef
                  rcases hdef with ⟨rfl, rfl⟩
                  exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
                | ok mk =>
                  rw [hmk] at hdef; dsimp only at hdef
                  split at hdef
                  · rename_i rMeta hsc
                    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
                    simp only [Except.ok.injEq, Prod.mk.injEq] at hdef
                    rcases hdef with ⟨rfl, rfl⟩
                    refine ⟨by simp only [TraitRefInv]; intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _); exact hall1 p hp, hParents⟩
                  · simp only [Except.ok.injEq, Prod.mk.injEq] at hdef; rcases hdef with ⟨rfl, rfl⟩
                    exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hdef; rcases hdef with ⟨rfl, rfl⟩
              exact ⟨by simp only [TraitRefInv]; exact hall1, hParents⟩
      | ParentClause baseId cid _ _ _ =>
        dsimp only at hdef
        obtain ⟨⟨baseTr, baseW⟩, hbase, hrest⟩ := except_bind_ok hdef
        have ⟨hbaseAll, hbaseW⟩ := ihTW env baseId baseTr baseW henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          split at hrest1
          · rename_i parentId _
            exact ihTW _ parentId tr w
              ⟨hbaseAll.1, hbaseAll.2, (fun _ h0 => by cases h0),
               implArgsList_all hbaseW⟩ hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin _ _ _ =>
          dsimp only at hrest
          obtain ⟨trDef0, _, hrest00⟩ := except_bind_ok hrest
          rcases (show (∃ pid, resolveTraitRefWithParents? T bundle env pid fuel' = .ok (tr, w)) ∨ _ from by
            cases trDef0 with
            | BuiltinOrAuto _ _ parents _ _ _ =>
              dsimp only [bind, Except.bind, pure, Except.pure] at hrest00
              cases hp : parents[cid]? with
              | some pid => rw [hp] at hrest00; exact Or.inl ⟨pid, hrest00⟩
              | none => rw [hp] at hrest00; exact Or.inr hrest00
            | _ =>
              dsimp only [bind, Except.bind, pure, Except.pure] at hrest00
              exact Or.inr hrest00) with ⟨parentId, hpar⟩ | hrest0
          · exact ihTW env parentId tr w henv hpar
          · dsimp only at hrest0
            cases hbp : baseW.builtinParentsList[cid]? with
            | some pw =>
              rw [hbp] at hrest0
              simp only [Except.ok.injEq] at hrest0; subst pw
              exact builtinParentsList_all hbaseW (tr, w) (List.mem_of_getElem? hbp)
            | none =>
              rw [hbp] at hrest0; dsimp only at hrest0
              obtain ⟨r0, hr0, hret⟩ := except_bind_ok hrest0
              simp only [Except.ok.injEq, Prod.mk.injEq] at hret
              rcases hret with ⟨rfl, rfl⟩
              exact ⟨ihT env id r0 henv hr0, trivial⟩
        | Dyn _ _ _ _ _ _ _ _ _ | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          obtain ⟨r0, hr0, hret⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          rcases hret with ⟨rfl, rfl⟩
          exact ⟨ihT env id r0 henv hr0, trivial⟩
      | ItemClause baseId assocId cid _ extraTys extraConsts extraTrs _ _ =>
        dsimp only at hdef
        obtain ⟨⟨baseTr, baseW⟩, hbase, hrest⟩ := except_bind_ok hdef
        have ⟨hbaseAll, hbaseW⟩ := ihTW env baseId baseTr baseW henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨⟨rExtraTrs, rExtraParents⟩, h3, hrest4⟩ := except_bind_ok hrest3
          have ⟨hExtraTrAll, hExtraPAll⟩ := hforTrsWP env extraTrs rExtraTrs rExtraParents henv h3
          split at hrest4
          · split at hrest4
            · rename_i clauseId _
              refine ihTW _ clauseId tr w ⟨?_, ?_, (fun _ h0 => by cases h0),
                appendTraitArgParents_all _ _ (implArgsList_all hbaseW) hExtraPAll⟩ hrest4
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.1 y hy
                · exact hforTys env extraTys rExtra henv h1 y hy
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.2 y hy
                · exact hExtraTrAll y hy
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
        | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          obtain ⟨r0, hr0, hret⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          rcases hret with ⟨rfl, rfl⟩
          exact ⟨ihT env id r0 henv hr0, trivial⟩
      | TraitImpl implId _ tArgs cArgs trArgs =>
        dsimp only at hdef
        obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hdef
        obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨⟨mTrs, mWs⟩, h3, hret⟩ := except_bind_ok hrest2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl⟩
        have ⟨hTrAll, hWAll⟩ := hforTrsWP env trArgs mTrs mWs henv h3
        exact ⟨by simp only [TraitRefInv]; exact ⟨hforTys env tArgs rTys henv h1, hTrAll⟩,
               ofImpl_all hWAll⟩
      | Unsupported _ =>
        dsimp only at hdef; simp [throw, throwThe, MonadExceptOf.throw] at hdef
      | SelfId _ | Dyn _ _ _ =>
        dsimp only at hdef
        obtain ⟨r0, hr0, hret⟩ := except_bind_ok hdef
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl⟩
        exact ⟨ihT env id r0 henv hr0, trivial⟩
    · intro env id allowPo needSelfTrees needNicheTree r henv h
      unfold resolvePoly? at h
      obtain ⟨pty, _, hpty⟩ := except_bind_ok h
      cases pty with
      | Int it =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Int it) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
      | Bool =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T .Bool true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
      | Char =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T IntType.charType true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
      | RawByte =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T rawByteTy true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
      | Never =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T neverTy false hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none false .plain _ none none hC_false (hM_none _) (hM_none _)
      | FnDef =>
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T unitTy true hpty
        exact hBasic _ _ false .none false .plain .unknown none none hC_false (hM_none _) (hM_none _)
      | FnPtr =>
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr .FnPtr) true hpty
        exact hBasic _ _ false .none false .plain .unknown none none hC_false (hM_none _) (hM_none _)
      | VTablePtr tid =>
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.VTablePtr ⟨mkName tid⟩)) true hpty
        exact hBasic _ _ false .none false .plain .unknown none none hC_false (hM_none _) (hM_none _)
      | Ref mutbl pointee =>
        dsimp only at hpty
        obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h1
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Ref mutbl rPt.pointee)) rPt.pointee.inhabited hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none _ .plain _ none none (hP_C rPt (ihP env pointee true false false rPt henv hrPt)) (hM_none _) (hM_none _)
      | RawPtr pointee =>
        dsimp only at hpty
        obtain ⟨mk, _, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h1
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Raw mk)) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none _ .plain _ none none (hC_tv env pointee henv) (hM_none _) (hM_none _)
      | PtrMetadata pointee =>
        dsimp only at hpty
        obtain ⟨mk, _, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h1
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none _ .plain _ none none (hC_tv env pointee henv) (hM_none _) (hM_none _)
      | DynMetadata pointee =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false .none _ .plain _ none none (hC_tv env pointee henv) (hM_none _) (hM_none _)
      | Box pointee alloc? =>
        dsimp only [bind, Except.bind] at hpty
        have hbox_finish : ∀ (allocCyc allocInhab : Bool) (allocKey? : Option NominalTyKey),
            C allocCyc →
            (do
              let rPt ← resolvePoly? T bundle env pointee true fuel' false false
              let r0 ← (do
                let some layout := Ty.layout? T (.Ptr (.Box rPt.pointee))
                  | throw s!"cannot compute layout for {repr (Ty.Ptr (.Box rPt.pointee))}"
                return ({ ty := .Ptr (.Box rPt.pointee), pointee := { layout := layout, inhabited := rPt.pointee.inhabited && allocInhab, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy))
              return { r0 with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }) = .ok r →
            P r := by
          intro allocCyc allocInhab allocKey? hcyc hrest
          obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hrest
          obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
          obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && allocInhab) hsr
          simp only [pure, Except.pure, Except.ok.injEq] at hrest2; subst hrest2
          exact hBasic _ _ false .none _ .plain _ none none
            (hC_or _ _ hcyc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
            (hM_none _) (hM_none _)
        cases alloc? with
        | none => exact hbox_finish false true none hC_false hpty
        | some allocId =>
          dsimp only at hpty
          cases ha : resolvePoly? T bundle env allocId allowPo fuel' false false with
          | error err =>
            rw [ha] at hpty
            have hthrow : ∀ {α : Type} (s : String), (throw s : Except String α) = Except.error s :=
              fun _ => rfl
            simp only [hthrow] at hpty
            by_cases hsw : err.startsWith "LayoutOracle missing entry" = true <;>
              (simp only [hsw, ↓reduceIte, Bool.false_eq_true] at hpty;
               repeat (first | exact False.elim (by cases hpty) | split at hpty))
          | ok rAlloc =>
            rw [ha] at hpty
            have hthrow : ∀ {α : Type} (s : String), (throw s : Except String α) = Except.error s :=
              fun _ => rfl
            simp only [hthrow, pure, Except.pure] at hpty
            have hAlloc := hP_C rAlloc (ihP env allocId allowPo false false rAlloc henv ha)
            cases hnk : rAlloc.nominalKey with
            | adt allocDeclId ts cs =>
              cases ts with
              | cons _ _ =>
                simp only [hnk, Bool.not_false, ↓reduceIte] at hpty
                split at hpty
                · split at hpty
                  · split at hpty
                    · split at hpty <;> cases hpty
                    · split at hpty <;> cases hpty
                  · cases hpty
                · cases hpty
              | nil =>
                cases cs with
                | cons _ _ =>
                  simp only [hnk, Bool.not_false, ↓reduceIte] at hpty
                  split at hpty
                  · split at hpty
                    · split at hpty
                      · split at hpty <;> cases hpty
                      · split at hpty <;> cases hpty
                    · cases hpty
                  · cases hpty
                | nil =>
                  cases hfa : findAdt? bundle allocDeclId with
                  | error _ =>
                    simp only [hnk, hfa, Bool.not_false, ↓reduceIte] at hpty
                    split at hpty
                    · split at hpty
                      · split at hpty
                        · split at hpty <;> cases hpty
                        · split at hpty <;> cases hpty
                      · cases hpty
                    · cases hpty
                  | ok aAdt =>
                    cases hga : aAdt.isGlobalAlloc with
                    | false =>
                      simp only [hnk, hfa, hga, Bool.not_false, ↓reduceIte] at hpty
                      split at hpty
                      · split at hpty
                        · split at hpty
                          · split at hpty <;> cases hpty
                          · split at hpty <;> cases hpty
                        · cases hpty
                      · cases hpty
                    | true =>
                      simp only [hnk, hfa, hga, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpty
                      cases hcs : rAlloc.isCycleStub with
                      | true =>
                        simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpty
                        rw [hcs] at hAlloc
                        split at hpty
                        · split at hpty
                          · split at hpty
                            · simp only [Bool.not_true] at hpty
                              obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                              obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                              obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                              simp only [Except.ok.injEq] at hrest2; subst hrest2
                              exact hBasic _ _ false .none _ .plain _ none none
                                (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                                (hM_none _) (hM_none _)
                            · split at hpty
                              · cases hpty
                              · obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                                obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                                obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                                simp only [Except.ok.injEq] at hrest2; subst hrest2
                                exact hBasic _ _ false .none _ .plain _ none none
                                  (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                                  (hM_none _) (hM_none _)
                          · obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                            obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                            obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                            simp only [Except.ok.injEq] at hrest2; subst hrest2
                            exact hBasic _ _ false .none _ .plain _ none none
                              (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                              (hM_none _) (hM_none _)
                        · obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                          obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                          obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                          simp only [Except.ok.injEq] at hrest2; subst hrest2
                          exact hBasic _ _ false .none _ .plain _ none none
                            (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                            (hM_none _) (hM_none _)
                      | false =>
                        simp only [hcs, Bool.not_false, ↓reduceIte] at hpty
                        rw [hcs] at hAlloc
                        by_cases hlay : (rAlloc.pointee.layout != .Sized Specr.Size.ZERO Specr.Align.ONE ||
                            !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
                            rAlloc.pointee.unsafe_cells != .Sized []) = true
                        · simp only [hlay, ↓reduceIte] at hpty
                          split at hpty
                          · split at hpty
                            · split at hpty
                              · split at hpty <;> cases hpty
                              · split at hpty <;> cases hpty
                            · cases hpty
                          · cases hpty
                        · simp only [hlay, Bool.false_eq_true, ↓reduceIte] at hpty
                          split at hpty
                          · split at hpty
                            · split at hpty
                              · simp only [Bool.not_true] at hpty
                                obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                                obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                                obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                                simp only [Except.ok.injEq] at hrest2; subst hrest2
                                exact hBasic _ _ false .none _ .plain _ none none
                                  (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                                  (hM_none _) (hM_none _)
                              · split at hpty
                                · cases hpty
                                · obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                                  obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                                  obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                                  simp only [Except.ok.injEq] at hrest2; subst hrest2
                                  exact hBasic _ _ false .none _ .plain _ none none
                                    (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                                    (hM_none _) (hM_none _)
                            · obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                              obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                              obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                              simp only [Except.ok.injEq] at hrest2; subst hrest2
                              exact hBasic _ _ false .none _ .plain _ none none
                                (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                                (hM_none _) (hM_none _)
                          · obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
                            obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
                            obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && rAlloc.pointee.inhabited) hsr
                            simp only [Except.ok.injEq] at hrest2; subst hrest2
                            exact hBasic _ _ false .none _ .plain _ none none
                              (hC_or _ _ hAlloc (hP_C rPt (ihP env pointee true false false rPt henv hrPt)))
                              (hM_none _) (hM_none _)
            | _ =>
              simp only [hnk, Bool.not_false, ↓reduceIte] at hpty
              split at hpty
              · split at hpty
                · split at hpty
                  · split at hpty <;> cases hpty
                  · split at hpty <;> cases hpty
                · cases hpty
              · cases hpty
      | Array elem count =>
        dsimp only [bind, Except.bind] at hpty
        obtain ⟨mCount, _, hrest1⟩ := except_bind_ok hpty
        split at hrest1
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        · obtain ⟨rElem, hrElem, hrest2⟩ := except_bind_ok hrest1
          have hrElem' := ihP env elem (allowPo || mCount == 0) needSelfTrees needNicheTree rElem henv hrElem
          have hElem := hP_C rElem hrElem'
          have hElemM := hP_M rElem hrElem'
          cases hlay : (Ty.Array rElem.ty mCount).layout? T with
          | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some lay =>
            rw [hlay] at hrest2
            cases lay with
            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | Sized arrSz arrAl =>
              dsimp only at hrest2
              split at hrest2
              · simp [throw, throwThe, MonadExceptOf.throw] at hrest2
              · cases hl2 : rElem.pointee.layout with
                | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hl2, throw, throwThe, MonadExceptOf.throw] at hrest2
                | Sized _ _ =>
                  rw [hl2] at hrest2; dsimp only at hrest2
                  cases huc : rElem.pointee.unsafe_cells with
                  | Slice _ | TraitObject | Tuple _ _ => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest2
                  | Sized _ =>
                    rw [huc] at hrest2; simp only [pure, Except.pure, Except.ok.injEq] at hrest2; subst hrest2
                    exact hBasic _ _ _ _ _ _ _ _ _ hElem hElemM.1 hElemM.2
      | Slice elem =>
        dsimp only at hpty
        obtain ⟨rElem, hrElem, hrest1⟩ := except_bind_ok hpty
        have hrElem' := ihP env elem allowPo needSelfTrees false rElem henv hrElem
        have hElem := hP_C rElem hrElem'
        have hElemM := hP_M rElem hrElem'
        cases hlay : (Ty.Slice rElem.ty).layout? T with
        | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest1
        | some lay =>
          rw [hlay] at hrest1; dsimp only at hrest1
          cases huc : rElem.pointee.unsafe_cells with
          | Slice _ | TraitObject | Tuple _ _ => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest1
          | Sized _ =>
            rw [huc] at hrest1; simp only [pure, Except.pure, Except.ok.injEq] at hrest1; subst hrest1
            exact hBasic _ _ _ .none _ _ _ _ _ hElem hElemM.1 hElemM.2
      | Pattern base patOpt =>
        dsimp only at hpty
        obtain ⟨rBase, hrBase, hrest⟩ := except_bind_ok hpty
        have hBase := ihP env base allowPo needSelfTrees needNicheTree rBase henv hrBase
        cases patOpt with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
          exact hUpd rBase rBase.ty rBase.pointee rBase.nicheTree rBase.poTree _ rfl hBase
        | some _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
          exact hUpd rBase _ _ rBase.nicheTree rBase.poTree _ rfl hBase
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
            · simp only [pure, Except.pure, Except.ok.injEq] at hpty; subst hpty
              exact hUpd r0 r0.ty r0.pointee _ _ r0.nominalKey rfl (henv.1 r0 (List.mem_of_getElem? hget))
      | DynTrait tid polyAssocs isFreeze isUnpin assocTraitArgs =>
        dsimp only at hpty
        obtain ⟨⟨dynAssocs, dynAssocDestructs, rawValKeys, assocCyc⟩, hforA, hret⟩ := except_bind_ok hpty
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        have hloop : ∀ (xs : List (Nat × Nat × List Nat × Option PolyTyId))
            (accDa : List (Nat × Nat × List Nat × Option DynAssocVal))
            (accDd : List (Nat × Nat × List Nat × AssocDestructInfo))
            (accVk : List NominalTyKey) (accCyc : Bool),
            C accCyc →
            (∀ p ∈ accDa, ∀ v, p.2.2.2 = some v → ∃ r0, P r0 ∧ v = r0.toDynAssocVal) →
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
            C resCyc ∧ ∀ p ∈ resDa, ∀ v, p.2.2.2 = some v → ∃ r0, P r0 ∧ v = r0.toDynAssocVal := by
          intro xs
          induction xs with
          | nil =>
            intro accDa accDd accVk accCyc hacc hda resDa resDd resVk resCyc hfor
            simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
            rcases hfor with ⟨rfl, _, _, rfl⟩
            exact ⟨hacc, hda⟩
          | cons hd tl ih =>
            intro accDa accDd accVk accCyc hacc hda resDa resDd resVk resCyc hfor
            simp only [List.forIn_cons, bind, Except.bind] at hfor
            have hstep_some : ∀ (r1 : ResolvedTy) (hr1 : P r1),
                ∀ p ∈ accDa ++ [(hd.1, hd.2.1, hd.2.2.1, some r1.toDynAssocVal)],
                  ∀ v, p.2.2.2 = some v → ∃ r0, P r0 ∧ v = r0.toDynAssocVal := by
              intro r1 hr1 p hp v hv
              rcases List.mem_append.mp hp with hp | hp
              · exact hda p hp v hv
              · simp only [List.mem_singleton] at hp; subst hp
                simp only [Option.some.injEq] at hv
                exact ⟨r1, hr1, hv.symm⟩
            have hstep_none :
                ∀ p ∈ accDa ++ [(hd.1, hd.2.1, hd.2.2.1, (none : Option DynAssocVal))],
                  ∀ v, p.2.2.2 = some v → ∃ r0, P r0 ∧ v = r0.toDynAssocVal := by
              intro p hp v hv
              rcases List.mem_append.mp hp with hp | hp
              · exact hda p hp v hv
              · simp only [List.mem_singleton] at hp; subst hp; cases hv
            cases hpt? : hd.2.2.2 with
            | none =>
              rw [hpt?] at hfor; dsimp only at hfor
              exact ih _ _ _ _ hacc hstep_none resDa resDd resVk resCyc hfor
            | some pty =>
              rw [hpt?] at hfor; dsimp only at hfor
              cases h1 : resolvePoly? T bundle env pty false fuel' with
              | ok r1 =>
                have hr1 := ihP env pty false true true r1 henv h1
                have hcs1 := hP_C r1 hr1
                simp only [h1, Option.map_some] at hfor
                cases hc : r1.isCycleStub <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at hfor
                · exact ih _ _ _ _ hacc (hstep_some r1 hr1) resDa resDd resVk resCyc hfor
                · rw [hc] at hcs1
                  exact ih _ _ _ _ hcs1 (hstep_some r1 hr1) resDa resDd resVk resCyc hfor
              | error _ =>
                cases h2 : resolvePoly? T bundle env pty true fuel' with
                | ok r2 =>
                  have hr2 := ihP env pty true true true r2 henv h2
                  have hcs2 := hP_C r2 hr2
                  simp only [h1, h2, Option.map_some] at hfor
                  cases hc : r2.isCycleStub <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at hfor
                  · exact ih _ _ _ _ hacc (hstep_some r2 hr2) resDa resDd resVk resCyc hfor
                  · rw [hc] at hcs2
                    exact ih _ _ _ _ hcs2 (hstep_some r2 hr2) resDa resDd resVk resCyc hfor
                | error _ =>
                  simp only [h1, h2, Option.map_none] at hfor
                  exact ih _ _ _ _ hacc hstep_none resDa resDd resVk resCyc hfor
        obtain ⟨hcyc, hda⟩ := hloop polyAssocs [] [] [] false hC_false (fun _ hp => by cases hp)
          dynAssocs dynAssocDestructs rawValKeys assocCyc hforA
        cases hdem : bundle.dynExtraMarkers.find? (·.1 == id) with
        | none =>
          exact hDyn ⟨mkName tid⟩ _ assocCyc dynAssocs dynAssocDestructs _ rawValKeys none none
            hcyc (hM_none isUnpin) (hM_none isUnpin) hda
        | some val =>
          rcases val with ⟨_, ru, ruu⟩
          exact hDyn ⟨mkName tid⟩ _ assocCyc dynAssocs dynAssocDestructs _ rawValKeys
            (normRawMarker? isUnpin (some ru)) (normRawMarker? isUnpin (some ruu))
            hcyc (hM_norm isUnpin (some ru)) (hM_norm isUnpin (some ruu)) hda
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        dsimp only [bind, Except.bind] at hpty
        obtain ⟨resolvedRef, htr, hrest⟩ := except_bind_ok hpty
        have htrAll := ihT env trId resolvedRef henv htr
        cases resolvedRef with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at htrAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          split at hrest1
          · obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
            obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨⟨rExtraTrs, rExtraParents⟩, h3, hrec⟩ := except_bind_ok hrest3
            have ⟨hExtraTrAll, hExtraPAll⟩ := hforTrsWP env extraTrs rExtraTrs rExtraParents henv h3
            have hImplPAll : ∀ w0 ∈ extractDirectImplTrParents T bundle env trId implId implTrs fuel',
                TraitParentWitnessAll (TraitRefInv P Q) w0 := by
              cases hfuel' : fuel' with
              | zero => intro _ hm; simp [extractDirectImplTrParents] at hm
              | succ f'' =>
                unfold extractDirectImplTrParents
                cases hext : resolveTraitRefWithParents? T bundle env trId f'' with
                | error _ => intro _ hm; cases hm
                | ok pr =>
                  rcases pr with ⟨tr', w'⟩
                  cases tr' with
                  | Impl _ _ _ _ =>
                    dsimp only
                    split
                    · exact implArgsList_all
                        ((ih f'' (by omega)).2.2.1 env trId _ w' henv hext).2
                    · intro _ hm; cases hm
                  | _ => intro _ hm; cases hm
            refine ihP _ _ allowPo needSelfTrees needNicheTree r
              ⟨?_, ?_, (fun _ h0 => by cases h0),
               appendTraitArgParents_all _ _ hImplPAll hExtraPAll⟩ hrec
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact htrAll.1 y hy
              · exact hforTys env extraTys rExtra henv h1 y hy
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact htrAll.2 y hy
              · exact hExtraTrAll y hy
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin _ assocTypes _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at htrAll
          cases hf : assocTypes.find? (fun p => p.1 == assocId) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
              exact hUpd p.2 p.2.ty p.2.pointee _ _ p.2.nominalKey rfl (htrAll p (List.mem_of_find?_eq_some hf))
        | Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          dsimp only at hrest
          simp only [TraitRefInv] at htrAll
          cases hf : lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            obtain ⟨r0, _⟩ := p
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
              obtain ⟨q, hq, hqeq⟩ := lookupDynAssocWithArgsKey?_mem hf
              exact hUpd r0 r0.ty r0.pointee _ _ _ rfl (htrAll.2.1 q hq r0 hqeq)
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
          simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | Adt declId tArgs cArgs trArgs =>
        dsimp only at hpty
        obtain ⟨adt, _, hrest1⟩ := except_bind_ok hpty
        obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨mConsts, _, hrest3⟩ := except_bind_ok hrest2
        obtain ⟨⟨rTraits, rTrParents⟩, hforTr, hrest4⟩ := except_bind_ok hrest3
        have hrTysAll : ∀ x ∈ rTys, P x := by
          refine forIn_list_append_zipIdx_step tArgs.zipIdx _ P
            (fun p acc st _ hst => ?_) [] (fun _ h => by cases h) rTys hforT
          rcases p with ⟨x, idx⟩
          dsimp only at hst
          cases hr : resolvePoly? T bundle env x (allowPo || !adtUsesTypeVarByValue bundle adt idx) fuel'
              (needSelfTrees && bundle.hasPointeeOnly &&
                adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true with
          | ok r0 =>
            rw [hr] at hst
            simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hst
            exact ⟨r0, ihP env x _ _ true r0 henv hr, hst.symm⟩
          | error err =>
            rw [hr] at hst
            dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hst
            split at hst
            · split at hst <;> cases hst
            · cases hst
        have ⟨hrTrAll, hrTrPAll⟩ := hforTrsWP env trArgs rTraits rTrParents henv hforTr
        cases hk : adt.kind with
        | Alias inner =>
          rw [hk] at hrest4; dsimp only at hrest4
          exact ihP _ inner allowPo needSelfTrees needNicheTree r
            ⟨hrTysAll, hrTrAll, (fun _ h0 => by cases h0), normTraitArgParents_all hrTrPAll⟩ hrest4
        | Struct _ | Union _ | Enum _ | Opaque =>
          rw [hk] at hrest4; dsimp only at hrest4
          have hIteThrow : ∀ {α : Type} {c : Prop} [Decidable c] {s : String}
              {k1 : Unit → Except String α} {k2 : Except String α} {v : α},
              (if c then (throw s >>= k1) else k2) = .ok v → k2 = .ok v := by
            intro α c _ s k1 k2 v h0
            by_cases hc : c
            · simp only [hc, ↓reduceIte] at h0; cases h0
            · simp only [hc, ↓reduceIte] at h0; exact h0
          replace hrest4 := hIteThrow hrest4
          cases hlook : bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee))
              rTraits (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
              (normDynAssocs (rTys.map (·.dynAssocs)))
              (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
              (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
              (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
          | none =>
            rw [hlook] at hrest4; dsimp only at hrest4
            replace hrest4 := hIteThrow hrest4
            obtain ⟨_, _, hrest4⟩ := except_bind_ok hrest4
            by_cases hfg : fuel' >= 61
            · simp only [hfg, ↓reduceIte] at hrest4
              obtain ⟨_, _, hrest4⟩ := except_bind_ok hrest4
              split at hrest4 <;> cases hrest4
            · simp only [hfg, ↓reduceIte] at hrest4
              split at hrest4 <;> cases hrest4
          | some entry =>
            rw [hlook] at hrest4; dsimp only at hrest4
            have hentry := hC_entry entry (oracle_lookup?_mem hlook)
            have hcs := hC_or _ _ (hC_or _ _ hentry.1 hentry.2) (hC_any rTys hrTysAll)
            replace hrest4 := hIteThrow hrest4
            cases hpi : entry.pointeeInfo with
            | none => rw [hpi] at hrest4; cases hrest4
            | some pi =>
              rw [hpi] at hrest4; dsimp only at hrest4
              have hIteOk : ∀ {c : Prop} [Decidable c] {a b : Except String ResolvedTy},
                  (a = .ok r → P r) → (b = .ok r → P r) → (if c then a else b) = .ok r → P r := by
                intro c _ a b ha hb h0
                by_cases hc : c
                · simp only [hc, ↓reduceIte] at h0; exact ha h0
                · simp only [hc, ↓reduceIte] at h0; exact hb h0
              refine hIteOk (fun h0 => ?_) (fun h0 => ?_) hrest4
              · obtain ⟨poTree, _, hret⟩ := except_bind_ok h0
                simp only [pure, Except.pure, Except.ok.injEq] at hret; subst r
                exact hBasic entry.monoTy pi entry.pointeeOnly _ _ poTree _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
              · refine hIteOk (fun h1 => ?_) (fun h1 => ?_) h0
                · obtain ⟨poTree, _, hret⟩ := except_bind_ok h1
                  simp only [pure, Except.pure, Except.ok.injEq] at hret; subst r
                  exact hBasic entry.monoTy pi entry.pointeeOnly _ _ poTree _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                · refine hIteOk (fun h2 => ?_) (fun h2 => ?_) h1
                  · refine hIteOk (fun h3 => ?_) (fun h3 => ?_) h2
                    · cases hhd : rTys.head? with
                      | some _ =>
                        rw [hhd] at h3; dsimp only at h3
                        obtain ⟨poTree, _, hret⟩ := except_bind_ok h3
                        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst r
                        exact hBasic entry.monoTy pi entry.pointeeOnly _ _ poTree _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                      | none =>
                        rw [hhd] at h3; dsimp only at h3
                        obtain ⟨poTree, _, hret⟩ := except_bind_ok h3
                        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst r
                        exact hBasic entry.monoTy pi entry.pointeeOnly _ _ poTree _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                    · (repeat' obtain ⟨_, _, h3⟩ := except_bind_ok h3)
                      simp only [pure, Except.pure, Except.ok.injEq] at h3; subst r
                      exact hBasic entry.monoTy pi entry.pointeeOnly _ _ _ _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                  · obtain ⟨poTree, _, hret⟩ := except_bind_ok h2
                    simp only [pure, Except.pure, Except.ok.injEq] at hret; subst r
                    exact hBasic entry.monoTy pi entry.pointeeOnly _ _ poTree _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
      | Unsupported _ =>
        dsimp only at hpty; simp [throw, throwThe, MonadExceptOf.throw] at hpty

/-! ## Section 3: Cycle-Stub Freedom Preservation -/

private theorem traitRefInv_true_iff (P : ResolvedTy → Prop) :
    ∀ tr : ResolvedTraitRef, TraitRefInv P (fun _ _ => True) tr ↔ TraitRefAllTy P tr
  | .Impl _ _ _ _ => by
    simp only [TraitRefInv, TraitRefAllTy]
    exact ⟨fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_true_iff P x).mp (htr x hx)⟩,
           fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_true_iff P x).mpr (htr x hx)⟩⟩
  | .Builtin _ _ _ => by simp only [TraitRefInv, TraitRefAllTy]
  | .Dyn _ _ _ _ _ _ _ _ _ => by
    simp only [TraitRefInv, TraitRefAllTy, and_true]
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => by
    simp only [TraitRefInv, TraitRefAllTy]

private theorem envInv_true_of_noCycleStubs {env : MonoEnv} (h : EnvNoCycleStubs env) :
    EnvInv (fun r => r.isCycleStub = false) (fun _ _ => True) env :=
  ⟨h.1, fun tr htr => (traitRefInv_true_iff _ tr).mpr (h.2.1 tr htr),
        fun tr htr => (traitRefInv_true_iff _ tr).mpr (h.2.2.1 tr htr),
        fun w hw => (traitParentWitnessAll_iff (traitRefInv_true_iff _) w).mpr (h.2.2.2 w hw)⟩

theorem EnvNoCycleStubs.empty : EnvNoCycleStubs { tyArgs := [], constArgs := [], traitArgs := [] } :=
  EnvNoCycleStubs.of_empty_parents rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)

private theorem resolvePoly?_noCycleStubs_aux (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (fuel : Nat) :
    (∀ env id tr,
      EnvNoCycleStubs env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefInv (fun r => r.isCycleStub = false) (fun _ _ => True) tr) ∧
    (∀ env id tr w,
      EnvNoCycleStubs env →
      resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w) →
      TraitRefInv (fun r => r.isCycleStub = false) (fun _ _ => True) tr ∧
        TraitParentWitnessAll (TraitRefInv (fun r => r.isCycleStub = false) (fun _ _ => True)) w) ∧
    (∀ env id allowPo needSelfTrees needNicheTree r,
      EnvNoCycleStubs env →
      resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r →
      r.isCycleStub = false) := by
  have h := resolvePoly?_inv_aux T bundle (fun r => r.isCycleStub = false) (fun _ _ => True)
    (fun b => b = false) (fun _ _ => True)
    trivial (fun _ _ => trivial) (fun _ hr => hr) (fun _ _ => ⟨trivial, trivial⟩) rfl
    (fun a b ha hb => by simp [ha, hb]) hOracle (fun _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ hcs _ _ => hcs)
    (fun _ _ _ _ _ _ _ _ _ hcyc _ _ _ => hcyc)
    (fun _ _ _ _ _ _ _ hr => hr)
    (fun _ _ _ _ v _ => by cases v; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl) fuel
  exact ⟨fun env id tr hEnv => h.2.1 env id tr (envInv_true_of_noCycleStubs hEnv),
         fun env id tr w hEnv => h.2.2.1 env id tr w (envInv_true_of_noCycleStubs hEnv),
         fun env id allowPo nst nnt r hEnv => h.2.2.2 env id allowPo nst nnt r (envInv_true_of_noCycleStubs hEnv)⟩

theorem resolvePoly?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (needSelfTrees needNicheTree : Bool)
    (r : ResolvedTy)
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.isCycleStub = false :=
  (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).2.2 env id allowPo needSelfTrees needNicheTree r hEnv h

theorem resolveTraitRef?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef)
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    TraitRefAllTy (fun r => r.isCycleStub = false) tr :=
  (traitRefInv_true_iff _ tr).mp <|
    (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).1 env id tr hEnv h

theorem resolveTraitRefWithParents?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef) (w : TraitParentWitness)
    (h : resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w)) :
    TraitRefAllTy (fun r => r.isCycleStub = false) tr ∧
      TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w := by
  have ⟨h1, h2⟩ := (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).2.1 env id tr w hEnv h
  exact ⟨(traitRefInv_true_iff _ tr).mp h1,
         (traitParentWitnessAll_iff (traitRefInv_true_iff _) w).mp h2⟩

theorem resolveTraitRefsWithParents?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (ids : List TraitRefId) (fuel : Nat)
    (rTrs : List ResolvedTraitRef) (rParents : List TraitParentWitness)
    (h : resolveTraitRefsWithParents? T bundle env ids fuel = .ok (rTrs, rParents)) :
    (∀ tr ∈ rTrs, TraitRefAllTy (fun r => r.isCycleStub = false) tr) ∧
      (∀ w ∈ rParents, TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w) := by
  unfold resolveTraitRefsWithParents? at h
  obtain ⟨pairs, hmap, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨rfl, rfl⟩
  have hmapAll : ∀ (xs : List TraitRefId) (ps : List (ResolvedTraitRef × TraitParentWitness)),
      xs.mapM (resolveTraitRefWithParents? T bundle env · fuel) = .ok ps →
      ∀ q ∈ ps, TraitRefAllTy (fun r => r.isCycleStub = false) q.1 ∧
        TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) q.2 := by
    intro xs
    induction xs with
    | nil =>
      intro ps hm _ hq
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
      subst ps; cases hq
    | cons hd tl ih =>
      intro ps hm q hq
      simp only [List.mapM_cons, bind, Except.bind] at hm
      cases hhd : resolveTraitRefWithParents? T bundle env hd fuel with
      | error _ => rw [hhd] at hm; cases hm
      | ok pr =>
        rw [hhd] at hm; dsimp only at hm
        cases htl : tl.mapM (resolveTraitRefWithParents? T bundle env · fuel) with
        | error _ => rw [htl] at hm; cases hm
        | ok tlPs =>
          rw [htl] at hm
          simp only [pure, Except.pure, Except.ok.injEq] at hm; subst ps
          rcases List.mem_cons.mp hq with rfl | hq
          · exact resolveTraitRefWithParents?_noCycleStubs T bundle hOracle env hEnv hd fuel q.1 q.2 hhd
          · exact ih tlPs htl q hq
  have hpairs := hmapAll ids pairs hmap
  refine ⟨?_, normTraitArgParents_all ?_⟩
  · intro tr htr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    exact (hpairs q hq).1
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact (hpairs q hq).2

/-! ## Section 4: Canonical `dyn` Key Normalization and Propositional `BEq` Equality -/

private theorem normDynAssocArgKeys_idem (xs : List (Option DynTraitArgKey)) :
    normDynAssocArgKeys (normDynAssocArgKeys xs) = normDynAssocArgKeys xs := by
  unfold normDynAssocArgKeys
  cases h : xs.all Option.isNone <;> simp [h]

private theorem normDynAssocValKeys_idem (xs : List NominalTyKey) :
    normDynAssocValKeys (normDynAssocValKeys xs) = normDynAssocValKeys xs := by
  unfold normDynAssocValKeys
  cases h : xs.all (· == .unknown) <;> simp [h]

private theorem normRawMarker?_ne_some (u : Bool) (x : Option Bool) :
    normRawMarker? u x ≠ some u := by
  cases x with
  | none => intro h; cases h
  | some b => cases u <;> cases b <;> simp [normRawMarker?]

private theorem optBool_eq_of_getD_eq_ne_some {u : Bool} {a b : Option Bool}
    (ha : a ≠ some u) (hb : b ≠ some u) (h : a.getD u = b.getD u) : a = b := by
  cases u <;> cases a <;> cases b <;> simp_all

theorem dynAssocListDynKeysNorm_iff
    {xs : List (Nat × Nat × List Nat × Option DynAssocVal)} :
    DynAssocListDynKeysNorm xs ↔ ∀ p ∈ xs, ∀ v, p.2.2.2 = some v → DynAssocValDynKeysNorm v := by
  induction xs with
  | nil => exact ⟨(fun _ _ hp => nomatch hp), fun _ => trivial⟩
  | cons hd tl ih =>
    constructor
    · rintro ⟨hhd, htl⟩ p hp v hv
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hv] at hhd; exact hhd
      · exact ih.mp htl p hp v hv
    · intro hall
      refine ⟨?_, ih.mpr fun p hp => hall p (List.Mem.tail _ hp)⟩
      cases h : hd.2.2.2 with
      | none => trivial
      | some v => exact hall hd (List.Mem.head _) v h

private theorem traitRefInv_dynKeysNorm_iff :
    ∀ tr : ResolvedTraitRef,
      TraitRefInv ResolvedTyDynKeysNorm
        (fun ak vk => normDynAssocArgKeys ak = ak ∧ normDynAssocValKeys vk = vk) tr ↔
      TraitRefDynKeysNorm tr
  | .Impl _ _ _ _ => by
    simp only [TraitRefInv, TraitRefDynKeysNorm]
    exact ⟨fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_dynKeysNorm_iff x).mp (htr x hx)⟩,
           fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_dynKeysNorm_iff x).mpr (htr x hx)⟩⟩
  | .Builtin _ _ _ => by simp only [TraitRefInv, TraitRefDynKeysNorm]
  | .Dyn _ _ _ _ _ _ _ _ _ => by simp only [TraitRefInv, TraitRefDynKeysNorm]
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => by
    simp only [TraitRefInv, TraitRefDynKeysNorm]

private theorem envInv_dynKeysNorm_of {env : MonoEnv} (h : EnvDynKeysNorm env) :
    EnvInv ResolvedTyDynKeysNorm
      (fun ak vk => normDynAssocArgKeys ak = ak ∧ normDynAssocValKeys vk = vk) env :=
  ⟨h.1, fun tr htr => (traitRefInv_dynKeysNorm_iff tr).mpr (h.2.1 tr htr),
        fun tr htr => (traitRefInv_dynKeysNorm_iff tr).mpr (h.2.2.1 tr htr),
        fun w hw => (traitParentWitnessAll_iff traitRefInv_dynKeysNorm_iff w).mpr (h.2.2.2.1 w hw)⟩

theorem EnvDynKeysNorm.empty : EnvDynKeysNorm { tyArgs := [], constArgs := [], traitArgs := [] } :=
  EnvDynKeysNorm.of_empty_parents rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)

private theorem resolvePoly?_dynKeysNorm_aux (T : Type) [Target T] (bundle : PolyBundle)
    (fuel : Nat) :
    (∀ env id tr,
      EnvDynKeysNorm env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefDynKeysNorm tr) ∧
    (∀ env id tr w,
      EnvDynKeysNorm env →
      resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w) →
      TraitRefDynKeysNorm tr ∧ TraitParentWitnessAll TraitRefDynKeysNorm w) ∧
    (∀ env id allowPo needSelfTrees needNicheTree r,
      EnvDynKeysNorm env →
      resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r →
      ResolvedTyDynKeysNorm r) := by
  have h := resolvePoly?_inv_aux T bundle ResolvedTyDynKeysNorm
    (fun ak vk => normDynAssocArgKeys ak = ak ∧ normDynAssocValKeys vk = vk)
    (fun _ => True) (fun u x => x ≠ some u)
    ⟨rfl, rfl⟩ (fun _ hr => ⟨hr.1, hr.2.1⟩) (fun _ _ => trivial)
    (fun _ hr => ⟨hr.2.2.1, hr.2.2.2.1⟩) trivial (fun _ _ _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => by cases h) normRawMarker?_ne_some
    (fun _ _ _ _ _ _ _ _ _ _ hru hruu => ⟨rfl, rfl, hru, hruu, trivial⟩)
    (fun _ _ _ da _ rawAk rawVk _ _ _ hru hruu hda =>
      ⟨normDynAssocArgKeys_idem rawAk, normDynAssocValKeys_idem rawVk, hru, hruu,
       dynAssocListDynKeysNorm_iff.mpr fun p hp v hv => by
         obtain ⟨r0, hr0, rfl⟩ := hda p hp v hv
         exact hr0⟩)
    (fun r _ _ _ _ _ hunpin hr =>
      ⟨hr.1, hr.2.1, hunpin ▸ hr.2.2.1, hunpin ▸ hr.2.2.2.1, hr.2.2.2.2⟩)
    (fun _ hr p hp v hv => by
      have hvn := dynAssocListDynKeysNorm_iff.mp hr.2.2.2.2 p hp v hv
      cases v; exact hvn)
    (fun _ _ _ rawAk rawVk _ _ _ hru hruu =>
      ⟨normDynAssocArgKeys_idem rawAk, normDynAssocValKeys_idem rawVk, hru, hruu, trivial⟩) fuel
  exact ⟨fun env id tr hEnv htr =>
           (traitRefInv_dynKeysNorm_iff tr).mp (h.2.1 env id tr (envInv_dynKeysNorm_of hEnv) htr),
         fun env id tr w hEnv htw =>
           have ⟨h1, h2⟩ := h.2.2.1 env id tr w (envInv_dynKeysNorm_of hEnv) htw
           ⟨(traitRefInv_dynKeysNorm_iff tr).mp h1,
            (traitParentWitnessAll_iff traitRefInv_dynKeysNorm_iff w).mp h2⟩,
         fun env id allowPo nst nnt r hEnv hr =>
           h.2.2.2 env id allowPo nst nnt r (envInv_dynKeysNorm_of hEnv) hr⟩

theorem resolvePoly?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (needSelfTrees needNicheTree : Bool)
    (r : ResolvedTy)
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    ResolvedTyDynKeysNorm r :=
  (resolvePoly?_dynKeysNorm_aux T bundle fuel).2.2 env id allowPo needSelfTrees needNicheTree r hEnv h

theorem resolveTraitRef?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef)
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    TraitRefDynKeysNorm tr :=
  (resolvePoly?_dynKeysNorm_aux T bundle fuel).1 env id tr hEnv h

theorem resolveTraitRefWithParents?_dynKeysNorm_and_shape (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef) (w : TraitParentWitness)
    (h : resolveTraitRefWithParents? T bundle env id fuel = .ok (tr, w)) :
    TraitRefDynKeysNorm tr ∧ TraitParentWitnessAll TraitRefDynKeysNorm w ∧ TraitWitnessShape tr w :=
  have ⟨h1, h2⟩ := (resolvePoly?_dynKeysNorm_aux T bundle fuel).2.1 env id tr w hEnv h
  ⟨h1, h2, resolveTraitRefWithParents?_shape T bundle fuel env id tr w hEnv.2.2.2.2 h⟩

theorem resolveTraitRefsWithParents?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (ids : List TraitRefId) (fuel : Nat)
    (rTrs : List ResolvedTraitRef) (rParents : List TraitParentWitness)
    (h : resolveTraitRefsWithParents? T bundle env ids fuel = .ok (rTrs, rParents)) :
    (∀ tr ∈ rTrs, TraitRefDynKeysNorm tr) ∧
      (∀ w ∈ rParents, TraitParentWitnessAll TraitRefDynKeysNorm w) ∧
      EnvTraitParentsCanonical rTrs rParents := by
  have hcan := resolveTraitRefsWithParents?_canonical T bundle env hEnv.2.2.2.2 ids fuel rTrs rParents h
  unfold resolveTraitRefsWithParents? at h
  obtain ⟨pairs, hmap, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨rfl, rfl⟩
  have hmapAll : ∀ (xs : List TraitRefId) (ps : List (ResolvedTraitRef × TraitParentWitness)),
      xs.mapM (resolveTraitRefWithParents? T bundle env · fuel) = .ok ps →
      ∀ q ∈ ps, TraitRefDynKeysNorm q.1 ∧ TraitParentWitnessAll TraitRefDynKeysNorm q.2 := by
    intro xs
    induction xs with
    | nil =>
      intro ps hm _ hq
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
      subst ps; cases hq
    | cons hd tl ih =>
      intro ps hm q hq
      simp only [List.mapM_cons, bind, Except.bind] at hm
      cases hhd : resolveTraitRefWithParents? T bundle env hd fuel with
      | error _ => rw [hhd] at hm; cases hm
      | ok pr =>
        rw [hhd] at hm; dsimp only at hm
        cases htl : tl.mapM (resolveTraitRefWithParents? T bundle env · fuel) with
        | error _ => rw [htl] at hm; cases hm
        | ok tlPs =>
          rw [htl] at hm
          simp only [pure, Except.pure, Except.ok.injEq] at hm; subst ps
          rcases List.mem_cons.mp hq with rfl | hq
          · exact (resolvePoly?_dynKeysNorm_aux T bundle fuel).2.1 env hd q.1 q.2 hEnv hhd
          · exact ih tlPs htl q hq
  have hpairs := hmapAll ids pairs hmap
  refine ⟨?_, normTraitArgParents_all ?_, hcan⟩
  · intro tr htr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
    exact (hpairs q hq).1
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact (hpairs q hq).2

mutual
  private theorem dynAssocVal_eq_of_beqExact_norm :
      ∀ {a b : DynAssocVal},
        DynAssocValDynKeysNorm a → DynAssocValDynKeysNorm b → DynAssocVal.beqExact a b = true → a = b
    | .val t1 p1 po1 nt1 pt1 da1 dd1 ak1 vk1 nk1 ru1 ruu1,
      .val t2 p2 po2 nt2 pt2 da2 dd2 ak2 vk2 nk2 ru2 ruu2, h1, h2, h => by
      change (t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && pt1 == pt2 &&
        DynAssocVal.beqListExact da1 da2 && dd1 == dd2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nk1 == nk2 &&
        ru1.getD p1.unpin == ru2.getD p2.unpin &&
        ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hda⟩, rfl⟩, hak⟩, hvk⟩, rfl⟩, hru⟩, hruu⟩
      rw [h1.1, h2.1] at hak
      rw [h1.2.1, h2.2.1] at hvk
      have hruEq := optBool_eq_of_getD_eq_ne_some h1.2.2.1 h2.2.2.1 hru
      have hruuEq := optBool_eq_of_getD_eq_ne_some h1.2.2.2.1 h2.2.2.2.1 hruu
      rw [hak, hvk, hruEq, hruuEq, dynAssocValList_eq_of_beqExact_norm h1.2.2.2.2 h2.2.2.2.2 hda]

  private theorem dynAssocValOpt_eq_of_beqExact_norm :
      ∀ {a b : Option DynAssocVal},
        DynAssocOptDynKeysNorm a → DynAssocOptDynKeysNorm b →
        DynAssocVal.beqOptExact a b = true → a = b
    | none, none, _, _, _ => rfl
    | some a, some b, h1, h2, h => congrArg some (dynAssocVal_eq_of_beqExact_norm h1 h2 h)
    | none, some _, _, _, h | some _, none, _, _, h => by cases h

  private theorem dynAssocValList_eq_of_beqExact_norm :
      ∀ {xs ys : List (Nat × Nat × List Nat × Option DynAssocVal)},
        DynAssocListDynKeysNorm xs → DynAssocListDynKeysNorm ys →
        DynAssocVal.beqListExact xs ys = true → xs = ys
    | [], [], _, _, _ => rfl
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2, h1, h2, h => by
      simp only [DynAssocVal.beqListExact, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hv⟩, hr⟩
      dsimp only [DynAssocListDynKeysNorm] at h1 h2
      rw [dynAssocValOpt_eq_of_beqExact_norm h1.1 h2.1 hv,
        dynAssocValList_eq_of_beqExact_norm h1.2 h2.2 hr]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
end

theorem resolvedTy_eq_of_beqExact_noCycleStubs_norm {a b : ResolvedTy}
    (hca : a.isCycleStub = false) (hcb : b.isCycleStub = false)
    (hna : ResolvedTyDynKeysNorm a) (hnb : ResolvedTyDynKeysNorm b)
    (h : a.beqExact b = true) : a = b := by
  cases a with
  | mk t1 p1 po1 nt1 cs1 pt1 da1 dd1 ak1 vk1 nk1 ru1 ruu1 =>
  cases b with
  | mk t2 p2 po2 nt2 cs2 pt2 da2 dd2 ak2 vk2 nk2 ru2 ruu2 =>
  dsimp only at hca hcb; subst hca; subst hcb
  change (t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && pt1 == pt2 &&
    DynAssocVal.beqListExact da1 da2 && dd1 == dd2 &&
    (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
    (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nk1 == nk2 &&
    ru1.getD p1.unpin == ru2.getD p2.unpin &&
    ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hda⟩, rfl⟩, hak⟩, hvk⟩, rfl⟩, hru⟩, hruu⟩
  dsimp only [ResolvedTyDynKeysNorm] at hna hnb
  rw [hna.1, hnb.1] at hak
  rw [hna.2.1, hnb.2.1] at hvk
  have hruEq := optBool_eq_of_getD_eq_ne_some hna.2.2.1 hnb.2.2.1 hru
  have hruuEq := optBool_eq_of_getD_eq_ne_some hna.2.2.2.1 hnb.2.2.2.1 hruu
  rw [hak, hvk, hruEq, hruuEq, dynAssocValList_eq_of_beqExact_norm hna.2.2.2.2 hnb.2.2.2.2 hda]

private theorem resolvedTyList_eq_of_beqExact_norm :
    ∀ {xs ys : List ResolvedTy},
      (∀ r ∈ xs, r.isCycleStub = false) → (∀ r ∈ ys, r.isCycleStub = false) →
      (∀ r ∈ xs, ResolvedTyDynKeysNorm r) → (∀ r ∈ ys, ResolvedTyDynKeysNorm r) →
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 ys [] []) = true →
      xs = ys
  | [], [], _, _, _, _, _ => rfl
  | x :: xs, y :: ys, hcx, hcy, hnx, hny, h => by
    change (true && (x.beqExact y && _)) && decide True && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    rw [resolvedTy_eq_of_beqExact_noCycleStubs_norm
          (hcx x (List.Mem.head _)) (hcy y (List.Mem.head _))
          (hnx x (List.Mem.head _)) (hny y (List.Mem.head _)) h.1,
        resolvedTyList_eq_of_beqExact_norm
          (fun r hr => hcx r (List.Mem.tail _ hr)) (fun r hr => hcy r (List.Mem.tail _ hr))
          (fun r hr => hnx r (List.Mem.tail _ hr)) (fun r hr => hny r (List.Mem.tail _ hr))
          (by change (true && _) && decide True && true = true; simp [h.2])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change (true && false) && decide True && true = true at h; cases h

private theorem assocList_eq_of_beqExact_norm :
    ∀ {xs ys : List (Nat × ResolvedTy)},
      (∀ p ∈ xs, p.2.isCycleStub = false) → (∀ p ∈ ys, p.2.isCycleStub = false) →
      (∀ p ∈ xs, ResolvedTyDynKeysNorm p.2) → (∀ p ∈ ys, ResolvedTyDynKeysNorm p.2) →
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 ys false) = true →
      xs = ys
  | [], [], _, _, _, _, _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, hcx, hcy, hnx, hny, h => by
    change (true && (k1 == k2 && v1.beqExact v2 && _)) && decide True = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, hv⟩, hr⟩
    have hvEq : v1 = v2 := resolvedTy_eq_of_beqExact_noCycleStubs_norm
      (hcx _ (List.Mem.head _)) (hcy _ (List.Mem.head _))
      (hnx _ (List.Mem.head _)) (hny _ (List.Mem.head _)) hv
    rw [hvEq, assocList_eq_of_beqExact_norm
          (fun p hp => hcx p (List.Mem.tail _ hp)) (fun p hp => hcy p (List.Mem.tail _ hp))
          (fun p hp => hnx p (List.Mem.tail _ hp)) (fun p hp => hny p (List.Mem.tail _ hp))
          (by change (true && _) && decide True = true; simp [hr])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change (true && false) && decide True = true at h; cases h

private theorem dynAssocList_eq_of_beqExact_norm :
    ∀ {xs ys : List (Nat × Nat × List Nat × Option ResolvedTy)},
      (∀ p ∈ xs, ∀ r, p.2.2.2 = some r → r.isCycleStub = false) →
      (∀ p ∈ ys, ∀ r, p.2.2.2 = some r → r.isCycleStub = false) →
      (∀ p ∈ xs, ∀ r, p.2.2.2 = some r → ResolvedTyDynKeysNorm r) →
      (∀ p ∈ ys, ∀ r, p.2.2.2 = some r → ResolvedTyDynKeysNorm r) →
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] xs [] [] [] [] none) (.Dyn 0 [] [] ys [] [] [] [] none) = true →
      xs = ys
  | [], [], _, _, _, _, _ => rfl
  | (a1, b1, sp1, v1?) :: xs, (a2, b2, sp2, v2?) :: ys, hcx, hcy, hnx, hny, h => by
    change true && true && decide True && (a1 == a2 && b1 == b2 && sp1 == sp2 && _ && _) &&
      decide True && decide True && true && true && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hv⟩, hr⟩
    have hvEq : v1? = v2? := by
      cases v1? <;> cases v2?
      · rfl
      · cases hv
      · cases hv
      · exact congrArg some (resolvedTy_eq_of_beqExact_noCycleStubs_norm
          (hcx _ (List.Mem.head _) _ rfl) (hcy _ (List.Mem.head _) _ rfl)
          (hnx _ (List.Mem.head _) _ rfl) (hny _ (List.Mem.head _) _ rfl) hv)
    rw [hvEq, dynAssocList_eq_of_beqExact_norm
      (fun p hp => hcx p (List.Mem.tail _ hp)) (fun p hp => hcy p (List.Mem.tail _ hp))
      (fun p hp => hnx p (List.Mem.tail _ hp)) (fun p hp => hny p (List.Mem.tail _ hp))
      (by change true && true && decide True && _ && decide True && decide True && true && true && true = true
          simp [hr])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change true && true && decide True && false && decide True && decide True && true && true && true = true at h
    cases h

mutual
  theorem resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm :
      ∀ {a b : ResolvedTraitRef},
        TraitRefAllTy (fun r => r.isCycleStub = false) a →
        TraitRefAllTy (fun r => r.isCycleStub = false) b →
        TraitRefDynKeysNorm a → TraitRefDynKeysNorm b →
        ResolvedTraitRef.beqExact a b = true → a = b
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, hca, hcb, hna, hnb, h => by
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hca hcb hna hnb
      change (i1 == i2 && _) && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, hts⟩, rfl⟩, htrs⟩
      rw [resolvedTyList_eq_of_beqExact_norm hca.1 hcb.1 hna.1 hnb.1
            (by change (true && _) && decide True && true = true; simp [hts]),
          resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm hca.2 hcb.2 hna.2 hnb.2 htrs]
    | .NoopDestruct, .NoopDestruct, _, _, _, _, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _, _, _, _, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, _, _, _, _, h => by
      simp only [ResolvedTraitRef.beqExact, beq_iff_eq] at h; rw [h]
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, hca, hcb, hna, hnb, h => by
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hca hcb hna hnb
      change (tid1 == tid2 && _ && cc1 == cc2) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, has⟩, rfl⟩
      rw [assocList_eq_of_beqExact_norm hca hcb hna hnb
            (by change (true && _) && decide True = true; simp [has])]
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 vk1 nsk1,
      .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 vk2 nsk2, hca, hcb, hna, hnb, h => by
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hca hcb hna hnb
      change (tid1 == tid2 && _ && cs1 == cs2 && _ && ad1 == ad2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nsk1 == nsk2) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hts⟩, rfl⟩, has⟩, rfl⟩, rfl⟩, hak⟩, hvk⟩, rfl⟩
      rw [hna.2.2.1, hnb.2.2.1] at hak
      rw [hna.2.2.2, hnb.2.2.2] at hvk
      rw [hak, hvk,
          resolvedTyList_eq_of_beqExact_norm hca.1 hcb.1 hna.1 hnb.1
            (by change (true && _) && decide True && true = true; simp [hts]),
          dynAssocList_eq_of_beqExact_norm hca.2 hcb.2 hna.2.1 hnb.2.1
            (by change true && true && decide True && _ && decide True && decide True && true && true && true = true
                simp [has])]
    | .Impl .., .NoopDestruct, _, _, _, _, h | .Impl .., .UnknownDestruct, _, _, _, _, h
    | .Impl .., .UnsupportedDynAssocBound _, _, _, _, _, h | .Impl .., .Builtin .., _, _, _, _, h | .Impl .., .Dyn .., _, _, _, _, h
    | .NoopDestruct, .Impl .., _, _, _, _, h | .NoopDestruct, .UnknownDestruct, _, _, _, _, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, _, _, _, _, h | .NoopDestruct, .Builtin .., _, _, _, _, h | .NoopDestruct, .Dyn .., _, _, _, _, h
    | .UnknownDestruct, .Impl .., _, _, _, _, h | .UnknownDestruct, .NoopDestruct, _, _, _, _, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, _, _, _, _, h | .UnknownDestruct, .Builtin .., _, _, _, _, h | .UnknownDestruct, .Dyn .., _, _, _, _, h
    | .UnsupportedDynAssocBound _, .Impl .., _, _, _, _, h | .UnsupportedDynAssocBound _, .NoopDestruct, _, _, _, _, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, _, _, _, _, h | .UnsupportedDynAssocBound _, .Builtin .., _, _, _, _, h | .UnsupportedDynAssocBound _, .Dyn .., _, _, _, _, h
    | .Builtin .., .Impl .., _, _, _, _, h | .Builtin .., .NoopDestruct, _, _, _, _, h
    | .Builtin .., .UnknownDestruct, _, _, _, _, h | .Builtin .., .UnsupportedDynAssocBound _, _, _, _, _, h | .Builtin .., .Dyn .., _, _, _, _, h
    | .Dyn .., .Impl .., _, _, _, _, h | .Dyn .., .NoopDestruct, _, _, _, _, h
    | .Dyn .., .UnknownDestruct, _, _, _, _, h | .Dyn .., .UnsupportedDynAssocBound _, _, _, _, _, h | .Dyn .., .Builtin .., _, _, _, _, h =>
      by cases h

  theorem resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm :
      ∀ {xs ys : List ResolvedTraitRef},
        (∀ tr ∈ xs, TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
        (∀ tr ∈ ys, TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
        (∀ tr ∈ xs, TraitRefDynKeysNorm tr) →
        (∀ tr ∈ ys, TraitRefDynKeysNorm tr) →
        ResolvedTraitRef.beqListExact xs ys = true → xs = ys
    | [], [], _, _, _, _, _ => rfl
    | x :: xs, y :: ys, hcx, hcy, hnx, hny, h => by
      simp only [ResolvedTraitRef.beqListExact, Bool.and_eq_true] at h
      rw [resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm
            (hcx x (List.Mem.head _)) (hcy y (List.Mem.head _))
            (hnx x (List.Mem.head _)) (hny y (List.Mem.head _)) h.1,
          resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm
            (fun tr ht => hcx tr (List.Mem.tail _ ht)) (fun tr ht => hcy tr (List.Mem.tail _ ht))
            (fun tr ht => hnx tr (List.Mem.tail _ ht)) (fun tr ht => hny tr (List.Mem.tail _ ht)) h.2]
    | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by cases h
end

private theorem traitWitnessShape_eq_empty_of_isEmpty {tr : ResolvedTraitRef} {w : TraitParentWitness}
    (hsh : TraitWitnessShape tr w) (he : w.isEmpty = true) : w = .empty := by
  cases w with
  | empty => rfl
  | mk bp ia =>
    simp only [TraitParentWitness.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at he
    rcases hsh with ⟨hbp, _, _, _⟩ | ⟨_, hia, _⟩
    · exact absurd he.1 hbp
    · rw [hia] at he; cases he.2

mutual
  private theorem traitParentWitness_eq_of_beqExact_shape :
      ∀ {tr : ResolvedTraitRef} {w1 w2 : TraitParentWitness},
        TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w1 →
        TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w2 →
        TraitParentWitnessAll TraitRefDynKeysNorm w1 →
        TraitParentWitnessAll TraitRefDynKeysNorm w2 →
        TraitWitnessShape tr w1 → TraitWitnessShape tr w2 →
        w1.beqExact w2 = true → w1 = w2
    | _, .empty, w2, _, _, _, _, _, hs2, hbeq =>
      (traitWitnessShape_eq_empty_of_isEmpty hs2 hbeq).symm
    | _, .mk bp1 ia1, .empty, _, _, _, _, hs1, _, hbeq =>
      traitWitnessShape_eq_empty_of_isEmpty hs1 hbeq
    | tr, .mk bp1 ia1, .mk bp2 ia2, hc1, hc2, hn1, hn2, hs1, hs2, hbeq => by
      simp only [TraitParentWitness.beqExact, Bool.and_eq_true] at hbeq
      rcases hs1 with ⟨_, rfl, ⟨_, _, _, htr1⟩, hbs1⟩ | ⟨rfl, _, ⟨_, _, _, trArgs1, htr1, hia1⟩⟩ <;>
        rcases hs2 with ⟨_, rfl, ⟨_, _, _, htr2⟩, hbs2⟩ | ⟨rfl, _, ⟨_, _, _, trArgs2, htr2, hia2⟩⟩
      · exact congrArg (TraitParentWitness.mk · [])
          (traitParentBuiltinList_eq_of_beqBuiltinList_shape hc1.1 hc2.1 hn1.1 hn2.1 hbs1 hbs2 hbeq.1)
      · rw [htr1] at htr2; cases htr2
      · rw [htr1] at htr2; cases htr2
      · rw [htr1] at htr2
        injection htr2 with _ _ _ htrArgs; subst trArgs2
        exact congrArg (TraitParentWitness.mk [])
          (traitParentZip_eq_of_beqListExact_shape hc1.2 hc2.2 hn1.2 hn2.2 hia1 hia2 hbeq.2)

  private theorem traitParentBuiltinList_eq_of_beqBuiltinList_shape :
      ∀ {bp1 bp2 : List (ResolvedTraitRef × TraitParentWitness)},
        TraitParentBuiltinListAll (TraitRefAllTy (fun r => r.isCycleStub = false)) bp1 →
        TraitParentBuiltinListAll (TraitRefAllTy (fun r => r.isCycleStub = false)) bp2 →
        TraitParentBuiltinListAll TraitRefDynKeysNorm bp1 →
        TraitParentBuiltinListAll TraitRefDynKeysNorm bp2 →
        TraitWitnessBuiltinListShape bp1 → TraitWitnessBuiltinListShape bp2 →
        TraitParentWitness.beqBuiltinList bp1 bp2 = true → bp1 = bp2
    | [], [], _, _, _, _, _, _, _ => rfl
    | (r1, w1) :: rest1, (r2, w2) :: rest2, hc1, hc2, hn1, hn2, hs1, hs2, hbeq => by
      simp only [TraitParentWitness.beqBuiltinList, Bool.and_eq_true] at hbeq
      have hrEq : r1 = r2 :=
        resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm hc1.1 hc2.1 hn1.1 hn2.1 hbeq.1.1
      subst r2
      have hwEq : w1 = w2 :=
        traitParentWitness_eq_of_beqExact_shape hc1.2.1 hc2.2.1 hn1.2.1 hn2.2.1 hs1.1 hs2.1 hbeq.1.2
      have hrestEq : rest1 = rest2 :=
        traitParentBuiltinList_eq_of_beqBuiltinList_shape hc1.2.2 hc2.2.2 hn1.2.2 hn2.2.2 hs1.2 hs2.2 hbeq.2
      rw [hwEq, hrestEq]
    | [], _ :: _, _, _, _, _, _, _, hbeq | _ :: _, [], _, _, _, _, _, _, hbeq => by cases hbeq

  private theorem traitParentZip_eq_of_beqListExact_shape :
      ∀ {trs : List ResolvedTraitRef} {ws1 ws2 : List TraitParentWitness},
        TraitParentListAll (TraitRefAllTy (fun r => r.isCycleStub = false)) ws1 →
        TraitParentListAll (TraitRefAllTy (fun r => r.isCycleStub = false)) ws2 →
        TraitParentListAll TraitRefDynKeysNorm ws1 →
        TraitParentListAll TraitRefDynKeysNorm ws2 →
        TraitWitnessZipShape trs ws1 → TraitWitnessZipShape trs ws2 →
        TraitParentWitness.beqListExact ws1 ws2 = true → ws1 = ws2
    | [], [], [], _, _, _, _, _, _, _ => rfl
    | _ :: _, w1 :: ws1, w2 :: ws2, hc1, hc2, hn1, hn2, hz1, hz2, hbeq => by
      simp only [TraitParentWitness.beqListExact, Bool.and_eq_true] at hbeq
      rw [traitParentWitness_eq_of_beqExact_shape hc1.1 hc2.1 hn1.1 hn2.1 hz1.1 hz2.1 hbeq.1,
          traitParentZip_eq_of_beqListExact_shape hc1.2 hc2.2 hn1.2 hn2.2 hz1.2 hz2.2 hbeq.2]
    | [], _ :: _, _, _, _, _, _, hz1, _, _ => False.elim hz1
    | [], _, _ :: _, _, _, _, _, _, hz2, _ => False.elim hz2
    | _ :: _, [], _, _, _, _, _, hz1, _, _ => False.elim hz1
    | _ :: _, _, [], _, _, _, _, _, hz2, _ => False.elim hz2
end

private theorem traitParentList_eq_of_beqListExact_canonical
    {trs : List ResolvedTraitRef} {ws1 ws2 : List TraitParentWitness}
    (hc1 : ∀ w ∈ ws1, TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w)
    (hc2 : ∀ w ∈ ws2, TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w)
    (hn1 : ∀ w ∈ ws1, TraitParentWitnessAll TraitRefDynKeysNorm w)
    (hn2 : ∀ w ∈ ws2, TraitParentWitnessAll TraitRefDynKeysNorm w)
    (hcan1 : EnvTraitParentsCanonical trs ws1) (hcan2 : EnvTraitParentsCanonical trs ws2)
    (hbeq : TraitParentWitness.beqListExact ws1 ws2 = true) : ws1 = ws2 := by
  rcases envTraitParentsCanonical_iff_zip.mp hcan1 with rfl | ⟨hne1, hz1⟩
  · rcases envTraitParentsCanonical_iff_zip.mp hcan2 with rfl | ⟨hne2, _⟩
    · rfl
    · simp only [TraitParentWitness.beqListExact] at hbeq
      rw [hne2] at hbeq; cases hbeq
  · rcases envTraitParentsCanonical_iff_zip.mp hcan2 with rfl | ⟨_, hz2⟩
    · cases ws1 with
      | nil => rfl
      | cons _ _ =>
        simp only [TraitParentWitness.beqListExact] at hbeq
        rw [hne1] at hbeq; cases hbeq
    · exact traitParentZip_eq_of_beqListExact_shape
        (traitParentListAll_iff.mpr hc1) (traitParentListAll_iff.mpr hc2)
        (traitParentListAll_iff.mpr hn1) (traitParentListAll_iff.mpr hn2)
        hz1 hz2 hbeq

private theorem monoEnv_tyArgs_eq_of_beq_norm :
    ∀ {ts1 ts2 : List ResolvedTy},
      (∀ r ∈ ts1, r.isCycleStub = false) → (∀ r ∈ ts2, r.isCycleStub = false) →
      (∀ r ∈ ts1, ResolvedTyDynKeysNorm r) → (∀ r ∈ ts2, ResolvedTyDynKeysNorm r) →
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      ts1 = ts2
  | [], [], _, _, _, _, _ => rfl
  | t1 :: ts1, t2 :: ts2, hc1, hc2, hn1, hn2, h => by
    change ((((t1.beqExact t2 && _) && decide True) && true) && true) && true = true at h
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h
    rw [resolvedTy_eq_of_beqExact_noCycleStubs_norm
          (hc1 t1 (List.Mem.head _)) (hc2 t2 (List.Mem.head _))
          (hn1 t1 (List.Mem.head _)) (hn2 t2 (List.Mem.head _)) h.1,
        monoEnv_tyArgs_eq_of_beq_norm
          (fun r hr => hc1 r (List.Mem.tail _ hr)) (fun r hr => hc2 r (List.Mem.tail _ hr))
          (fun r hr => hn1 r (List.Mem.tail _ hr)) (fun r hr => hn2 r (List.Mem.tail _ hr))
          (by change (((_ && decide True) && true) && true) && true = true; simp [h.2])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change (((false && decide True) && true) && true) && true = true at h; cases h

private theorem monoEnv_selfTraitRef_eq_of_beq_norm :
    ∀ {s1 s2 : Option ResolvedTraitRef},
      (∀ tr, s1 = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
      (∀ tr, s2 = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
      (∀ tr, s1 = some tr → TraitRefDynKeysNorm tr) →
      (∀ tr, s2 = some tr → TraitRefDynKeysNorm tr) →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 }) = true →
      s1 = s2
  | none, none, _, _, _, _, _ => rfl
  | some a, some b, hca, hcb, hna, hnb, h => by
    change (((true && decide True) && true) && a.beqExact b) && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true] at h
    exact congrArg some (resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm
      (hca a rfl) (hcb b rfl) (hna a rfl) (hnb b rfl) h)
  | none, some _, _, _, _, _, h | some _, none, _, _, _, _, h => by
    change (((true && decide True) && true) && false) && true = true at h
    cases h

theorem monoEnv_eq_of_beq_noCycleStubs_norm {env1 env2 : MonoEnv}
    (hEnv1 : EnvNoCycleStubs env1) (hEnv2 : EnvNoCycleStubs env2)
    (hNorm1 : EnvDynKeysNorm env1) (hNorm2 : EnvDynKeysNorm env2)
    (hbeq : (env1 == env2) = true) : env1 = env2 := by
  cases env1 with | mk ts1 cs1 trs1 self1 ps1 =>
  cases env2 with | mk ts2 cs2 trs2 self2 ps2 =>
  change (_ && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 && _ &&
    TraitParentWitness.beqListExact ps1 ps2) = true at hbeq
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  rcases hbeq with ⟨⟨⟨⟨hts, rfl⟩, htrs⟩, hself⟩, hps⟩
  dsimp only [EnvNoCycleStubs, EnvDynKeysNorm] at hEnv1 hEnv2 hNorm1 hNorm2
  have htsEq : ts1 = ts2 :=
    monoEnv_tyArgs_eq_of_beq_norm hEnv1.1 hEnv2.1 hNorm1.1 hNorm2.1
      (by change (((_ && decide True) && true) && true) && true = true; simp [hts])
  have htrsEq : trs1 = trs2 :=
    resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm
      hEnv1.2.1 hEnv2.2.1 hNorm1.2.1 hNorm2.2.1 htrs
  subst htsEq; subst htrsEq
  have hselfEq : self1 = self2 :=
    monoEnv_selfTraitRef_eq_of_beq_norm hEnv1.2.2.1 hEnv2.2.2.1 hNorm1.2.2.1 hNorm2.2.2.1
      (by change ((((true && decide True) && true) && _) && true) = true; simp [hself])
  have hpsEq : ps1 = ps2 :=
    traitParentList_eq_of_beqListExact_canonical
      hEnv1.2.2.2 hEnv2.2.2.2 hNorm1.2.2.2.1 hNorm2.2.2.2.1
      hNorm1.2.2.2.2 hNorm2.2.2.2.2 hps
  rw [hselfEq, hpsEq]

theorem resolvePolyTy?_eq_of_beq_noCycleStubs_norm (T : Type) [Target T] (bundle : PolyBundle)
    {env1 env2 : MonoEnv}
    (hEnv1 : EnvNoCycleStubs env1) (hEnv2 : EnvNoCycleStubs env2)
    (hNorm1 : EnvDynKeysNorm env1) (hNorm2 : EnvDynKeysNorm env2)
    (hbeq : (env1 == env2) = true) (id : PolyTyId) {ty1 ty2 : Ty}
    (h1 : resolvePolyTy? T bundle env1 id = .ok ty1)
    (h2 : resolvePolyTy? T bundle env2 id = .ok ty2) :
    ty1 = ty2 := by
  rw [monoEnv_eq_of_beq_noCycleStubs_norm hEnv1 hEnv2 hNorm1 hNorm2 hbeq] at h1
  rw [h1] at h2
  exact Except.ok.inj h2

end LLBC.Poly
