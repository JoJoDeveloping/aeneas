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

private theorem pointee_lookup_shape {T : Type} [Target T]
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
                  if rMeta.ty == MiniRust.Poly.unitTy then some .unit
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
    tr = .Builtin tid ∨ ∃ cid, tr = .Impl cid [] [] [] := by
  have hloop : ∀ (xs : List PolyTraitImpl) (wantKind : PointeeSelfKind)
      (acc : Option ResolvedTraitRef),
      (∀ r, acc = some r → ∃ cid, r = .Impl cid [] [] []) →
      ∀ res,
        (forIn xs acc (fun cand cur =>
          if (cur.isNone && !cand.isNegative && cand.traitId == tid &&
              cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
              cand.implTypeArgs.length == 1 && cand.pointeeSelfKind? == some wantKind) = true then
            pure (ForInStep.yield (some (.Impl cand.id [] [] [])))
          else
            pure (ForInStep.yield cur)) : Except String _) = .ok res →
        ∀ r, res = some r → ∃ cid, r = .Impl cid [] [] [] := by
    intro xs wantKind
    induction xs with
    | nil =>
      intro acc hacc res hfor
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
      subst hfor; exact hacc
    | cons hd tl ih =>
      intro acc hacc res hfor
      simp only [List.forIn_cons] at hfor
      split at hfor
      · simp only [pure, Except.pure, bind, Except.bind] at hfor
        exact ih _ (fun r hr => by simp only [Option.some.injEq] at hr; exact ⟨hd.id, hr.symm⟩) res hfor
      · simp only [pure, Except.pure, bind, Except.bind] at hfor
        exact ih acc hacc res hfor
  dsimp only at hf
  cases hft : bundle.traits.find? (fun (td : PolyTraitDecl) => td.id == baseTid) with
  | none =>
    simp only [hft, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hf
    exact Or.inl hf.symm
  | some td =>
    rw [hft] at hf; dsimp only at hf
    cases hnm : (td.langItem == some "PointeeTrait") with
    | false =>
      simp only [hnm, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hf
      exact Or.inl hf.symm
    | true =>
      simp only [hnm, ↓reduceIte] at hf
      cases hfa : assocTypes.find? (fun p => p.1 == 0) with
      | none =>
        rw [hfa] at hf
        simp only [pure, Except.pure, Except.ok.injEq] at hf
        exact Or.inl hf.symm
      | some p =>
        rw [hfa] at hf; dsimp only at hf
        cases hwk : (if p.2.ty == MiniRust.Poly.unitTy then some PointeeSelfKind.unit
          else if p.2.ty == .Int (IntType.usizeTy T) then some .usize
          else none) with
        | none =>
          simp only [hwk, pure, Except.pure, Except.ok.injEq] at hf
          exact Or.inl hf.symm
        | some wantKind =>
          rw [hwk] at hf; dsimp only at hf
          obtain ⟨res, hfor, hret⟩ := except_bind_ok hf
          have hforL : (forIn bundle.traitImpls.toList (none : Option ResolvedTraitRef)
              (fun cand cur =>
                if (cur.isNone && !cand.isNegative && cand.traitId == tid &&
                    cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
                    cand.implTypeArgs.length == 1 && cand.pointeeSelfKind? == some wantKind) = true then
                  pure (ForInStep.yield (some (.Impl cand.id [] [] [])))
                else
                  pure (ForInStep.yield cur)) : Except String _) = .ok res := by
            simpa using hfor
          cases res with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at hret
            exact Or.inl hret.symm
          | some r =>
            simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
            exact Or.inr (hloop _ wantKind none (fun _ h => by cases h) (some r) hforL r rfl)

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
  (∀ tr, env.selfTraitRef? = some tr → TraitRefInv P Q tr)

private theorem assocDestructInfo_toResolvedTraitRef_inv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → List NominalTyKey → Prop) (info : AssocDestructInfo) :
    TraitRefInv P Q info.toResolvedTraitRef := by
  cases info <;> simp [AssocDestructInfo.toResolvedTraitRef, TraitRefInv]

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
    (hToRes : ∀ r, P r → ∀ p ∈ r.dynAssocs, ∀ v, p.2.2.2 = some v → P v.toResolvedTy) :
    ∀ fuel : Nat,
      (∀ env id tr,
        EnvInv P Q env →
        resolveTraitRef? T bundle env id fuel = .ok tr →
        TraitRefInv P Q tr) ∧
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
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ h; simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at h
    · intro _ _ _ _ _ _ _ h; simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' ih =>
    obtain ⟨ihT, ihP⟩ := ih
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
          have hall1 : ∀ p ∈ assocTypes.filterMap (fun x =>
              match resolvePoly? T bundle env x.2 false fuel' with
              | .ok r => some (x.1, r)
              | .error _ =>
                match resolvePoly? T bundle env x.2 true fuel' with
                | .ok r => some (x.1, r)
                | .error _ => none), P p.2 := by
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
            simp only [TraitRefInv]; exact hall1
          | some selfPolyTy =>
            rw [hps] at hdef; dsimp only at hdef
            split at hdef
            · cases hmk : resolveMetaKind? T bundle env selfPolyTy fuel' with
              | error _ =>
                rw [hmk] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
                simp only [TraitRefInv]; exact hall1
              | ok mk =>
                rw [hmk] at hdef; dsimp only at hdef
                split at hdef
                · rename_i rMeta hsc
                  obtain ⟨lay, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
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
            exact hmatchSelf selfTr tr0 (henv.2.2 selfTr hself) hms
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
        obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok hdef
        have hbaseAll := ihT env baseId baseTr henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨rExtraTrs, h3, hrest4⟩ := except_bind_ok hrest3
          split at hrest4
          · split at hrest4
            · rename_i clauseId _
              refine ihT _ clauseId tr ⟨?_, ?_, fun _ h => by cases h⟩ hrest4
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.1 y hy
                · exact hforTys env extraTys rExtra henv h1 y hy
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.2 y hy
                · exact hforTrs env extraTrs rExtraTrs henv h3 y hy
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
        obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok hdef
        have hbaseAll := ihT env baseId baseTr henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          split at hrest1
          · rename_i parentId _
            exact ihT { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } parentId tr
              ⟨hbaseAll.1, hbaseAll.2, fun _ h => by cases h⟩ hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin baseTid assocTypes _ =>
          dsimp only at hrest
          obtain ⟨trDef0, _, hrest0⟩ := except_bind_ok hrest
          cases trDef0 with
          | BuiltinOrAuto _ _ parents _ _ _ =>
            dsimp only at hrest0
            cases hp : parents[cid]? with
            | some parentId =>
              simp only [hp, pure, Except.pure, bind, Except.bind] at hrest0
              exact ihT env parentId tr henv hrest0
            | none =>
              rw [hp] at hrest0
              rcases pointee_lookup_shape bundle tid baseTid assocTypes hrest0 with rfl | ⟨_, rfl⟩ <;> simp [TraitRefInv]
          | _ =>
            dsimp only at hrest0
            rcases pointee_lookup_shape bundle tid baseTid assocTypes hrest0 with rfl | ⟨_, rfl⟩ <;> simp [TraitRefInv]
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
            obtain ⟨rExtraTrs, h3, hrec⟩ := except_bind_ok hrest3
            refine ihP _ _ allowPo needSelfTrees needNicheTree r ⟨?_, ?_, fun _ h => by cases h⟩ hrec
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact htrAll.1 y hy
              · exact hforTys env extraTys rExtra henv h1 y hy
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact htrAll.2 y hy
              · exact hforTrs env extraTrs rExtraTrs henv h3 y hy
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
        obtain ⟨rTraits, hforTr, hrest4⟩ := except_bind_ok hrest3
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
        have hrTrAll : ∀ tr ∈ rTraits, TraitRefInv P Q tr := hforTrs env trArgs rTraits henv hforTr
        cases hk : adt.kind with
        | Alias inner =>
          rw [hk] at hrest4; dsimp only at hrest4
          exact ihP { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner
            allowPo needSelfTrees needNicheTree r ⟨hrTysAll, hrTrAll, fun _ h => by cases h⟩ hrest4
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
            split at hrest4
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest4
            · obtain ⟨_, _, hseq⟩ := except_bind_ok hrest4
              obtain ⟨_, _, herr⟩ := except_bind_ok hseq
              split at herr <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at herr
          | some entry =>
            rw [hlook] at hrest4; dsimp only [bind, Except.bind] at hrest4
            have hentry := hC_entry entry (oracle_lookup?_mem hlook)
            have hcs := hC_or _ _ (hC_or _ _ hentry.1 hentry.2) (hC_any rTys hrTysAll)
            cases hcond : (entry.pointeeOnly && !allowPo) with
            | true => simp [hcond, throw, throwThe, MonadExceptOf.throw] at hrest4
            | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hrest4
              cases hpi : entry.pointeeInfo with
              | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest4
              | some pi =>
                rw [hpi] at hrest4; dsimp only at hrest4
                cases hnst : needSelfTrees <;>
                  simp only [hnst, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest4
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest4; subst hrest4
                  exact hBasic entry.monoTy pi entry.pointeeOnly _ _ .plain _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                · cases hpo2 : entry.pointeeOnly <;>
                    simp only [hpo2, Bool.false_eq_true, ↓reduceIte] at hrest4
                  · cases hpoCond : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                        (rTys.zipIdx).any fun (r, idx) =>
                          adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) &&
                          (r.isPointeeOnly || r.poTree != PointeeOnlyTree.plain)) <;>
                      simp only [hpoCond, Bool.false_eq_true, ↓reduceIte] at hrest4
                    · simp only [pure, Except.pure, Except.ok.injEq] at hrest4; subst hrest4
                      exact hBasic entry.monoTy pi false _ _ .plain _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                    · split at hrest4
                      · cases hhd : rTys.head? <;> simp only [hhd, pure, Except.pure, Except.ok.injEq] at hrest4 <;>
                          (subst hrest4; exact hBasic entry.monoTy pi false _ _ _ _ _ _ hcs (hM_norm _ _) (hM_norm _ _))
                      · (repeat' obtain ⟨_, _, hrest4⟩ := except_bind_ok hrest4)
                        simp only [pure, Except.pure, Except.ok.injEq] at hrest4; subst hrest4
                        exact hBasic entry.monoTy pi false _ _ _ _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest4; subst hrest4
                    exact hBasic entry.monoTy pi true _ _ .pointeeOnly _ _ _ hcs (hM_norm _ _) (hM_norm _ _)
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
        fun tr htr => (traitRefInv_true_iff _ tr).mpr (h.2.2 tr htr)⟩

theorem EnvNoCycleStubs.empty : EnvNoCycleStubs { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem resolvePoly?_noCycleStubs_aux (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (fuel : Nat) :
    (∀ env id tr,
      EnvNoCycleStubs env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefInv (fun r => r.isCycleStub = false) (fun _ _ => True) tr) ∧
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
    (fun _ _ _ _ v _ => by cases v; rfl) fuel
  exact ⟨fun env id tr hEnv => h.1 env id tr (envInv_true_of_noCycleStubs hEnv),
         fun env id allowPo nst nnt r hEnv => h.2 env id allowPo nst nnt r (envInv_true_of_noCycleStubs hEnv)⟩

theorem resolvePoly?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (needSelfTrees needNicheTree : Bool)
    (r : ResolvedTy)
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.isCycleStub = false :=
  (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).2 env id allowPo needSelfTrees needNicheTree r hEnv h

theorem resolveTraitRef?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef)
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    TraitRefAllTy (fun r => r.isCycleStub = false) tr :=
  (traitRefInv_true_iff _ tr).mp <|
    (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).1 env id tr hEnv h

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

private theorem envInv_dynKeysNorm_iff {env : MonoEnv} :
    EnvInv ResolvedTyDynKeysNorm
      (fun ak vk => normDynAssocArgKeys ak = ak ∧ normDynAssocValKeys vk = vk) env ↔
    EnvDynKeysNorm env := by
  simp only [EnvInv, EnvDynKeysNorm]
  exact ⟨fun ⟨ht, htr, hself⟩ =>
           ⟨ht, fun tr h => (traitRefInv_dynKeysNorm_iff tr).mp (htr tr h),
                fun tr h => (traitRefInv_dynKeysNorm_iff tr).mp (hself tr h)⟩,
         fun ⟨ht, htr, hself⟩ =>
           ⟨ht, fun tr h => (traitRefInv_dynKeysNorm_iff tr).mpr (htr tr h),
                fun tr h => (traitRefInv_dynKeysNorm_iff tr).mpr (hself tr h)⟩⟩

theorem EnvDynKeysNorm.empty : EnvDynKeysNorm { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem resolvePoly?_dynKeysNorm_aux (T : Type) [Target T] (bundle : PolyBundle)
    (fuel : Nat) :
    (∀ env id tr,
      EnvDynKeysNorm env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefDynKeysNorm tr) ∧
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
      cases v; exact hvn) fuel
  exact ⟨fun env id tr hEnv htr =>
           (traitRefInv_dynKeysNorm_iff tr).mp (h.1 env id tr (envInv_dynKeysNorm_iff.mpr hEnv) htr),
         fun env id allowPo nst nnt r hEnv hr =>
           h.2 env id allowPo nst nnt r (envInv_dynKeysNorm_iff.mpr hEnv) hr⟩

theorem resolvePoly?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (needSelfTrees needNicheTree : Bool)
    (r : ResolvedTy)
    (h : resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r) :
    ResolvedTyDynKeysNorm r :=
  (resolvePoly?_dynKeysNorm_aux T bundle fuel).2 env id allowPo needSelfTrees needNicheTree r hEnv h

theorem resolveTraitRef?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef)
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    TraitRefDynKeysNorm tr :=
  (resolvePoly?_dynKeysNorm_aux T bundle fuel).1 env id tr hEnv h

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

private theorem monoEnv_tyArgs_eq_of_beq_norm :
    ∀ {ts1 ts2 : List ResolvedTy},
      (∀ r ∈ ts1, r.isCycleStub = false) → (∀ r ∈ ts2, r.isCycleStub = false) →
      (∀ r ∈ ts1, ResolvedTyDynKeysNorm r) → (∀ r ∈ ts2, ResolvedTyDynKeysNorm r) →
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      ts1 = ts2
  | [], [], _, _, _, _, _ => rfl
  | t1 :: ts1, t2 :: ts2, hc1, hc2, hn1, hn2, h => by
    change (((t1.beqExact t2 && _) && decide True) && true) && true = true at h
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h
    rw [resolvedTy_eq_of_beqExact_noCycleStubs_norm
          (hc1 t1 (List.Mem.head _)) (hc2 t2 (List.Mem.head _))
          (hn1 t1 (List.Mem.head _)) (hn2 t2 (List.Mem.head _)) h.1,
        monoEnv_tyArgs_eq_of_beq_norm
          (fun r hr => hc1 r (List.Mem.tail _ hr)) (fun r hr => hc2 r (List.Mem.tail _ hr))
          (fun r hr => hn1 r (List.Mem.tail _ hr)) (fun r hr => hn2 r (List.Mem.tail _ hr))
          (by change ((_ && decide True) && true) && true = true; simp [h.2])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change ((false && decide True) && true) && true = true at h; cases h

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
    change ((true && decide True) && true) && a.beqExact b = true at h
    simp only [Bool.true_and, decide_true] at h
    exact congrArg some (resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm
      (hca a rfl) (hcb b rfl) (hna a rfl) (hnb b rfl) h)
  | none, some _, _, _, _, _, h | some _, none, _, _, _, _, h => by
    change ((true && decide True) && true) && false = true at h
    cases h

theorem monoEnv_eq_of_beq_noCycleStubs_norm {env1 env2 : MonoEnv}
    (hEnv1 : EnvNoCycleStubs env1) (hEnv2 : EnvNoCycleStubs env2)
    (hNorm1 : EnvDynKeysNorm env1) (hNorm2 : EnvDynKeysNorm env2)
    (hbeq : (env1 == env2) = true) : env1 = env2 := by
  cases env1 with | mk ts1 cs1 trs1 self1 =>
  cases env2 with | mk ts2 cs2 trs2 self2 =>
  change (_ && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 && _) = true at hbeq
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  rcases hbeq with ⟨⟨⟨hts, rfl⟩, htrs⟩, hself⟩
  dsimp only [EnvNoCycleStubs, EnvDynKeysNorm] at hEnv1 hEnv2 hNorm1 hNorm2
  rw [monoEnv_tyArgs_eq_of_beq_norm hEnv1.1 hEnv2.1 hNorm1.1 hNorm2.1
        (by change ((_ && decide True) && true) && true = true; simp [hts]),
      resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm hEnv1.2.1 hEnv2.2.1 hNorm1.2.1 hNorm2.2.1 htrs,
      monoEnv_selfTraitRef_eq_of_beq_norm hEnv1.2.2 hEnv2.2.2 hNorm1.2.2 hNorm2.2.2
        (by change (((true && decide True) && true) && _) = true; simp [hself])]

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
