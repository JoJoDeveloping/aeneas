import Proofs.LLBC.ValOwn

/-!
# Contractive Banach Fixpoint & Constructor Unfoldings for LLBC Value Ownership

Defines the contractive one-step semantic interpretation operator `evalStep κ` on
`TyApp → SemTyPreds GF`, proves `OFE.Contractive (evalStep κ)`, takes its Banach
fixpoint `evalTyAppPreds κ := Iris.fixpoint (evalStep κ)`, defines user-facing
shorthands (`ownValPlace`, `ownValNoAddr`, `shrValPlace`), and proves clean
constructor unfolding lemmas (`ownValPlace_*`, `shrValPlace_*`, `evalTyAppPreds_*`).

Heavy structural laws (`ownValPlace_iff_ownVal`, `shrValPlace_fractional`, and
0-step `InstCtx` substitution `evalTyAppPreds_subst`) live in `LLBC/ValOwnLaws.lean`.
-/

namespace LLBC

local stepindex Nat

open Iris Iris.BI Specr MiniRust MiniRust.Poly MiniRust.Iris

section ValOwnFixHelpers

/-- Local alias for `LLBC.ValOwn`'s `resolveConstsAndTraits` helper. -/
abbrev resolveConstsAndTraitsLocal (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (cArgs : List PolyConst) (trArgs : List TraitRefId) (fuel : Nat := 63) :
    Except String (List Int × List ResolvedTraitRef) :=
  resolveConstsAndTraits T bundle env cArgs trArgs fuel

private theorem except_bind_ok_fix {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem traitRefAllTy_to_resolvedTraitRefAll_fix {P : ResolvedTy → Prop} :
    ∀ {tr : ResolvedTraitRef},
      LLBC.Poly.TraitRefAllTy P tr → LLBC.Poly.ResolvedTraitRefAll P tr
  | .Impl _ _ _ _, h => by
    simp only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] at h ⊢
    exact ⟨h.1, fun tr htr => traitRefAllTy_to_resolvedTraitRefAll_fix (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .Dyn _ _ _ _ _ _ _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .NoopDestruct, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
  | .UnknownDestruct, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
  | .UnsupportedDynAssocBound _, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

private theorem resolvedTraitRefAll_to_traitRefAllTy_fix {P : ResolvedTy → Prop} :
    ∀ {tr : ResolvedTraitRef},
      LLBC.Poly.ResolvedTraitRefAll P tr → LLBC.Poly.TraitRefAllTy P tr
  | .Impl _ _ _ _, h => by
    simp only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] at h ⊢
    exact ⟨h.1, fun tr htr => resolvedTraitRefAll_to_traitRefAllTy_fix (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .Dyn _ _ _ _ _ _ _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .NoopDestruct, _ => by simp only [LLBC.Poly.TraitRefAllTy]
  | .UnknownDestruct, _ => by simp only [LLBC.Poly.TraitRefAllTy]
  | .UnsupportedDynAssocBound _, _ => by simp only [LLBC.Poly.TraitRefAllTy]
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

private theorem forIn_resolveTraitRef_wf_fix {T : Type} [Target T] (pc : ProgCtx T)
    (env : MonoEnv) (henv : LLBC.Poly.MonoEnvWf T pc.env.prog env) :
    ∀ (trArgs : List TraitRefId) (acc res : List ResolvedTraitRef × List TraitParentWitness),
      (∀ tr ∈ acc.1, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr) →
      (forIn trArgs acc fun tr acc => do
        let (rtr, rps) ← resolveTraitRefWithParents? T pc.bundle env tr 63
        return ForInStep.yield (acc.1 ++ [rtr], acc.2 ++ [rps])) = .ok res →
      ∀ tr ∈ res.1, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr
  | [], acc, res, hacc, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hacc
  | tr :: trs, acc, res, hacc, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr : resolveTraitRefWithParents? T pc.bundle env tr 63 with
    | error _ => simp only [hr] at hfor; contradiction
    | ok pr =>
      rcases pr with ⟨r, w⟩
      simp only [hr] at hfor
      refine forIn_resolveTraitRef_wf_fix pc env henv trs (acc.1 ++ [r], acc.2 ++ [w]) res ?_ hfor
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc x hx
      · exact (LLBC.Poly.resolveTraitRefWithParents?_wf pc.oracleValid pc.polyTysWf henv hr).1

theorem resolveConstsAndTraitsLocal_traitsWf {T : Type} [Target T] {pc : ProgCtx T}
    (env : MonoEnv) (henv : LLBC.Poly.MonoEnvWf T pc.env.prog env)
    (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (mConsts : List Int) (rTraits : List ResolvedTraitRef)
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    ∀ tr ∈ rTraits, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr := by
  unfold resolveConstsAndTraitsLocal resolveConstsAndTraits at h
  obtain ⟨_, _, hrest⟩ := except_bind_ok_fix h
  obtain ⟨⟨rt, rw_list⟩, hfor, hret⟩ := except_bind_ok_fix hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rw [← hret.2]
  exact forIn_resolveTraitRef_wf_fix pc env henv trArgs ([], []) (rt, rw_list) (fun _ hx => by cases hx) hfor

theorem resolveConstsAndTraitsLocal_traitsNoCycleStubs {T : Type} [Target T] {pc : ProgCtx T}
    {env : MonoEnv} (henv : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    ∀ tr ∈ rTraits, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr := by
  unfold resolveConstsAndTraitsLocal resolveConstsAndTraits at h
  obtain ⟨_, _, hrest⟩ := except_bind_ok_fix h
  obtain ⟨⟨rt, rw_list⟩, hfor, hret⟩ := except_bind_ok_fix hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rw [← hret.2]
  have henv' : LLBC.Poly.EnvNoCycleStubs env :=
    ⟨henv.1, fun tr htr => resolvedTraitRefAll_to_traitRefAllTy_fix (henv.2.1 tr htr),
     fun tr htr => resolvedTraitRefAll_to_traitRefAllTy_fix (henv.2.2.1 tr htr),
     fun w hw => LLBC.Poly.TraitParentWitnessAll.mono
       (fun _ => resolvedTraitRefAll_to_traitRefAllTy_fix) (henv.2.2.2 w hw)⟩
  have hgen : ∀ (xs : List TraitRefId) (acc res : List ResolvedTraitRef × List TraitParentWitness),
      (∀ tr ∈ acc.1, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr) →
      (forIn xs acc fun tr acc => do
        let (rtr, rps) ← resolveTraitRefWithParents? T pc.bundle env tr 63
        return ForInStep.yield (acc.1 ++ [rtr], acc.2 ++ [rps])) = .ok res →
      ∀ tr ∈ res.1, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr := by
    intro xs; induction xs with
    | nil =>
      intro acc res hacc hf
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf
      subst hf; exact hacc
    | cons tr xs ih =>
      intro acc res hacc hf
      simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
      cases hr : resolveTraitRefWithParents? T pc.bundle env tr 63 with
      | error _ => simp only [hr] at hf; contradiction
      | ok pr =>
        rcases pr with ⟨r, w⟩
        simp only [hr] at hf
        refine ih (acc.1 ++ [r], acc.2 ++ [w]) res (fun x hx => ?_) hf
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hacc x hx
        · exact traitRefAllTy_to_resolvedTraitRefAll_fix
            (LLBC.Poly.resolveTraitRefWithParents?_noCycleStubs T pc.bundle pc.noCycleStubs env henv' tr 63 x w hr).1
  exact hgen trArgs ([], []) (rt, rw_list) (fun _ hx => by cases hx) hfor

/-- Pure resolution-agreement guard for `.Alias` ADT expansion in `evalOwn*` / `evalShrPlace`,
    matching `concretizesPolyApp`'s pure resolution side-condition while reducing definitionally
    to `P` under `guardAliasResolve_true` when `ok` holds. -/
noncomputable def guardAliasResolve {GF : BundledGFunctors} (ok : Prop) (P : IProp GF) : IProp GF := by
  classical exact if ok then P else iprop(⌜False⌝)

theorem guardAliasResolve_true {GF : BundledGFunctors} {ok : Prop} (h : ok) (P : IProp GF) :
    guardAliasResolve ok P = P := by
  simp only [guardAliasResolve, h, ↓reduceIte]

theorem guardAliasResolve_false {GF : BundledGFunctors} {ok : Prop} (h : ¬ ok) (P : IProp GF) :
    guardAliasResolve ok P = iprop(⌜False⌝) := by
  simp only [guardAliasResolve, h, ↓reduceIte]

theorem guardAliasResolve_dist {GF : BundledGFunctors} {n : Nat} (ok : Prop) {P₁ P₂ : IProp GF}
    (h : P₁ ≡{n}≡ P₂) :
    guardAliasResolve ok P₁ ≡{n}≡ guardAliasResolve ok P₂ := by
  by_cases hok : ok
  · rw [guardAliasResolve_true hok, guardAliasResolve_true hok]; exact h
  · rw [guardAliasResolve_false hok, guardAliasResolve_false hok]

theorem guardAliasResolve_dist_congr {GF : BundledGFunctors} {n : Nat} {ok₁ ok₂ : Prop}
    (hok : ok₁ = ok₂) {P₁ P₂ : IProp GF} (h : P₁ ≡{n}≡ P₂) :
    guardAliasResolve ok₁ P₁ ≡{n}≡ guardAliasResolve ok₂ P₂ := by
  subst hok; exact guardAliasResolve_dist ok₁ h

/-- Alignment predicate matching `live_place_pts_tuple_split` for all sized struct/enum fields. -/
def tupleFieldsAligned (T : Type) [Target T] (p : MrPlace)
    (fields : List (Offset × Ty)) : Bool :=
  fields.all fun f =>
    match f.2.layout? T with
    | some (.Sized _ fal) => fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes)
    | _ => false

/-- Pure `Bool` disjointness test between two interval lists (used to guard enum field-vs-tagger
    decomposition). -/
def intervalsDisjoint (xs ys : List (Offset × Size)) : Bool :=
  xs.all fun a =>
    ys.all fun b =>
      decide (a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)

/-- Byte-slice check matching `BytesSatisfyKey` for an enum tagger entry `e`. -/
def tagBytesCheck (T : Type) [Target T] (e : Offset × IntType × Int)
    (tagBs : List ByteVal) : Prop :=
  tagBs.length = e.2.1.size.bytesNat ∧
  (0 < e.2.1.size.raw →
    ∃ u : Int,
      OptionT.run (decodeIntBytes T ⟨.Unsigned, e.2.1.size⟩ tagBs) = ITree.ret (some u) ∧
      memIvs u (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]))

/-- Predicate-level well-formedness for a `SemAdtEntry`, packaging `ownPlace_iff_ownVal` and
    `shrPlace_fractional` preservation over arbitrary `(ResolvedTy × SemTyPreds GF)` arguments
    (whose `concretizes` predicates are persistent).
    Note: `mkPreds_ownPlace_iff_ownVal` quantifies over arbitrary `rty : ResolvedTy`; for
    non-contractive entries (`isContractive = false`) that must satisfy
    `SemAdtEntryOwnValWf.nonContractive_opaque` in `ValOwnLaws.lean`, `mkPreds` should guard on
    `rty.pointee.freeze = false` (returning `⌜False⌝` when `rty.pointee.freeze = true`).
    (`evalStep`, `instContractiveEvalStep`, `evalTyAppPreds_unfold`, and `evalTyAppPreds_subst`
    do not require this condition.) -/
structure SemAdtEntryPredsWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (e : SemAdtEntry T GF pc) : Prop where
  mkPreds_ownPlace_iff_ownVal :
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      (∀ arg ∈ args,
        (∀ v' mv', Persistent (arg.2.concretizes v' mv')) ∧
        (∀ γt p v,
          arg.1.pointee.layout.isSized = true →
          v.hasOuterLoan = false → v.hasNoBot = true →
          v.hasNoOuterUnsafeCell = true →
          (arg.1.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          arg.2.ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv arg.1.ty ∗
              arg.2.concretizes v mv ∗ arg.2.ownNoAddr γt v))) →
      ∀ γt p v,
        rty.pointee.layout.isSized = true →
        v.hasOuterLoan = false → v.hasNoBot = true →
        v.hasNoOuterUnsafeCell = true →
        (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
        (e.mkPreds args cs rty).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            □ e.concretizes (args.map fun a => (a.1, a.2.concretizes)) cs rty v mv ∗
            val_valid T pc.env mv rty.ty ∗
            (e.mkPreds args cs rty).ownNoAddr γt v)
  mkPreds_shrPlace_fractional :
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      (∀ arg ∈ args, ∀ γt p v,
        Fractional (PROP := IProp GF) (fun q => arg.2.shrPlace γt q p v)) →
      ∀ γt p v,
        Fractional (PROP := IProp GF) (fun q => (e.mkPreds args cs rty).shrPlace γt q p v)

/-- Predicate-level well-formedness for every custom ADT override in `sem : SemCtx T GF pc`. -/
def SemCtxPredsWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (sem : SemCtx T GF pc) : Prop :=
  ∀ declId e, sem.adtEnv declId = some e → SemAdtEntryPredsWf e

theorem SemCtxPredsWf.empty {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T} :
    SemCtxPredsWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)) := by
  intro _ _ h
  cases h

end ValOwnFixHelpers

section OneStepOperator

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

mutual
  /-- Shared polymorphic application body for `evalOwnNoAddr` parameterized by `nst : Bool`
      (`true` for `.poly`, `false` for `.polyNoTrees`). -/
  noncomputable def evalOwnNoAddrPoly (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat := 64) : IProp GF :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let outerLoanNoAddr? : Option (IProp GF) :=
        match v with
        | .bot | .loanMut _ | .loanShr _ _ => some iprop(⌜False⌝)
        | _ => none
      match outerLoanNoAddr? with
      | some P => P
      | none =>
        let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        match pty with
        | .Int it => iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true⌝)
        | .Bool => iprop(∃ b : Bool, ⌜v = .bool b⌝)
        | .Char =>
          iprop(∃ c : UInt32,
            ⌜v = .char c ∧
              [(0xD800, 0xE000), (0x110000, 0x100000000)].any
                (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false⌝)
        | .RawByte => iprop(∃ b : ByteVal, ⌜v = .rawByte b⌝)
        | .FnDef => iprop(⌜v = .fnDef⌝)
        | .FnPtr =>
          iprop(∃ ptr : MrThinPtr, ⌜v = .fnPtr ptr⌝ ∗
            val_valid T pc.env (.Ptr (ptr.widen none)) rty.ty)
        | .RawPtr _ | .DynMetadata _ | .VTablePtr _ =>
          iprop(∃ ptr : MrPtr, ⌜v = .rawPtr ptr⌝ ∗ val_valid T pc.env (.Ptr ptr) rty.ty)
        | .Never => iprop(⌜False⌝)
        | .PtrMetadata _ =>
          iprop(∃ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64)
        | .Ref .Mutable inner =>
          match v with
          | .borrowMut ℓ v_in =>
            iprop(∃ p' : MrPlace, (ℓ ↦addr p') ∗
              evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
          | .borrowRes _ => iprop(emp)
          | _ => iprop(⌜False⌝)
        | .Ref .Immutable _ =>
          iprop(∃ (ℓ : Loan), ⌜v = .borrowShr ℓ⌝)
        | .Box inner _ =>
          let innerApp := TyApp.poly inner tyApps cArgs trArgs
          match v with
          | .box p' inner_v =>
            iprop(∃ (id : AllocId) (sz : Size) (al : Align),
              ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                p'.ptr.metadata = none ∧
                p'.aligned = true ∧
                0 < p'.ptr.thin_pointer.addr ∧
                al.isAligned p'.ptr.thin_pointer.addr = true ∧
                (match TyApp.resolve? T pc κ innerApp false 64 with
                 | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                 | .error _ => False)⌝ ∗
              stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
              evalOwnPlace κ Φ innerApp γt p' inner_v 64)
          | _ => iprop(⌜False⌝)
        | .Array elem _ =>
          match rty.ty, v with
          | .Array _ mCount, .array vs =>
            iprop(⌜vs.length = mCount.toNat⌝ ∗
              evalOwnNoAddrList κ Φ
                (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs))
                γt vs aliasFuel)
          | _, _ => iprop(⌜False⌝)
        | .Pattern base _ =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            evalOwnNoAddr κ Φ (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel'
        | .TypeVar depth vid =>
          if depth == 0 then
            match harg : tyApps[vid]? with
            | some a =>
              have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                rw [TyApp.polyWith_sizeOf]; omega
              evalOwnNoAddr κ Φ a γt v aliasFuel
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                    trId assocId extraTys extraConsts extraTrs nst with
            | some a =>
              iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                evalOwnNoAddr κ Φ a γt v aliasFuel')
            | none =>
              if isPureScalarTy rty.ty then
                iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)
        | .Adt declId tArgs cArgs' trArgs' =>
          match findAdt? pc.bundle declId,
                resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
          | .ok adt, .ok (mConsts', rTraits') =>
            let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
            let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
            match adt.kind with
            | .Alias inner =>
              match aliasFuel with
              | 0 => iprop(⌜False⌝)
              | aliasFuel' + 1 =>
                guardAliasResolve
                  (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
                  (evalOwnNoAddr κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs)
                    γt v aliasFuel')
            | _ =>
              match sem.adtEnv declId with
              | some entry =>
                match TyApp.resolveList? T pc κ subApps true 64 with
                | .ok rSub =>
                  -- Custom ADTs do not decrement `aliasFuel` (`evalStep_customAdt_ne` guards on
                  -- `(Φ a).later` when `isContractive = false`); `concretizesApp κ a` uses default
                  -- fuel `64`, consistent with `ValOwnPlaceIff` (`concretizes_indep_of_contractive` /
                  -- `nonContractive_opaque`).
                  let argPreds := (subApps.zip rSub).map fun (a, r) =>
                    (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                        else { (Φ a).later with concretizes := concretizesApp κ a })
                  (entry.mkPreds argPreds mConsts' rty).ownNoAddr γt v
                | .error _ => iprop(⌜False⌝)
              | none =>
                if adt.isBox then
                  match tArgs[0]? with
                  | some inner =>
                    let innerApp := TyApp.poly inner tyApps cArgs trArgs
                    match v with
                    | .box p' inner_v =>
                      iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                        ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                          p'.ptr.metadata = none ∧
                          p'.aligned = true ∧
                          0 < p'.ptr.thin_pointer.addr ∧
                          al.isAligned p'.ptr.thin_pointer.addr = true ∧
                          (match TyApp.resolve? T pc κ innerApp false 64 with
                           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                           | .error _ => False)⌝ ∗
                        stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                        evalOwnPlace κ Φ innerApp γt p' inner_v 64)
                    | _ => iprop(⌜False⌝)
                  | none => iprop(⌜False⌝)
                else if adt.isUnsafeCell || adt.isUnsafePinned then
                  match v, rty.ty.layout? T with
                  | .unsafeCell cid bs, some (.Sized sz _) =>
                    iprop(⌜bs.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs) ∗
                      (∃ q_idle, pcellPark cid 1 q_idle))
                  | _, _ => iprop(⌜False⌝)
                else
                  match adt.kind with
                  | .Struct fields =>
                    match rty.ty, v with
                    | .Tuple _ _ none, .tuple vs =>
                      iprop(⌜vs.length = fields.length⌝ ∗
                        evalOwnNoAddrList κ Φ
                          (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs))
                          γt vs aliasFuel)
                    | _, _ => iprop(⌜False⌝)
                  | .Enum variants =>
                    match rty.ty, v with
                    | .Enum vmap _ _ _ _, .variant d vs =>
                      match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                      | some (_, _, vFields), some _ =>
                        iprop(⌜vs.length = vFields.length⌝ ∗
                          evalOwnNoAddrList κ Φ
                            (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs))
                            γt vs aliasFuel)
                      | _, _ => iprop(⌜False⌝)
                    | _, _ => iprop(⌜False⌝)
                  | .Union _ =>
                    iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝)
                  | .Opaque | .Alias _ => iprop(⌜False⌝)
          | _, _ => iprop(⌜False⌝)
        | .Slice _ | .DynTrait _ _ _ _ _ | .Unsupported _ => iprop(⌜False⌝)
    | _, _, _, _ => iprop(⌜False⌝)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega)
          | (simp_wf; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- One-step `ownNoAddr` interpretation: recursive in transparent types with zero `▷`,
      calling `Φ` only via custom `SemAdtEntry.mkPreds`. -/
  noncomputable def evalOwnNoAddr (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (t : TyApp)
      (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat := 64) : IProp GF :=
    match t with
    | .base i =>
      match κ.tyArgs[i]? with
      | some I => I.ownNoAddr γt v
      | none => iprop(⌜False⌝)
    | .assoc c a =>
      match κ.traitArgs[c]?.bind (·.assocSem a) with
      | some I => I.ownNoAddr γt v
      | none => iprop(⌜False⌝)
    | .poly id tyApps cArgs trArgs =>
      evalOwnNoAddrPoly κ Φ true id tyApps cArgs trArgs γt v aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      evalOwnNoAddrPoly κ Φ false id tyApps cArgs trArgs γt v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Shared polymorphic application body for `evalOwnPlace` parameterized by `nst : Bool`
      (`true` for `.poly`, `false` for `.polyNoTrees`). -/
  noncomputable def evalOwnPlacePoly (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) : IProp GF :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let outerLoanPlace? : Option (IProp GF) :=
        match v with
        | .bot => some (live_place_pts_uninit T pc.env p (.own 1) rty.ty)
        | .loanMut ℓ => some iprop(ℓ ↦addr p)
        | .loanShr ℓ _ => some iprop(ℓ ↦addr p)
        | _ => none
      match outerLoanPlace? with
      | some P => P
      | none =>
        let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        match pty with
        | .Int it =>
          iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Int n) rty.ty)
        | .Bool =>
          iprop(∃ b : Bool, ⌜v = .bool b⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Bool b) rty.ty)
        | .Char =>
          iprop(∃ c : UInt32,
            ⌜v = .char c ∧
              [(0xD800, 0xE000), (0x110000, 0x100000000)].any
                (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Int (Int.ofNat c.toNat)) rty.ty)
        | .RawByte =>
          iprop(∃ b : ByteVal, ⌜v = .rawByte b⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Union [[b]]) rty.ty)
        | .FnDef =>
          iprop(⌜v = .fnDef⌝ ∗ live_place_pts T pc.env p (.own 1) (.Tuple []) rty.ty)
        | .FnPtr =>
          iprop(∃ ptr : MrThinPtr, ⌜v = .fnPtr ptr⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Ptr (ptr.widen none)) rty.ty)
        | .RawPtr _ | .DynMetadata _ | .VTablePtr _ =>
          iprop(∃ ptr : MrPtr, ⌜v = .rawPtr ptr⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Ptr ptr) rty.ty)
        | .Never => iprop(⌜False⌝)
        | .PtrMetadata _ =>
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64)
        | .Ref .Mutable inner =>
          match v with
          | .borrowMut ℓ v_in =>
            iprop(∃ p' : MrPlace,
              live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
              (ℓ ↦addr p') ∗
              evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
          | .borrowRes ℓ =>
            iprop(∃ p' : MrPlace,
              live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p'))
          | _ => iprop(⌜False⌝)
        | .Ref .Immutable _ =>
          iprop(∃ (ℓ : Loan) (p' : MrPlace),
            ⌜v = .borrowShr ℓ⌝ ∗
            live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p'))
        | .Box inner _ =>
          let innerApp := TyApp.poly inner tyApps cArgs trArgs
          match v with
          | .box p' inner_v =>
            iprop(∃ (id : AllocId) (sz : Size) (al : Align),
              ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                p'.ptr.metadata = none ∧
                p'.aligned = true ∧
                0 < p'.ptr.thin_pointer.addr ∧
                al.isAligned p'.ptr.thin_pointer.addr = true ∧
                (match TyApp.resolve? T pc κ innerApp false 64 with
                 | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                 | .error _ => False)⌝ ∗
              live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
              stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
              evalOwnPlace κ Φ innerApp γt p' inner_v 64)
          | _ => iprop(⌜False⌝)
        | .Array elem _ =>
          match rty.ty, v with
          | .Array mElem mCount, .array vs =>
            match mElem.layout? T with
            | some (.Sized elemSz _) =>
              if vs.length == mCount.toNat then
                iprop(∃ id off, place_meta T p rty.ty id off ∗
                  evalOwnPlaceArrayElems κ Φ
                    (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz 0 γt vs aliasFuel)
              else iprop(⌜False⌝)
            | _ => iprop(⌜False⌝)
          | _, _ => iprop(⌜False⌝)
        | .Pattern base _ =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (aliasFuel' + 1) ∗
              evalOwnNoAddr κ Φ (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel')
        | .TypeVar depth vid =>
          if depth == 0 then
            match harg : tyApps[vid]? with
            | some a =>
              have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                rw [TyApp.polyWith_sizeOf]; omega
              evalOwnPlace κ Φ a γt p v aliasFuel
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                    trId assocId extraTys extraConsts extraTrs nst with
            | some a =>
              iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                evalOwnPlace κ Φ a γt p v aliasFuel')
            | none =>
              if isPureScalarTy rty.ty then
                iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                  concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)
        | .Adt declId tArgs cArgs' trArgs' =>
          match findAdt? pc.bundle declId,
                resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
          | .ok adt, .ok (mConsts', rTraits') =>
            let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
            let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
            match adt.kind with
            | .Alias inner =>
              match aliasFuel with
              | 0 => iprop(⌜False⌝)
              | aliasFuel' + 1 =>
                guardAliasResolve
                  (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
                  (evalOwnPlace κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs)
                    γt p v aliasFuel')
            | _ =>
              match sem.adtEnv declId with
              | some entry =>
                match TyApp.resolveList? T pc κ subApps true 64 with
                | .ok rSub =>
                  -- Custom ADTs do not decrement `aliasFuel` (`evalStep_customAdt_ne` guards on
                  -- `(Φ a).later` when `isContractive = false`); `concretizesApp κ a` uses default
                  -- fuel `64`, matching `ValOwnPlaceIff` / `ValOwnLaws`.
                  let argPreds := (subApps.zip rSub).map fun (a, r) =>
                    (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                        else { (Φ a).later with concretizes := concretizesApp κ a })
                  (entry.mkPreds argPreds mConsts' rty).ownPlace γt p v
                | .error _ => iprop(⌜False⌝)
              | none =>
                if adt.isBox then
                  match tArgs[0]? with
                  | some inner =>
                    let innerApp := TyApp.poly inner tyApps cArgs trArgs
                    match v with
                    | .box p' inner_v =>
                      iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                        ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                          p'.ptr.metadata = none ∧
                          p'.aligned = true ∧
                          0 < p'.ptr.thin_pointer.addr ∧
                          al.isAligned p'.ptr.thin_pointer.addr = true ∧
                          (match TyApp.resolve? T pc κ innerApp false 64 with
                           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                           | .error _ => False)⌝ ∗
                        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
                        stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                        evalOwnPlace κ Φ innerApp γt p' inner_v 64)
                    | _ => iprop(⌜False⌝)
                  | none => iprop(⌜False⌝)
                else if adt.isUnsafeCell || adt.isUnsafePinned then
                  match v, rty.ty.layout? T with
                  | .unsafeCell cid bs, some (.Sized sz _) =>
                    iprop(⌜bs.length = sz.bytesNat⌝ ∗
                      live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
                      pcellAuth cid (some bs) ∗
                      (∃ q_idle, pcellPark cid 1 q_idle))
                  | _, _ => iprop(⌜False⌝)
                else
                  match adt.kind with
                  | .Struct fields =>
                    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                    match rty.ty, v with
                    | .Tuple sizedFields head none, .tuple vs =>
                      if vs.length == sizedFields.length && vs.length == fieldApps.length then
                        if tupleFieldsAligned T p sizedFields then
                          iprop(∃ id off, place_meta T p rty.ty id off ∗
                            evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ∗
                            ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                              ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                                live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                        else
                          iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                            live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty.ty ∗
                            concretizesList κ aliasFuel fieldApps vs mvs ∗
                            evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel)
                      else iprop(⌜False⌝)
                    | _, _ => iprop(⌜False⌝)
                  | .Enum variants =>
                    match rty.ty, v with
                    | .Enum vmap _ _ size _, .variant d vs =>
                      match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                      | some (_, _, vFields), some var =>
                        let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                        match var.ty with
                        | .Tuple vSized _ none =>
                          if vs.length == vSized.length && vs.length == vFieldApps.length then
                            if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                               tupleFieldsAligned T p vSized then
                              iprop(∃ id off, place_meta T p rty.ty id off ∗
                                evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs aliasFuel ∗
                                ([∗list] e ∈ var.tagger.entries,
                                  ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                                    live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                                ([∗list] g ∈ complementGaps size
                                    (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                                  ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                                    live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                            else
                              iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                                live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty.ty ∗
                                concretizesList κ aliasFuel vFieldApps vs mvs ∗
                                evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)
                          else iprop(⌜False⌝)
                        | _ => iprop(⌜False⌝)
                      | _, _ => iprop(⌜False⌝)
                    | _, _ => iprop(⌜False⌝)
                  | .Union _ =>
                    iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
                      live_place_pts T pc.env p (.own 1) (.Union cs) rty.ty)
                  | .Opaque | .Alias _ => iprop(⌜False⌝)
          | _, _ => iprop(⌜False⌝)
        | .Slice _ | .DynTrait _ _ _ _ _ | .Unsupported _ => iprop(⌜False⌝)
    | _, _, _, _ => iprop(⌜False⌝)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- One-step `ownPlace` interpretation: handles `.bot`/outer loans uniformly, unfolds transparent
      types to `live_place_pts` / per-field `evalOwnPlace` + padding gaps, and calls `Φ` only via
      custom `SemAdtEntry.mkPreds`. -/
  noncomputable def evalOwnPlace (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (t : TyApp)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) : IProp GF :=
    match t with
    | .base i =>
      match κ.tyArgs[i]? with
      | some I => I.ownPlace γt p v
      | none => iprop(⌜False⌝)
    | .assoc c a =>
      match κ.traitArgs[c]?.bind (·.assocSem a) with
      | some I => I.ownPlace γt p v
      | none => iprop(⌜False⌝)
    | .poly id tyApps cArgs trArgs =>
      evalOwnPlacePoly κ Φ true id tyApps cArgs trArgs γt p v aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      evalOwnPlacePoly κ Φ false id tyApps cArgs trArgs γt p v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Shared polymorphic application body for `evalShrPlace` parameterized by `nst : Bool`
      (`true` for `.poly`, `false` for `.polyNoTrees`). -/
  noncomputable def evalShrPlacePoly (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) : IProp GF :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
      match pty with
      | .Int it =>
        iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true⌝ ∗
          live_place_pts T pc.env p (.own q) (.Int n) rty.ty)
      | .Bool =>
        iprop(∃ b : Bool, ⌜v = .bool b⌝ ∗
          live_place_pts T pc.env p (.own q) (.Bool b) rty.ty)
      | .Char =>
        iprop(∃ c : UInt32,
          ⌜v = .char c ∧
            [(0xD800, 0xE000), (0x110000, 0x100000000)].any
              (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false⌝ ∗
          live_place_pts T pc.env p (.own q) (.Int (Int.ofNat c.toNat)) rty.ty)
      | .RawByte =>
        iprop(∃ b : ByteVal, ⌜v = .rawByte b⌝ ∗
          live_place_pts T pc.env p (.own q) (.Union [[b]]) rty.ty)
      | .FnDef =>
        iprop(⌜v = .fnDef⌝ ∗ live_place_pts T pc.env p (.own q) (.Tuple []) rty.ty)
      | .FnPtr =>
        iprop(∃ ptr : MrThinPtr, ⌜v = .fnPtr ptr⌝ ∗
          live_place_pts T pc.env p (.own q) (.Ptr (ptr.widen none)) rty.ty)
      | .RawPtr _ | .DynMetadata _ | .VTablePtr _ =>
        iprop(∃ ptr : MrPtr, ⌜v = .rawPtr ptr⌝ ∗
          live_place_pts T pc.env p (.own q) (.Ptr ptr) rty.ty)
      | .Never => iprop(⌜False⌝)
      | .PtrMetadata _ =>
        iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
          concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64)
      | .Ref .Mutable inner =>
        match v with
        | .borrowMut ℓ v_in =>
          iprop(∃ p' : MrPlace,
            live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
            (ℓ ↦addr p') ∗
            evalShrPlace κ Φ (.poly inner tyApps cArgs trArgs) γt q p' v_in 64)
        | .borrowRes ℓ =>
          iprop(∃ p' : MrPlace,
            live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p'))
        | _ => iprop(⌜False⌝)
      | .Ref .Immutable _ =>
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ⌝ ∗
          live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p'))
      | .Box inner _ =>
        let innerApp := TyApp.poly inner tyApps cArgs trArgs
        match v with
        | .box p' inner_v =>
          iprop(∃ (id : AllocId) (sz : Size) (al : Align),
            ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
              p'.ptr.metadata = none ∧
              p'.aligned = true ∧
              0 < p'.ptr.thin_pointer.addr ∧
              al.isAligned p'.ptr.thin_pointer.addr = true ∧
              (match TyApp.resolve? T pc κ innerApp false 64 with
               | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
               | .error _ => False)⌝ ∗
            live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
            alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
            (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
            evalShrPlace κ Φ innerApp γt q p' inner_v 64)
        | _ => iprop(⌜False⌝)
      | .Array elem _ =>
        match rty.ty, v with
        | .Array mElem mCount, .array vs =>
          match mElem.layout? T with
          | some (.Sized elemSz _) =>
            if vs.length == mCount.toNat then
              iprop(∃ id off, place_meta T p rty.ty id off ∗
                evalShrPlaceArrayElems κ Φ
                  (TyApp.polyWith nst elem tyApps cArgs trArgs) q p elemSz 0 γt vs aliasFuel)
            else iprop(⌜False⌝)
          | _ => iprop(⌜False⌝)
        | _, _ => iprop(⌜False⌝)
      | .Pattern _ _ =>
        -- `.Pattern` types are only shareable for primitive base constructors (enforced by
        -- `ValShare.ShareableNode`), so shared ownership needs only `live_place_pts` +
        -- `concretizesApp` without recursing on `base`.
        match aliasFuel with
        | 0 => iprop(⌜False⌝)
        | aliasFuel' + 1 =>
          iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
            concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (aliasFuel' + 1))
      | .TypeVar depth vid =>
        if depth == 0 then
          match harg : tyApps[vid]? with
          | some a =>
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
              have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [TyApp.polyWith_sizeOf]; omega
            evalShrPlace κ Φ a γt q p v aliasFuel
          | none => iprop(⌜False⌝)
        else iprop(⌜False⌝)
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match aliasFuel with
        | 0 => iprop(⌜False⌝)
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs nst with
          | some a =>
            iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                    r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
              evalShrPlace κ Φ a γt q p v aliasFuel')
          | none =>
            if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)
      | .Adt declId tArgs cArgs' trArgs' =>
        match findAdt? pc.bundle declId,
              resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
        | .ok adt, .ok (mConsts', rTraits') =>
          let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
          let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
          match adt.kind with
          | .Alias inner =>
            match aliasFuel with
            | 0 => iprop(⌜False⌝)
            | aliasFuel' + 1 =>
              guardAliasResolve
                (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
                (evalShrPlace κ Φ (TyApp.polyWith nst inner subApps mConsts' subTrArgs)
                  γt q p v aliasFuel')
          | _ =>
            match sem.adtEnv declId with
            | some entry =>
              match TyApp.resolveList? T pc κ subApps true 64 with
              | .ok rSub =>
                -- Custom ADTs do not decrement `aliasFuel`; `concretizesApp κ a` uses default fuel `64`.
                let argPreds := (subApps.zip rSub).map fun (a, r) =>
                  (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                      else { (Φ a).later with concretizes := concretizesApp κ a })
                (entry.mkPreds argPreds mConsts' rty).shrPlace γt q p v
              | .error _ => iprop(⌜False⌝)
            | none =>
              if adt.isBox then
                match tArgs[0]? with
                | some inner =>
                  let innerApp := TyApp.poly inner tyApps cArgs trArgs
                  match v with
                  | .box p' inner_v =>
                    iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                      ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                        p'.ptr.metadata = none ∧
                        p'.aligned = true ∧
                        0 < p'.ptr.thin_pointer.addr ∧
                        al.isAligned p'.ptr.thin_pointer.addr = true ∧
                        (match TyApp.resolve? T pc κ innerApp false 64 with
                         | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                         | .error _ => False)⌝ ∗
                      live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
                      alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
                      (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
                      evalShrPlace κ Φ innerApp γt q p' inner_v 64)
                  | _ => iprop(⌜False⌝)
                | none => iprop(⌜False⌝)
              else if adt.isUnsafeCell || adt.isUnsafePinned then
                match v, rty.ty.layout? T with
                | .unsafeCellShr cid γ_sh, some (.Sized sz _) =>
                  iprop(∃ id off kind ba asz aal,
                    ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
                    place_meta T p rty.ty id off ∗
                    alloc_info (T := T) id kind ba asz aal ∗
                    (if h : asz.bytesNat > 0 then
                      alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                     else emp) ∗
                    pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
                    CancelableInvariant.own γ_sh q)
                | _, _ => iprop(⌜False⌝)
              else
                match adt.kind with
                | .Struct fields =>
                  let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                  match rty.ty, v with
                  | .Tuple sizedFields head none, .tuple vs =>
                    if vs.length == sizedFields.length && vs.length == fieldApps.length then
                      if tupleFieldsAligned T p sizedFields then
                        iprop(∃ id off, place_meta T p rty.ty id off ∗
                          evalShrPlaceFieldList κ Φ fieldApps q p sizedFields γt vs aliasFuel ∗
                          ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                            ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
                      else
                        iprop(⌜False⌝)
                    else iprop(⌜False⌝)
                  | _, _ => iprop(⌜False⌝)
                | .Enum variants =>
                  match rty.ty, v with
                  | .Enum vmap _ _ size _, .variant d vs =>
                    match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                    | some (_, _, vFields), some var =>
                      let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                      match var.ty with
                      | .Tuple vSized _ none =>
                        if vs.length == vSized.length && vs.length == vFieldApps.length then
                          if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                             tupleFieldsAligned T p vSized then
                            iprop(∃ id off, place_meta T p rty.ty id off ∗
                              evalShrPlaceFieldList κ Φ vFieldApps q p vSized γt vs aliasFuel ∗
                              ([∗list] e ∈ var.tagger.entries,
                                ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                                  live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs) ∗
                              ([∗list] g ∈ complementGaps size
                                  (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                                ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                                  live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
                          else
                            iprop(⌜False⌝)
                        else iprop(⌜False⌝)
                      | _ => iprop(⌜False⌝)
                    | _, _ => iprop(⌜False⌝)
                  | _, _ => iprop(⌜False⌝)
                | .Union _ =>
                  iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
                    live_place_pts T pc.env p (.own q) (.Union cs) rty.ty)
                | .Opaque | .Alias _ => iprop(⌜False⌝)
        | _, _ => iprop(⌜False⌝)
      | .Slice _ | .DynTrait _ _ _ _ _ | .Unsupported _ => iprop(⌜False⌝)
    | _, _, _, _ => iprop(⌜False⌝)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- One-step `shrPlace` interpretation: fractional in `q`, using persistent tokens +
      fractional `live_place_pts` / `live_slice_pts` / `CancelableInvariant.own` / `alloc_alive_nat`
      and calling `Φ` only via custom `SemAdtEntry.mkPreds`. -/
  noncomputable def evalShrPlace (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (t : TyApp)
      (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) : IProp GF :=
    match t with
    | .base i =>
      match κ.tyArgs[i]? with
      | some I => I.shrPlace γt q p v
      | none => iprop(⌜False⌝)
    | .assoc c a =>
      match κ.traitArgs[c]?.bind (·.assocSem a) with
      | some I => I.shrPlace γt q p v
      | none => iprop(⌜False⌝)
    | .poly id tyApps cArgs trArgs =>
      evalShrPlacePoly κ Φ true id tyApps cArgs trArgs γt q p v aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      evalShrPlacePoly κ Φ false id tyApps cArgs trArgs γt q p v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Element/field-wise `evalOwnNoAddr` over aligned lists. -/
  noncomputable def evalOwnNoAddrList (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) :
      List TyApp → LLBCThreadId → List LLBCVal → Nat → IProp GF
    | [], _, [], _ => iprop(emp)
    | t :: ts, γt, v :: vs, aliasFuel =>
      iprop(evalOwnNoAddr κ Φ t γt v aliasFuel ∗ evalOwnNoAddrList κ Φ ts γt vs aliasFuel)
    | _, _, _, _ => iprop(⌜False⌝)
  termination_by _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Field-wise `evalOwnPlace` at `placeOffset p f.1` over sized tuple/enum fields. -/
  noncomputable def evalOwnPlaceFieldList (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) :
      List TyApp → MrPlace → List (Offset × Ty) → LLBCThreadId → List LLBCVal → Nat → IProp GF
    | [], _, [], _, [], _ => iprop(emp)
    | t :: ts, p, f :: fs, γt, v :: vs, aliasFuel =>
      iprop(evalOwnPlace κ Φ t γt (placeOffset p f.1) v aliasFuel ∗
        evalOwnPlaceFieldList κ Φ ts p fs γt vs aliasFuel)
    | _, _, _, _, _, _ => iprop(⌜False⌝)
  termination_by _ _ _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Field-wise `evalShrPlace` at `placeOffset p f.1` over sized tuple/enum fields. -/
  noncomputable def evalShrPlaceFieldList (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) :
      List TyApp → Qp → MrPlace → List (Offset × Ty) → LLBCThreadId → List LLBCVal → Nat → IProp GF
    | [], _, _, [], _, [], _ => iprop(emp)
    | t :: ts, q, p, f :: fs, γt, v :: vs, aliasFuel =>
      iprop(evalShrPlace κ Φ t γt q (placeOffset p f.1) v aliasFuel ∗
        evalShrPlaceFieldList κ Φ ts q p fs γt vs aliasFuel)
    | _, _, _, _, _, _, _ => iprop(⌜False⌝)
  termination_by _ _ _ _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Element-wise `evalOwnPlace` at `placeOffset p ⟨idx * elemSz.raw⟩` for array values. -/
  noncomputable def evalOwnPlaceArrayElems (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (elemApp : TyApp) (p : MrPlace) (elemSz : Size)
      (idx : Nat) (γt : LLBCThreadId) : List LLBCVal → Nat → IProp GF
    | [], _ => iprop(emp)
    | v :: vs, aliasFuel =>
      iprop(evalOwnPlace κ Φ elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v aliasFuel ∗
        evalOwnPlaceArrayElems κ Φ elemApp p elemSz (idx + 1) γt vs aliasFuel)
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Element-wise `evalShrPlace` at `placeOffset p ⟨idx * elemSz.raw⟩` for array values. -/
  noncomputable def evalShrPlaceArrayElems (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size)
      (idx : Nat) (γt : LLBCThreadId) : List LLBCVal → Nat → IProp GF
    | [], _ => iprop(emp)
    | v :: vs, aliasFuel =>
      iprop(evalShrPlace κ Φ elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v aliasFuel ∗
        evalShrPlaceArrayElems κ Φ elemApp q p elemSz (idx + 1) γt vs aliasFuel)
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

theorem evalOwnNoAddr_poly (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      evalOwnNoAddrPoly κ Φ true id tyApps cArgs trArgs γt v aliasFuel := by
  rw [evalOwnNoAddr]

theorem evalOwnNoAddr_polyNoTrees (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalOwnNoAddr κ Φ (.polyNoTrees id tyApps cArgs trArgs) γt v aliasFuel =
      evalOwnNoAddrPoly κ Φ false id tyApps cArgs trArgs γt v aliasFuel := by
  rw [evalOwnNoAddr]

theorem evalOwnNoAddr_polyWith (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalOwnNoAddr κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v aliasFuel =
      evalOwnNoAddrPoly κ Φ nst id tyApps cArgs trArgs γt v aliasFuel := by
  cases nst <;> simp [evalOwnNoAddr_poly, evalOwnNoAddr_polyNoTrees]

theorem evalOwnPlace_poly (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      evalOwnPlacePoly κ Φ true id tyApps cArgs trArgs γt p v aliasFuel := by
  rw [evalOwnPlace]

theorem evalOwnPlace_polyNoTrees (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalOwnPlace κ Φ (.polyNoTrees id tyApps cArgs trArgs) γt p v aliasFuel =
      evalOwnPlacePoly κ Φ false id tyApps cArgs trArgs γt p v aliasFuel := by
  rw [evalOwnPlace]

theorem evalOwnPlace_polyWith (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      evalOwnPlacePoly κ Φ nst id tyApps cArgs trArgs γt p v aliasFuel := by
  cases nst <;> simp [evalOwnPlace_poly, evalOwnPlace_polyNoTrees]

theorem evalShrPlace_poly (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalShrPlace κ Φ (.poly id tyApps cArgs trArgs) γt q p v aliasFuel =
      evalShrPlacePoly κ Φ true id tyApps cArgs trArgs γt q p v aliasFuel := by
  rw [evalShrPlace]

theorem evalShrPlace_polyNoTrees (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalShrPlace κ Φ (.polyNoTrees id tyApps cArgs trArgs) γt q p v aliasFuel =
      evalShrPlacePoly κ Φ false id tyApps cArgs trArgs γt q p v aliasFuel := by
  rw [evalShrPlace]

theorem evalShrPlace_polyWith (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat := 64) :
    evalShrPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v aliasFuel =
      evalShrPlacePoly κ Φ nst id tyApps cArgs trArgs γt q p v aliasFuel := by
  cases nst <;> simp [evalShrPlace_poly, evalShrPlace_polyNoTrees]

/-- Contractive one-step semantic operator `evalStep κ : (TyApp → SemTyPreds GF) → (TyApp → SemTyPreds GF)`.
    `concretizes` is `concretizesApp κ t` (non-recursive in `Φ`); `ownNoAddr`, `ownPlace`, and
    `shrPlace` call `Φ` only via custom `SemAdtEntry.mkPreds` (guarded by `▷` when
    `entry.isContractive = false`). -/
noncomputable def evalStep (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (t : TyApp) : SemTyPreds GF where
  concretizes := concretizesApp κ t
  ownNoAddr := evalOwnNoAddr κ Φ t
  ownPlace := evalOwnPlace κ Φ t
  shrPlace := evalShrPlace κ Φ t

private theorem evalStep_customAdt_ne {n : Nat}
    (κ : InstCtx T GF pc sem) (entry : SemAdtEntry T GF pc)
    {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
    (subApps : List TyApp) (rSub : List ResolvedTy) (mConsts' : List Int) (rty : ResolvedTy) :
    entry.mkPreds ((subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then { Φ₁ a with concretizes := concretizesApp κ a }
          else { (Φ₁ a).later with concretizes := concretizesApp κ a })) mConsts' rty ≡{n}≡
    entry.mkPreds ((subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then { Φ₂ a with concretizes := concretizesApp κ a }
          else { (Φ₂ a).later with concretizes := concretizesApp κ a })) mConsts' rty := by
  cases hc : entry.isContractive
  · refine entry.mkPreds_ne ?_ ?_
    · simp only [List.map_map, Function.comp_def]
    · induction (subApps.zip rSub) with
      | nil => exact .nil
      | cons hd tl ih =>
        rcases hd with ⟨a, r⟩
        refine .cons ?_ ih
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hl : OFE.DistLater n
            { Φ₁ a with concretizes := concretizesApp κ a }
            { Φ₂ a with concretizes := concretizesApp κ a } := by
          intro m hm
          have hd := SemTyPreds.dist_iff.mp (hdist m hm a)
          exact SemTyPreds.dist_iff.mpr ⟨fun _ _ => .rfl, hd.2.1, hd.2.2.1, hd.2.2.2⟩
        exact SemTyPreds.dist_later_eq_concretizes
          (P := { Φ₁ a with concretizes := concretizesApp κ a })
          (Q := { Φ₂ a with concretizes := concretizesApp κ a }) rfl hl
  · refine entry.mkPreds_contractive hc ?_ ?_
    · simp only [List.map_map, Function.comp_def]
    · induction (subApps.zip rSub) with
      | nil => exact .nil
      | cons hd tl ih =>
        rcases hd with ⟨a, r⟩
        refine .cons ?_ ih
        simp only [↓reduceIte]
        intro m hm
        have hd := SemTyPreds.dist_iff.mp (hdist m hm a)
        exact SemTyPreds.dist_iff.mpr ⟨fun _ _ => .rfl, hd.2.1, hd.2.2.1, hd.2.2.2⟩

private noncomputable def evalOwnNoAddrAdtBody (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fList : List TyApp → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (nst : Bool := true) :
    IProp GF :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner =>
      match aliasFuel with
      | 0 => iprop(⌜False⌝)
      | aliasFuel' + 1 =>
        guardAliasResolve
          (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
          (fAlias inner subApps mConsts' subTrArgs aliasFuel')
    | _ =>
      match sem.adtEnv declId with
      | some entry =>
        match TyApp.resolveList? T pc κ subApps true 64 with
        | .ok rSub =>
          let argPreds := (subApps.zip rSub).map fun (a, r) =>
            (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                else { (Φ a).later with concretizes := concretizesApp κ a })
          (entry.mkPreds argPreds mConsts' rty).ownNoAddr γt v
        | .error _ => iprop(⌜False⌝)
      | none =>
        if adt.isBox then
          match tArgs[0]? with
          | some inner =>
            let innerApp := TyApp.poly inner tyApps cArgs trArgs
            match v with
            | .box p' inner_v =>
              iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                  p'.ptr.metadata = none ∧
                  p'.aligned = true ∧
                  0 < p'.ptr.thin_pointer.addr ∧
                  al.isAligned p'.ptr.thin_pointer.addr = true ∧
                  (match TyApp.resolve? T pc κ innerApp false 64 with
                   | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                   | .error _ => False)⌝ ∗
                stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                fBox innerApp p' inner_v)
            | _ => iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else if adt.isUnsafeCell || adt.isUnsafePinned then
          match v, rty.ty.layout? T with
          | .unsafeCell cid bs, some (.Sized sz _) =>
            iprop(⌜bs.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs) ∗
              (∃ q_idle, pcellPark cid 1 q_idle))
          | _, _ => iprop(⌜False⌝)
        else
          match adt.kind with
          | .Struct fields =>
            match rty.ty, v with
            | .Tuple _ _ none, .tuple vs =>
              iprop(⌜vs.length = fields.length⌝ ∗
                fList (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs)
            | _, _ => iprop(⌜False⌝)
          | .Enum variants =>
            match rty.ty, v with
            | .Enum vmap _ _ _ _, .variant d vs =>
              match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
              | some (_, _, vFields), some _ =>
                iprop(⌜vs.length = vFields.length⌝ ∗
                  fList (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs)
              | _, _ => iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Union _ =>
            iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalOwnNoAddr_adt_ne {n : Nat} (κ : InstCtx T GF pc sem)
    {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (fAlias₁ fAlias₂ : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fList₁ fList₂ : List TyApp → List LLBCVal → IProp GF)
    (hAlias : ∀ inner subApps mConsts' subTrArgs aliasFuel',
      aliasFuel = aliasFuel' + 1 →
      fAlias₁ inner subApps mConsts' subTrArgs aliasFuel' ≡{n}≡
        fAlias₂ inner subApps mConsts' subTrArgs aliasFuel')
    (hBox : ∀ innerApp p' inner_v, sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ innerApp p' inner_v)
    (hList : ∀ ts vs, sizeOf vs < sizeOf v → fList₁ ts vs ≡{n}≡ fList₂ ts vs)
    (nst : Bool := true) :
    evalOwnNoAddrAdtBody κ Φ₁ fAlias₁ fBox₁ fList₁ rty rTys tyApps cArgs rTrs trArgs γt v aliasFuel
      declId tArgs cArgs' trArgs' nst ≡{n}≡
    evalOwnNoAddrAdtBody κ Φ₂ fAlias₂ fBox₂ fList₂ rty rTys tyApps cArgs rTrs trArgs γt v aliasFuel
      declId tArgs cArgs' trArgs' nst := by
  unfold evalOwnNoAddrAdtBody
  dsimp only
  cases findAdt? pc.bundle declId with
  | error _ => dsimp only; exact .rfl
  | ok adt =>
    cases resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => dsimp only; exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      cases adt.kind with
      | Alias inner =>
        cases aliasFuel with
        | zero => exact .rfl
        | succ aliasFuel' =>
          exact guardAliasResolve_dist _ (hAlias inner
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') aliasFuel' rfl)
      | _ =>
        dsimp only
        cases sem.adtEnv declId with
        | some entry =>
          cases TyApp.resolveList? T pc κ
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
          | error _ => exact .rfl
          | ok rSub =>
            exact (SemTyPreds.dist_iff.mp
              (evalStep_customAdt_ne κ entry hdist _ rSub mConsts' rty)).2.1 γt v
        | none =>
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte]
            cases tArgs[0]? with
            | none => exact .rfl
            | some inner =>
              cases v with
              | box p' inner_v =>
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl
                  (hBox (TyApp.poly inner tyApps cArgs trArgs) p' inner_v
                    (by simp only [LLBCVal.box.sizeOf_spec]; omega)))
              | _ => exact .rfl
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
            by_cases huc : adt.isUnsafeCell || adt.isUnsafePinned
            · simp only [huc, ↓reduceIte]; exact .rfl
            · simp only [huc, Bool.false_eq_true, ↓reduceIte]
              first
              | exact .rfl
              | (cases rty.ty with
                 | Tuple _ _ tail =>
                   cases tail with
                   | some _ => dsimp only; exact .rfl
                   | none =>
                     cases v with
                     | tuple vs =>
                       exact sep_ne.ne .rfl
                         (hList _ vs (by simp only [LLBCVal.tuple.sizeOf_spec]; omega))
                     | _ => dsimp only; exact .rfl
                 | _ => dsimp only; exact .rfl)
              | (rename_i variants
                 cases rty.ty with
                 | Enum vmap _ _ _ _ =>
                   cases v with
                   | variant d vs =>
                     dsimp only
                     cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                     | none => exact .rfl
                     | some _ =>
                       cases hvm : vmap.get d with
                       | none => exact .rfl
                       | some _ =>
                         exact sep_ne.ne .rfl
                           (hList _ vs (by simp only [LLBCVal.variant.sizeOf_spec]; omega))
                   | _ => dsimp only; exact .rfl
                 | _ => dsimp only; exact .rfl)

private noncomputable def evalOwnPlaceAdtBody (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (fList : List TyApp → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (nst : Bool := true) :
    IProp GF :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner =>
      match aliasFuel with
      | 0 => iprop(⌜False⌝)
      | aliasFuel' + 1 =>
        guardAliasResolve
          (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
          (fAlias inner subApps mConsts' subTrArgs aliasFuel')
    | _ =>
      match sem.adtEnv declId with
      | some entry =>
        match TyApp.resolveList? T pc κ subApps true 64 with
        | .ok rSub =>
          let argPreds := (subApps.zip rSub).map fun (a, r) =>
            (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                else { (Φ a).later with concretizes := concretizesApp κ a })
          (entry.mkPreds argPreds mConsts' rty).ownPlace γt p v
        | .error _ => iprop(⌜False⌝)
      | none =>
        if adt.isBox then
          match tArgs[0]? with
          | some inner =>
            let innerApp := TyApp.poly inner tyApps cArgs trArgs
            match v with
            | .box p' inner_v =>
              iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                  p'.ptr.metadata = none ∧
                  p'.aligned = true ∧
                  0 < p'.ptr.thin_pointer.addr ∧
                  al.isAligned p'.ptr.thin_pointer.addr = true ∧
                  (match TyApp.resolve? T pc κ innerApp false 64 with
                   | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                   | .error _ => False)⌝ ∗
                live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
                stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                fBox innerApp p' inner_v)
            | _ => iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else if adt.isUnsafeCell || adt.isUnsafePinned then
          match v, rty.ty.layout? T with
          | .unsafeCell cid bs, some (.Sized sz _) =>
            iprop(⌜bs.length = sz.bytesNat⌝ ∗
              live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
              pcellAuth cid (some bs) ∗
              (∃ q_idle, pcellPark cid 1 q_idle))
          | _, _ => iprop(⌜False⌝)
        else
          match adt.kind with
          | .Struct fields =>
            let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
            match rty.ty, v with
            | .Tuple sizedFields head none, .tuple vs =>
              if vs.length == sizedFields.length && vs.length == fieldApps.length then
                if tupleFieldsAligned T p sizedFields then
                  iprop(∃ id off, place_meta T p rty.ty id off ∗
                    fFields fieldApps sizedFields vs ∗
                    ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                      ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                else
                  iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                    live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty.ty ∗
                    concretizesList κ aliasFuel fieldApps vs mvs ∗
                    fList fieldApps vs)
              else iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Enum variants =>
            match rty.ty, v with
            | .Enum vmap _ _ size _, .variant d vs =>
              match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
              | some (_, _, vFields), some var =>
                let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                match var.ty with
                | .Tuple vSized _ none =>
                  if vs.length == vSized.length && vs.length == vFieldApps.length then
                    if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                       tupleFieldsAligned T p vSized then
                      iprop(∃ id off, place_meta T p rty.ty id off ∗
                        fFields vFieldApps vSized vs ∗
                        ([∗list] e ∈ var.tagger.entries,
                          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                        ([∗list] g ∈ complementGaps size
                            (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                    else
                      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                        live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty.ty ∗
                        concretizesList κ aliasFuel vFieldApps vs mvs ∗
                        fList vFieldApps vs)
                  else iprop(⌜False⌝)
                | _ => iprop(⌜False⌝)
              | _, _ => iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Union _ =>
            iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
              live_place_pts T pc.env p (.own 1) (.Union cs) rty.ty)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalOwnPlace_adt_ne {n : Nat} (κ : InstCtx T GF pc sem)
    {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (fAlias₁ fAlias₂ : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields₁ fFields₂ : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (fList₁ fList₂ : List TyApp → List LLBCVal → IProp GF)
    (hAlias : ∀ inner subApps mConsts' subTrArgs aliasFuel',
      aliasFuel = aliasFuel' + 1 →
      fAlias₁ inner subApps mConsts' subTrArgs aliasFuel' ≡{n}≡
        fAlias₂ inner subApps mConsts' subTrArgs aliasFuel')
    (hBox : ∀ innerApp p' inner_v, sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ innerApp p' inner_v)
    (hFields : ∀ ts fs vs, sizeOf vs < sizeOf v → fFields₁ ts fs vs ≡{n}≡ fFields₂ ts fs vs)
    (hList : ∀ ts vs, sizeOf vs < sizeOf v → fList₁ ts vs ≡{n}≡ fList₂ ts vs)
    (nst : Bool := true) :
    evalOwnPlaceAdtBody κ Φ₁ fAlias₁ fBox₁ fFields₁ fList₁ rty rTys tyApps cArgs rTrs trArgs
      γt p v aliasFuel declId tArgs cArgs' trArgs' nst ≡{n}≡
    evalOwnPlaceAdtBody κ Φ₂ fAlias₂ fBox₂ fFields₂ fList₂ rty rTys tyApps cArgs rTrs trArgs
      γt p v aliasFuel declId tArgs cArgs' trArgs' nst := by
  unfold evalOwnPlaceAdtBody
  dsimp only
  cases findAdt? pc.bundle declId with
  | error _ => dsimp only; exact .rfl
  | ok adt =>
    cases resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => dsimp only; exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      cases adt.kind with
      | Alias inner =>
        cases aliasFuel with
        | zero => exact .rfl
        | succ aliasFuel' =>
          exact guardAliasResolve_dist _ (hAlias inner
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') aliasFuel' rfl)
      | _ =>
        dsimp only
        cases sem.adtEnv declId with
        | some entry =>
          cases TyApp.resolveList? T pc κ
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
          | error _ => exact .rfl
          | ok rSub =>
            exact (SemTyPreds.dist_iff.mp
              (evalStep_customAdt_ne κ entry hdist _ rSub mConsts' rty)).2.2.1 γt p v
        | none =>
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte]
            cases tArgs[0]? with
            | none => exact .rfl
            | some inner =>
              cases v with
              | box p' inner_v =>
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl
                  (hBox (TyApp.poly inner tyApps cArgs trArgs) p' inner_v
                    (by simp only [LLBCVal.box.sizeOf_spec]; omega))))
              | _ => exact .rfl
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
            by_cases huc : adt.isUnsafeCell || adt.isUnsafePinned
            · simp only [huc, ↓reduceIte]; exact .rfl
            · simp only [huc, Bool.false_eq_true, ↓reduceIte]
              first
              | exact .rfl
              | (rename_i fields
                 cases rty.ty with
                 | Tuple sizedFields head tail =>
                   cases tail with
                   | some _ => dsimp only; exact .rfl
                   | none =>
                     cases v with
                     | tuple vs =>
                       dsimp only
                       by_cases hlen : (vs.length == sizedFields.length &&
                           vs.length == (fields.map (fun fid => TyApp.poly fid
                             (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                             mConsts'
                             (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length)
                       · simp only [hlen, ↓reduceIte]
                         by_cases hal : tupleFieldsAligned T p sizedFields
                         · simp only [hal, ↓reduceIte]
                           refine exists_ne fun _ => exists_ne fun _ =>
                             sep_ne.ne .rfl (sep_ne.ne ?_ .rfl)
                           exact hFields _ sizedFields vs (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                         · simp only [hal, Bool.false_eq_true, ↓reduceIte]
                           refine exists_ne fun _ => sep_ne.ne .rfl
                             (sep_ne.ne .rfl (sep_ne.ne .rfl
                               (hList _ vs (by simp only [LLBCVal.tuple.sizeOf_spec]; omega))))
                       · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                     | _ => dsimp only; exact .rfl
                 | _ => dsimp only; exact .rfl)
              | (rename_i variants
                 cases rty.ty with
                 | Enum vmap _ _ size _ =>
                   cases v with
                   | variant d vs =>
                     dsimp only
                     cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                     | none => exact .rfl
                     | some vd =>
                       cases hvm : vmap.get d with
                       | none => exact .rfl
                       | some var =>
                         rcases vd with ⟨_, _, vFields⟩
                         dsimp only
                         cases var.ty with
                         | Tuple vSized _ tail =>
                           cases tail with
                           | some _ => dsimp only; exact .rfl
                           | none =>
                             dsimp only
                             by_cases hlen : (vs.length == vSized.length &&
                                 vs.length == (vFields.map (fun fid => TyApp.poly fid
                                   (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                   mConsts'
                                   (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length)
                             · simp only [hlen, ↓reduceIte]
                               by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                   (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized)
                               · simp only [hok, ↓reduceIte]
                                 refine exists_ne fun _ => exists_ne fun _ =>
                                   sep_ne.ne .rfl (sep_ne.ne ?_ (sep_ne.ne .rfl .rfl))
                                 exact hFields _ vSized vs
                                   (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                               · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                                 refine exists_ne fun _ => sep_ne.ne .rfl
                                   (sep_ne.ne .rfl (sep_ne.ne .rfl
                                     (hList _ vs (by simp only [LLBCVal.variant.sizeOf_spec]; omega))))
                             · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                         | _ => dsimp only; exact .rfl
                   | _ => dsimp only; exact .rfl
                 | _ => dsimp only; exact .rfl)

private noncomputable def evalShrPlaceAdtBody (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (nst : Bool := true) :
    IProp GF :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner =>
      match aliasFuel with
      | 0 => iprop(⌜False⌝)
      | aliasFuel' + 1 =>
        guardAliasResolve
          (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
          (fAlias inner subApps mConsts' subTrArgs aliasFuel')
    | _ =>
      match sem.adtEnv declId with
      | some entry =>
        match TyApp.resolveList? T pc κ subApps true 64 with
        | .ok rSub =>
          let argPreds := (subApps.zip rSub).map fun (a, r) =>
            (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                else { (Φ a).later with concretizes := concretizesApp κ a })
          (entry.mkPreds argPreds mConsts' rty).shrPlace γt q p v
        | .error _ => iprop(⌜False⌝)
      | none =>
        if adt.isBox then
          match tArgs[0]? with
          | some inner =>
            let innerApp := TyApp.poly inner tyApps cArgs trArgs
            match v with
            | .box p' inner_v =>
              iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                  p'.ptr.metadata = none ∧
                  p'.aligned = true ∧
                  0 < p'.ptr.thin_pointer.addr ∧
                  al.isAligned p'.ptr.thin_pointer.addr = true ∧
                  (match TyApp.resolve? T pc κ innerApp false 64 with
                   | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                   | .error _ => False)⌝ ∗
                live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
                alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
                (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
                fBox innerApp p' inner_v)
            | _ => iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else if adt.isUnsafeCell || adt.isUnsafePinned then
          match v, rty.ty.layout? T with
          | .unsafeCellShr cid γ_sh, some (.Sized sz _) =>
            iprop(∃ id off kind ba asz aal,
              ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
              place_meta T p rty.ty id off ∗
              alloc_info (T := T) id kind ba asz aal ∗
              (if h : asz.bytesNat > 0 then
                alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat
               else emp) ∗
              pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
              CancelableInvariant.own γ_sh q)
          | _, _ => iprop(⌜False⌝)
        else
          match adt.kind with
          | .Struct fields =>
            let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
            match rty.ty, v with
            | .Tuple sizedFields head none, .tuple vs =>
              if vs.length == sizedFields.length && vs.length == fieldApps.length then
                if tupleFieldsAligned T p sizedFields then
                  iprop(∃ id off, place_meta T p rty.ty id off ∗
                    fFields fieldApps sizedFields vs ∗
                    ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                      ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
                else
                  iprop(⌜False⌝)
              else iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Enum variants =>
            match rty.ty, v with
            | .Enum vmap _ _ size _, .variant d vs =>
              match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
              | some (_, _, vFields), some var =>
                let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                match var.ty with
                | .Tuple vSized _ none =>
                  if vs.length == vSized.length && vs.length == vFieldApps.length then
                    if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                       tupleFieldsAligned T p vSized then
                      iprop(∃ id off, place_meta T p rty.ty id off ∗
                        fFields vFieldApps vSized vs ∗
                        ([∗list] e ∈ var.tagger.entries,
                          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs) ∗
                        ([∗list] g ∈ complementGaps size
                            (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
                    else
                      iprop(⌜False⌝)
                  else iprop(⌜False⌝)
                | _ => iprop(⌜False⌝)
              | _, _ => iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Union _ =>
            iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
              live_place_pts T pc.env p (.own q) (.Union cs) rty.ty)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalShrPlace_adt_ne {n : Nat} (κ : InstCtx T GF pc sem)
    {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (fAlias₁ fAlias₂ : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields₁ fFields₂ : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (hAlias : ∀ inner subApps mConsts' subTrArgs aliasFuel',
      aliasFuel = aliasFuel' + 1 →
      fAlias₁ inner subApps mConsts' subTrArgs aliasFuel' ≡{n}≡
        fAlias₂ inner subApps mConsts' subTrArgs aliasFuel')
    (hBox : ∀ innerApp p' inner_v, sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ innerApp p' inner_v)
    (hFields : ∀ ts fs vs, sizeOf vs < sizeOf v → fFields₁ ts fs vs ≡{n}≡ fFields₂ ts fs vs)
    (nst : Bool := true) :
    evalShrPlaceAdtBody κ Φ₁ fAlias₁ fBox₁ fFields₁ rty rTys tyApps cArgs rTrs trArgs
      γt q p v aliasFuel declId tArgs cArgs' trArgs' nst ≡{n}≡
    evalShrPlaceAdtBody κ Φ₂ fAlias₂ fBox₂ fFields₂ rty rTys tyApps cArgs rTrs trArgs
      γt q p v aliasFuel declId tArgs cArgs' trArgs' nst := by
  unfold evalShrPlaceAdtBody
  dsimp only
  cases findAdt? pc.bundle declId with
  | error _ => dsimp only; exact .rfl
  | ok adt =>
    cases resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => dsimp only; exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      cases adt.kind with
      | Alias inner =>
        cases aliasFuel with
        | zero => exact .rfl
        | succ aliasFuel' =>
          exact guardAliasResolve_dist _ (hAlias inner
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') aliasFuel' rfl)
      | _ =>
        dsimp only
        cases sem.adtEnv declId with
        | some entry =>
          cases TyApp.resolveList? T pc κ
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
          | error _ => exact .rfl
          | ok rSub =>
            exact (SemTyPreds.dist_iff.mp
              (evalStep_customAdt_ne κ entry hdist _ rSub mConsts' rty)).2.2.2 γt q p v
        | none =>
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte]
            cases tArgs[0]? with
            | none => exact .rfl
            | some inner =>
              cases v with
              | box p' inner_v =>
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl
                  (hBox (TyApp.poly inner tyApps cArgs trArgs) p' inner_v
                    (by simp only [LLBCVal.box.sizeOf_spec]; omega)))))
              | _ => exact .rfl
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
            by_cases huc : adt.isUnsafeCell || adt.isUnsafePinned
            · simp only [huc, ↓reduceIte]; exact .rfl
            · simp only [huc, Bool.false_eq_true, ↓reduceIte]
              first
              | exact .rfl
              | (rename_i fields
                 cases rty.ty with
                 | Tuple sizedFields head tail =>
                   cases tail with
                   | some _ => dsimp only; exact .rfl
                   | none =>
                     cases v with
                     | tuple vs =>
                       dsimp only
                       by_cases hlen : (vs.length == sizedFields.length &&
                           vs.length == (fields.map (fun fid => TyApp.poly fid
                             (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                             mConsts'
                             (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length)
                       · simp only [hlen, ↓reduceIte]
                         by_cases hal : tupleFieldsAligned T p sizedFields
                         · simp only [hal, ↓reduceIte]
                           refine exists_ne fun _ => exists_ne fun _ =>
                             sep_ne.ne .rfl (sep_ne.ne ?_ .rfl)
                           exact hFields _ sizedFields vs (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                         · simp only [hal, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                       · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                     | _ => dsimp only; exact .rfl
                 | _ => dsimp only; exact .rfl)
              | (rename_i variants
                 cases rty.ty with
                 | Enum vmap _ _ size _ =>
                   cases v with
                   | variant d vs =>
                     dsimp only
                     cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                     | none => exact .rfl
                     | some vd =>
                       cases hvm : vmap.get d with
                       | none => exact .rfl
                       | some var =>
                         rcases vd with ⟨_, _, vFields⟩
                         dsimp only
                         cases var.ty with
                         | Tuple vSized _ tail =>
                           cases tail with
                           | some _ => dsimp only; exact .rfl
                           | none =>
                             dsimp only
                             by_cases hlen : (vs.length == vSized.length &&
                                 vs.length == (vFields.map (fun fid => TyApp.poly fid
                                   (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                   mConsts'
                                   (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length)
                             · simp only [hlen, ↓reduceIte]
                               by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                   (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized)
                               · simp only [hok, ↓reduceIte]
                                 refine exists_ne fun _ => exists_ne fun _ =>
                                   sep_ne.ne .rfl (sep_ne.ne ?_ (sep_ne.ne .rfl .rfl))
                                 exact hFields _ vSized vs
                                   (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                               · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                             · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                         | _ => dsimp only; exact .rfl
                   | _ => dsimp only; exact .rfl
                 | _ => dsimp only; exact .rfl)

mutual
  private theorem evalOwnNoAddrPoly_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
      evalOwnNoAddrPoly κ Φ₁ nst id tyApps cArgs trArgs γt v aliasFuel ≡{n}≡
        evalOwnNoAddrPoly κ Φ₂ nst id tyApps cArgs trArgs γt v aliasFuel := by
    unfold evalOwnNoAddrPoly
    cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => exact .rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact .rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact .rfl
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ => exact .rfl
          | ok pty =>
            dsimp only
            cases houter : (match v with
              | .bot | .loanMut _ | .loanShr _ _ => some (iprop(⌜False⌝) : IProp GF)
              | _ => none) with
            | some _ => dsimp only; exact .rfl
            | none =>
              dsimp only
              cases pty with
              | Ref rk inner =>
                cases rk with
                | Immutable => exact .rfl
                | Mutable =>
                  cases v with
                  | borrowMut _ v_in =>
                    refine exists_ne fun p' => sep_ne.ne .rfl ?_
                    exact evalOwnPlace_ne κ hdist (.poly inner tyApps cArgs trArgs) γt p' v_in 64
                  | _ => exact .rfl
              | Box inner _ =>
                cases v with
                | box p' inner_v =>
                  refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                  exact sep_ne.ne .rfl (sep_ne.ne .rfl
                    (evalOwnPlace_ne κ hdist (.poly inner tyApps cArgs trArgs) γt p' inner_v 64))
                | _ => exact .rfl
              | Array elem _ =>
                cases rty.ty with
                | Array _ mCount =>
                  cases v with
                  | array vs =>
                    exact sep_ne.ne .rfl
                      (evalOwnNoAddrList_ne κ hdist
                        (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs))
                        γt vs aliasFuel)
                  | _ => exact .rfl
                | _ => exact .rfl
              | Pattern base _ =>
                cases aliasFuel with
                | zero => exact .rfl
                | succ aliasFuel' =>
                  exact evalOwnNoAddr_ne κ hdist
                    (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel'
              | TypeVar depth vid =>
                by_cases hd : depth == 0
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => exact .rfl
                  | some a =>
                    have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                      have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      rw [TyApp.polyWith_sizeOf]; omega
                    exact evalOwnNoAddr_ne κ hdist a γt v aliasFuel
                · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact .rfl
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                cases aliasFuel with
                | zero => exact .rfl
                | succ aliasFuel' =>
                  dsimp only
                  cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                      trId assocId extraTys extraConsts extraTrs nst with
                  | none => exact .rfl
                  | some a =>
                    exact sep_ne.ne .rfl (evalOwnNoAddr_ne κ hdist a γt v aliasFuel')
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                exact evalOwnNoAddr_adt_ne κ hdist rty rTys tyApps cArgs rTrs trArgs γt v aliasFuel
                  declId tArgs cArgs' trArgs'
                  (fun inner subApps mConsts' subTrArgs af' => evalOwnNoAddr κ Φ₁
                    (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v af')
                  (fun inner subApps mConsts' subTrArgs af' => evalOwnNoAddr κ Φ₂
                    (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v af')
                  (fun innerApp p' inner_v => evalOwnPlace κ Φ₁ innerApp γt p' inner_v 64)
                  (fun innerApp p' inner_v => evalOwnPlace κ Φ₂ innerApp γt p' inner_v 64)
                  (fun ts vs => evalOwnNoAddrList κ Φ₁ ts γt vs aliasFuel)
                  (fun ts vs => evalOwnNoAddrList κ Φ₂ ts γt vs aliasFuel)
                  (fun inner subApps mConsts' subTrArgs aliasFuel' haf => by
                    subst haf
                    exact evalOwnNoAddr_ne κ hdist
                      (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v aliasFuel')
                  (fun innerApp p' inner_v _hlt =>
                    evalOwnPlace_ne κ hdist innerApp γt p' inner_v 64)
                  (fun ts vs _hlt => evalOwnNoAddrList_ne κ hdist ts γt vs aliasFuel)
                  nst
              | _ => try dsimp only; exact .rfl
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnNoAddr_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
      evalOwnNoAddr κ Φ₁ t γt v aliasFuel ≡{n}≡ evalOwnNoAddr κ Φ₂ t γt v aliasFuel := by
    cases t with
    | base _ | assoc _ _ => unfold evalOwnNoAddr; exact .rfl
    | poly id tyApps cArgs trArgs =>
      unfold evalOwnNoAddr
      exact evalOwnNoAddrPoly_ne κ hdist true id tyApps cArgs trArgs γt v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold evalOwnNoAddr
      exact evalOwnNoAddrPoly_ne κ hdist false id tyApps cArgs trArgs γt v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalOwnPlacePoly_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
      evalOwnPlacePoly κ Φ₁ nst id tyApps cArgs trArgs γt p v aliasFuel ≡{n}≡
        evalOwnPlacePoly κ Φ₂ nst id tyApps cArgs trArgs γt p v aliasFuel := by
    unfold evalOwnPlacePoly
    cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => exact .rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact .rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact .rfl
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ => exact .rfl
          | ok pty =>
            dsimp only
            cases houter : (match v with
                | .bot => some (live_place_pts_uninit T pc.env p (.own 1) rty.ty)
                | .loanMut ℓ => some (iprop(ℓ ↦addr p) : IProp GF)
                | .loanShr ℓ _ => some (iprop(ℓ ↦addr p) : IProp GF)
                | _ => none) with
            | some _ => dsimp only; exact .rfl
            | none =>
              dsimp only
              cases pty with
              | Ref rk inner =>
                cases rk with
                | Immutable => exact .rfl
                | Mutable =>
                  cases v with
                  | borrowMut _ v_in =>
                    refine exists_ne fun p' => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                    exact evalOwnPlace_ne κ hdist (.poly inner tyApps cArgs trArgs) γt p' v_in 64
                  | _ => exact .rfl
              | Box inner _ =>
                cases v with
                | box p' inner_v =>
                  refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                  exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl
                    (evalOwnPlace_ne κ hdist (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)))
                | _ => exact .rfl
              | Array elem _ =>
                cases hrt : rty.ty with
                | Array mElem mCount =>
                  cases hv : v with
                  | array vs =>
                    dsimp only
                    cases hlay : mElem.layout? T with
                    | none => exact .rfl
                    | some lay =>
                      cases lay with
                      | Sized elemSz _ =>
                        dsimp only
                        by_cases hlen : (vs.length == mCount.toNat)
                        · simp only [hlen, ↓reduceIte]
                          refine exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl ?_
                          exact evalOwnPlaceArrayElems_ne κ hdist
                            (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz 0 γt vs aliasFuel
                        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                      | _ => exact .rfl
                  | _ => dsimp only; exact .rfl
                | _ => dsimp only; exact .rfl
              | Pattern base _ =>
                cases aliasFuel with
                | zero => exact .rfl
                | succ aliasFuel' =>
                  refine exists_ne fun _ => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                  exact evalOwnNoAddr_ne κ hdist
                    (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel'
              | TypeVar depth vid =>
                by_cases hd : depth == 0
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => exact .rfl
                  | some a =>
                    have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                      have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      rw [TyApp.polyWith_sizeOf]; omega
                    exact evalOwnPlace_ne κ hdist a γt p v aliasFuel
                · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact .rfl
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                cases aliasFuel with
                | zero => exact .rfl
                | succ aliasFuel' =>
                  dsimp only
                  cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                      trId assocId extraTys extraConsts extraTrs nst with
                  | none => exact .rfl
                  | some a =>
                    exact sep_ne.ne .rfl (evalOwnPlace_ne κ hdist a γt p v aliasFuel')
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                exact evalOwnPlace_adt_ne κ hdist rty rTys tyApps cArgs rTrs trArgs γt p v aliasFuel
                  declId tArgs cArgs' trArgs'
                  (fun inner subApps mConsts' subTrArgs af' => evalOwnPlace κ Φ₁
                    (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af')
                  (fun inner subApps mConsts' subTrArgs af' => evalOwnPlace κ Φ₂
                    (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af')
                  (fun innerApp p' inner_v => evalOwnPlace κ Φ₁ innerApp γt p' inner_v 64)
                  (fun innerApp p' inner_v => evalOwnPlace κ Φ₂ innerApp γt p' inner_v 64)
                  (fun ts fs vs => evalOwnPlaceFieldList κ Φ₁ ts p fs γt vs aliasFuel)
                  (fun ts fs vs => evalOwnPlaceFieldList κ Φ₂ ts p fs γt vs aliasFuel)
                  (fun ts vs => evalOwnNoAddrList κ Φ₁ ts γt vs aliasFuel)
                  (fun ts vs => evalOwnNoAddrList κ Φ₂ ts γt vs aliasFuel)
                  (fun inner subApps mConsts' subTrArgs aliasFuel' haf => by
                    subst haf
                    exact evalOwnPlace_ne κ hdist
                      (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v aliasFuel')
                  (fun innerApp p' inner_v _hlt =>
                    evalOwnPlace_ne κ hdist innerApp γt p' inner_v 64)
                  (fun ts fs vs _hlt => evalOwnPlaceFieldList_ne κ hdist ts p fs γt vs aliasFuel)
                  (fun ts vs _hlt => evalOwnNoAddrList_ne κ hdist ts γt vs aliasFuel)
                  nst
              | _ => try dsimp only; exact .rfl
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnPlace_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
      evalOwnPlace κ Φ₁ t γt p v aliasFuel ≡{n}≡ evalOwnPlace κ Φ₂ t γt p v aliasFuel := by
    cases t with
    | base _ | assoc _ _ => unfold evalOwnPlace; exact .rfl
    | poly id tyApps cArgs trArgs =>
      unfold evalOwnPlace
      exact evalOwnPlacePoly_ne κ hdist true id tyApps cArgs trArgs γt p v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold evalOwnPlace
      exact evalOwnPlacePoly_ne κ hdist false id tyApps cArgs trArgs γt p v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalShrPlacePoly_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
      evalShrPlacePoly κ Φ₁ nst id tyApps cArgs trArgs γt q p v aliasFuel ≡{n}≡
        evalShrPlacePoly κ Φ₂ nst id tyApps cArgs trArgs γt q p v aliasFuel := by
    unfold evalShrPlacePoly
    cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => exact .rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact .rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact .rfl
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ => exact .rfl
          | ok pty =>
            dsimp only
            cases pty with
            | Box inner _ =>
              cases v with
              | box p' inner_v =>
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl
                  (evalShrPlace_ne κ hdist (.poly inner tyApps cArgs trArgs) γt q p' inner_v 64))))
              | _ => exact .rfl
            | Array elem _ =>
              cases hrt : rty.ty with
              | Array mElem mCount =>
                cases hv : v with
                | array vs =>
                  dsimp only
                  cases hlay : mElem.layout? T with
                  | none => exact .rfl
                  | some lay =>
                    cases lay with
                    | Sized elemSz _ =>
                      dsimp only
                      by_cases hlen : (vs.length == mCount.toNat)
                      · simp only [hlen, ↓reduceIte]
                        refine exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl ?_
                        exact evalShrPlaceArrayElems_ne κ hdist
                          (TyApp.polyWith nst elem tyApps cArgs trArgs) q p elemSz 0 γt vs aliasFuel
                      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                    | _ => exact .rfl
                | _ => dsimp only; exact .rfl
              | _ => dsimp only; exact .rfl
            | Ref mutbl inner =>
              cases mutbl with
              | Immutable => dsimp only; exact .rfl
              | Mutable =>
                cases v with
                | borrowMut _ v_in =>
                  refine exists_ne fun p' => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                  exact evalShrPlace_ne κ hdist (.poly inner tyApps cArgs trArgs) γt q p' v_in 64
                | _ => dsimp only; exact .rfl
            | Pattern _ _ =>
              cases aliasFuel <;> dsimp only <;> exact .rfl
            | TypeVar depth vid =>
              by_cases hd : depth == 0
              · simp only [hd, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => exact .rfl
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  exact evalShrPlace_ne κ hdist a γt q p v aliasFuel
              · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact .rfl
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases aliasFuel with
              | zero => exact .rfl
              | succ aliasFuel' =>
                dsimp only
                cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                    trId assocId extraTys extraConsts extraTrs nst with
                | none => exact .rfl
                | some a =>
                  exact sep_ne.ne .rfl (evalShrPlace_ne κ hdist a γt q p v aliasFuel')
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              exact evalShrPlace_adt_ne κ hdist rty rTys tyApps cArgs rTrs trArgs γt q p v aliasFuel
                declId tArgs cArgs' trArgs'
                (fun inner subApps mConsts' subTrArgs af' => evalShrPlace κ Φ₁
                  (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v af')
                (fun inner subApps mConsts' subTrArgs af' => evalShrPlace κ Φ₂
                  (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v af')
                (fun innerApp p' inner_v => evalShrPlace κ Φ₁ innerApp γt q p' inner_v 64)
                (fun innerApp p' inner_v => evalShrPlace κ Φ₂ innerApp γt q p' inner_v 64)
                (fun ts fs vs => evalShrPlaceFieldList κ Φ₁ ts q p fs γt vs aliasFuel)
                (fun ts fs vs => evalShrPlaceFieldList κ Φ₂ ts q p fs γt vs aliasFuel)
                (fun inner subApps mConsts' subTrArgs aliasFuel' haf => by
                  subst haf
                  exact evalShrPlace_ne κ hdist
                    (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v aliasFuel')
                (fun innerApp p' inner_v _hlt =>
                  evalShrPlace_ne κ hdist innerApp γt q p' inner_v 64)
                (fun ts fs vs _hlt => evalShrPlaceFieldList_ne κ hdist ts q p fs γt vs aliasFuel)
                nst
            | _ => dsimp only; exact .rfl
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalShrPlace_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
      evalShrPlace κ Φ₁ t γt q p v aliasFuel ≡{n}≡ evalShrPlace κ Φ₂ t γt q p v aliasFuel := by
    cases t with
    | base _ | assoc _ _ => unfold evalShrPlace; exact .rfl
    | poly id tyApps cArgs trArgs =>
      unfold evalShrPlace
      exact evalShrPlacePoly_ne κ hdist true id tyApps cArgs trArgs γt q p v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold evalShrPlace
      exact evalShrPlacePoly_ne κ hdist false id tyApps cArgs trArgs γt q p v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalOwnNoAddrList_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂) :
      ∀ (ts : List TyApp) (γt : LLBCThreadId) (vs : List LLBCVal) (aliasFuel : Nat),
        evalOwnNoAddrList κ Φ₁ ts γt vs aliasFuel ≡{n}≡ evalOwnNoAddrList κ Φ₂ ts γt vs aliasFuel
    | [], _, [], _ => by unfold evalOwnNoAddrList; exact .rfl
    | t :: ts, γt, v :: vs, aliasFuel => by
      unfold evalOwnNoAddrList
      exact sep_ne.ne (evalOwnNoAddr_ne κ hdist t γt v aliasFuel)
        (evalOwnNoAddrList_ne κ hdist ts γt vs aliasFuel)
    | _ :: _, _, [], _ => by unfold evalOwnNoAddrList; exact .rfl
    | [], _, _ :: _, _ => by unfold evalOwnNoAddrList; exact .rfl
  termination_by _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalOwnPlaceFieldList_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂) :
      ∀ (ts : List TyApp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId)
        (vs : List LLBCVal) (aliasFuel : Nat),
        evalOwnPlaceFieldList κ Φ₁ ts p fs γt vs aliasFuel ≡{n}≡
          evalOwnPlaceFieldList κ Φ₂ ts p fs γt vs aliasFuel
    | [], _, [], _, [], _ => by unfold evalOwnPlaceFieldList; exact .rfl
    | t :: ts, p, f :: fs, γt, v :: vs, aliasFuel => by
      unfold evalOwnPlaceFieldList
      exact sep_ne.ne (evalOwnPlace_ne κ hdist t γt (placeOffset p f.1) v aliasFuel)
        (evalOwnPlaceFieldList_ne κ hdist ts p fs γt vs aliasFuel)
    | [], _, _ :: _, _, _, _ => by unfold evalOwnPlaceFieldList; exact .rfl
    | _ :: _, _, [], _, _, _ => by unfold evalOwnPlaceFieldList; exact .rfl
    | [], _, [], _, _ :: _, _ => by unfold evalOwnPlaceFieldList; exact .rfl
    | _ :: _, _, _ :: _, _, [], _ => by unfold evalOwnPlaceFieldList; exact .rfl
  termination_by _ _ _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalShrPlaceFieldList_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂) :
      ∀ (ts : List TyApp) (q : Qp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId)
        (vs : List LLBCVal) (aliasFuel : Nat),
        evalShrPlaceFieldList κ Φ₁ ts q p fs γt vs aliasFuel ≡{n}≡
          evalShrPlaceFieldList κ Φ₂ ts q p fs γt vs aliasFuel
    | [], _, _, [], _, [], _ => by unfold evalShrPlaceFieldList; exact .rfl
    | t :: ts, q, p, f :: fs, γt, v :: vs, aliasFuel => by
      unfold evalShrPlaceFieldList
      exact sep_ne.ne (evalShrPlace_ne κ hdist t γt q (placeOffset p f.1) v aliasFuel)
        (evalShrPlaceFieldList_ne κ hdist ts q p fs γt vs aliasFuel)
    | [], _, _, _ :: _, _, _, _ => by unfold evalShrPlaceFieldList; exact .rfl
    | _ :: _, _, _, [], _, _, _ => by unfold evalShrPlaceFieldList; exact .rfl
    | [], _, _, [], _, _ :: _, _ => by unfold evalShrPlaceFieldList; exact .rfl
    | _ :: _, _, _, _ :: _, _, [], _ => by unfold evalShrPlaceFieldList; exact .rfl
  termination_by _ _ _ _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalOwnPlaceArrayElems_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (elemApp : TyApp) (p : MrPlace) (elemSz : Size) :
      ∀ (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal) (aliasFuel : Nat),
        evalOwnPlaceArrayElems κ Φ₁ elemApp p elemSz idx γt vs aliasFuel ≡{n}≡
          evalOwnPlaceArrayElems κ Φ₂ elemApp p elemSz idx γt vs aliasFuel
    | _, _, [], _ => by unfold evalOwnPlaceArrayElems; exact .rfl
    | idx, γt, v :: vs, aliasFuel => by
      unfold evalOwnPlaceArrayElems
      exact sep_ne.ne (evalOwnPlace_ne κ hdist elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v aliasFuel)
        (evalOwnPlaceArrayElems_ne κ hdist elemApp p elemSz (idx + 1) γt vs aliasFuel)
  termination_by _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalShrPlaceArrayElems_ne {n : Nat} (κ : InstCtx T GF pc sem)
      {Φ₁ Φ₂ : TyApp → SemTyPreds GF} (hdist : OFE.DistLater n Φ₁ Φ₂)
      (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) :
      ∀ (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal) (aliasFuel : Nat),
        evalShrPlaceArrayElems κ Φ₁ elemApp q p elemSz idx γt vs aliasFuel ≡{n}≡
          evalShrPlaceArrayElems κ Φ₂ elemApp q p elemSz idx γt vs aliasFuel
    | _, _, [], _ => by unfold evalShrPlaceArrayElems; exact .rfl
    | idx, γt, v :: vs, aliasFuel => by
      unfold evalShrPlaceArrayElems
      exact sep_ne.ne (evalShrPlace_ne κ hdist elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v aliasFuel)
        (evalShrPlaceArrayElems_ne κ hdist elemApp q p elemSz (idx + 1) γt vs aliasFuel)
  termination_by _ _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-- `evalStep κ` is contractive on `TyApp → SemTyPreds GF` under the step-indexed `OFE`. -/
instance instContractiveEvalStep (κ : InstCtx T GF pc sem) :
    OFE.Contractive (evalStep κ) where
  distLater_dist {_n} _Φ₁ _Φ₂ hdist t := by
    rw [SemTyPreds.dist_iff]
    refine ⟨fun _ _ => .rfl,
      fun γt v => evalOwnNoAddr_ne κ hdist t γt v 64,
      fun γt p v => evalOwnPlace_ne κ hdist t γt p v 64,
      fun γt q p v => evalShrPlace_ne κ hdist t γt q p v 64⟩

/-- Banach fixpoint semantic predicates for every `TyApp` under `κ`. -/
noncomputable def evalTyAppPreds (κ : InstCtx T GF pc sem) : TyApp → SemTyPreds GF :=
  Iris.fixpoint (evalStep κ)

/-- Exact 0-step Banach fixpoint unfolding equation for `evalTyAppPreds κ`. -/
theorem evalTyAppPreds_unfold (κ : InstCtx T GF pc sem) (t : TyApp) :
    evalTyAppPreds κ t = evalStep κ (evalTyAppPreds κ) t :=
  congrFun (Iris.fixpoint_unfold (Function.toContractiveHom (evalStep κ))) t

/-- User-facing owned place predicate for polymorphic type `pty` under instantiation `κ`. -/
noncomputable def ownValPlace (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  (evalTyAppPreds κ (TyApp.ofPoly κ pty)).ownPlace γt p v

/-- User-facing address-free owned value predicate for polymorphic type `pty` under `κ`. -/
noncomputable def ownValNoAddr (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  (evalTyAppPreds κ (TyApp.ofPoly κ pty)).ownNoAddr γt v

/-- User-facing shared place predicate at fraction `q` for polymorphic type `pty` under `κ`. -/
noncomputable def shrValPlace (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  (evalTyAppPreds κ (TyApp.ofPoly κ pty)).shrPlace γt q p v

end OneStepOperator

section ConstructorUnfoldings

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

theorem evalTyAppPreds_concretizes (κ : InstCtx T GF pc sem) (t : TyApp) :
    (evalTyAppPreds κ t).concretizes = concretizesApp κ t := by
  rw [evalTyAppPreds_unfold]; rfl

theorem evalTyAppPreds_ownNoAddr (κ : InstCtx T GF pc sem) (t : TyApp)
    (γt : LLBCThreadId) (v : LLBCVal) :
    (evalTyAppPreds κ t).ownNoAddr γt v =
      evalOwnNoAddr κ (evalTyAppPreds κ) t γt v 64 := by
  rw [evalTyAppPreds_unfold]; rfl

theorem evalTyAppPreds_ownPlace (κ : InstCtx T GF pc sem) (t : TyApp)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ t).ownPlace γt p v =
      evalOwnPlace κ (evalTyAppPreds κ) t γt p v 64 := by
  rw [evalTyAppPreds_unfold]; rfl

theorem evalTyAppPreds_shrPlace (κ : InstCtx T GF pc sem) (t : TyApp)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ t).shrPlace γt q p v =
      evalShrPlace κ (evalTyAppPreds κ) t γt q p v 64 := by
  rw [evalTyAppPreds_unfold]; rfl

private theorem resolveList?_range_base_local (κ : InstCtx T GF pc sem)
    (fuel : Nat) :
    ∀ (xs : List (SemTyInterp T GF pc)) (k : Nat),
      (∀ (j : Nat) (hj : j < xs.length), κ.tyArgs[k + j]? = some (xs[j]'hj)) →
      TyApp.resolveList? T pc κ ((List.range' k xs.length).map .base) true fuel =
        Except.ok (xs.map (·.resolvedTy))
  | [], _, _ => rfl
  | x :: xs, k, hk => by
    have hx0 : κ.tyArgs[k]? = some x := by
      have h := hk 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have ih := resolveList?_range_base_local κ fuel xs (k + 1) (fun j hj => by
      have h := hk (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h)
    simp only [List.length_cons, List.range'_succ, List.map_cons, TyApp.resolveList?,
      TyApp.resolve?, hx0, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, Pure.pure, Except.pure, ih]

theorem resolveList?_ofPoly_base (κ : InstCtx T GF pc sem)
    (fuel : Nat := 64) :
    TyApp.resolveList? T pc κ ((List.range κ.tyArgs.length).map .base) true fuel =
      .ok (κ.tyArgs.map (·.resolvedTy)) := by
  rw [List.range_eq_range']
  exact resolveList?_range_base_local κ fuel κ.tyArgs 0 (fun j hj => by
    rw [Nat.zero_add, List.getElem?_eq_getElem hj])

private theorem resolveTraitArgs?_range_clause_local (κ : InstCtx T GF pc sem) :
    ∀ (xs : List (TraitClauseSpec T GF pc)) (k : Nat),
      (∀ (j : Nat) (hj : j < xs.length), κ.traitArgs[k + j]? = some (xs[j]'hj)) →
      TyApp.resolveTraitArgs? T pc κ ((List.range' k xs.length).map .clause) =
        Except.ok (xs.map (·.resolvedRef))
  | [], _, _ => rfl
  | x :: xs, k, hk => by
    have hx0 : κ.traitArgs[k]? = some x := by
      have h := hk 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have ih := resolveTraitArgs?_range_clause_local κ xs (k + 1) (fun j hj => by
      have h := hk (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h)
    simp only [List.length_cons, List.range'_succ, List.map_cons, TyApp.resolveTraitArgs?,
      TraitArg.resolve?, hx0, Option.map_some, bind, Except.bind, Pure.pure, Except.pure, ih]

theorem resolveTraitArgs?_ofPoly_clause (κ : InstCtx T GF pc sem) :
    TyApp.resolveTraitArgs? T pc κ ((List.range κ.traitArgs.length).map .clause) =
      .ok (κ.traitArgs.map (·.resolvedRef)) := by
  rw [List.range_eq_range']
  exact resolveTraitArgs?_range_clause_local κ κ.traitArgs 0 (fun j hj => by
    rw [Nat.zero_add, List.getElem?_eq_getElem hj])

omit [LLBCBaseGS GF] in
private theorem outerLoanPlace?_eq_none (v : LLBCVal) (hne : v ≠ .bot)
    (hno : v.hasOuterLoan = false) (fBot : Option (IProp GF)) (fMut fShr : Loan → Option (IProp GF)) :
    (match v with | .bot => fBot | .loanMut ℓ => fMut ℓ | .loanShr ℓ _ => fShr ℓ | _ => none) =
      none := by
  cases v with
  | bot => exact absurd rfl hne
  | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
  | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
  | _ => rfl

omit [LLBCBaseGS GF] in
private theorem outerLoanNoAddr?_eq_none (v : LLBCVal) (hne : v ≠ .bot)
    (hno : v.hasOuterLoan = false) (P : IProp GF) :
    (match v with | .bot | .loanMut _ | .loanShr _ _ => some P | _ => none) = none := by
  cases v with
  | bot => exact absurd rfl hne
  | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
  | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
  | _ => rfl

theorem evalTyAppPreds_base_ownNoAddr (κ : InstCtx T GF pc sem) {i : Nat}
    {I : SemTyInterp T GF pc} (hi : κ.tyArgs[i]? = some I) (γt : LLBCThreadId) (v : LLBCVal) :
    (evalTyAppPreds κ (.base i)).ownNoAddr γt v = I.ownNoAddr γt v := by
  rw [evalTyAppPreds_ownNoAddr]; unfold evalOwnNoAddr; simp only [hi]

theorem evalTyAppPreds_base_ownPlace (κ : InstCtx T GF pc sem) {i : Nat}
    {I : SemTyInterp T GF pc} (hi : κ.tyArgs[i]? = some I)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.base i)).ownPlace γt p v = I.ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; simp only [hi]

theorem evalTyAppPreds_base_shrPlace (κ : InstCtx T GF pc sem) {i : Nat}
    {I : SemTyInterp T GF pc} (hi : κ.tyArgs[i]? = some I)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.base i)).shrPlace γt q p v = I.shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace]; unfold evalShrPlace; simp only [hi]

theorem evalTyAppPreds_assoc_ownNoAddr (κ : InstCtx T GF pc sem) {c a : Nat}
    {I : SemTyInterp T GF pc} (ha : κ.traitArgs[c]?.bind (·.assocSem a) = some I)
    (γt : LLBCThreadId) (v : LLBCVal) :
    (evalTyAppPreds κ (.assoc c a)).ownNoAddr γt v = I.ownNoAddr γt v := by
  rw [evalTyAppPreds_ownNoAddr]; unfold evalOwnNoAddr; simp only [ha]

theorem evalTyAppPreds_assoc_ownPlace (κ : InstCtx T GF pc sem) {c a : Nat}
    {I : SemTyInterp T GF pc} (ha : κ.traitArgs[c]?.bind (·.assocSem a) = some I)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.assoc c a)).ownPlace γt p v = I.ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; simp only [ha]

theorem evalTyAppPreds_assoc_shrPlace (κ : InstCtx T GF pc sem) {c a : Nat}
    {I : SemTyInterp T GF pc} (ha : κ.traitArgs[c]?.bind (·.assocSem a) = some I)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.assoc c a)).shrPlace γt q p v = I.shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace]; unfold evalShrPlace; simp only [ha]

/-! ### `.bot` and outer loan uniform unfoldings -/

theorem evalTyAppPreds_poly_ownPlace_bot (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot =
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownPlace_loanMut (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.loanMut ℓ) =
      iprop(ℓ ↦addr p) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownPlace_loanShr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.loanShr ℓ snap) =
      iprop(ℓ ↦addr p) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownNoAddr_outer (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) {v : LLBCVal} (h : v = .bot ∨ (∃ ℓ, v = .loanMut ℓ) ∨ (∃ ℓ s, v = .loanShr ℓ s)) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt v = iprop(⌜False⌝) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  rcases h with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem ownValPlace_bot (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {pty : PolyTyDef}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) :
    ownValPlace κ γt p id .bot = live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_bot κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p

theorem ownValPlace_loanMut (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {pty : PolyTyDef}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    ownValPlace κ γt p id (.loanMut ℓ) = iprop(ℓ ↦addr p) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_loanMut κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p ℓ

theorem ownValPlace_loanShr (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {pty : PolyTyDef}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    ownValPlace κ γt p id (.loanShr ℓ snap) = iprop(ℓ ↦addr p) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_loanShr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p ℓ snap

theorem ownValNoAddr_outer (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {pty : PolyTyDef}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) {v : LLBCVal}
    (h : v = .bot ∨ (∃ ℓ, v = .loanMut ℓ) ∨ (∃ ℓ s, v = .loanShr ℓ s)) :
    ownValNoAddr κ γt id v = iprop(⌜False⌝) := by
  unfold ownValNoAddr TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownNoAddr_outer κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt h

/-! ### Primitives & Scalar `evalTyAppPreds` unfoldings -/

theorem evalTyAppPreds_poly_ownPlace_bool (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .Bool)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ b : Bool, ⌜v = .bool b⌝ ∗ live_place_pts T pc.env p (.own 1) (.Bool b) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_shrPlace_bool (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .Bool)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      iprop(∃ b : Bool, ⌜v = .bool b⌝ ∗ live_place_pts T pc.env p (.own q) (.Bool b) rty.ty) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownPlace_int (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {it : IntType}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Int it))
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Int n) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_shrPlace_int (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {it : IntType}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Int it))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true⌝ ∗
        live_place_pts T pc.env p (.own q) (.Int n) rty.ty) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownPlace_char (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .Char)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ c : UInt32,
        ⌜v = .char c ∧
          [(0xD800, 0xE000), (0x110000, 0x100000000)].any
            (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Int (Int.ofNat c.toNat)) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_ownPlace_rawByte (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .RawByte)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ b : ByteVal, ⌜v = .rawByte b⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Union [[b]]) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_ownPlace_fnDef (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .FnDef)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(⌜v = .fnDef⌝ ∗ live_place_pts T pc.env p (.own 1) (.Tuple []) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_ownPlace_fnPtr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .FnPtr)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ ptr : MrThinPtr, ⌜v = .fnPtr ptr⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr (ptr.widen none)) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_ownPlace_rawPtr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pt : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.RawPtr pt))
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ ptr : MrPtr, ⌜v = .rawPtr ptr⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr ptr) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_ownPlace_never (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok .Never)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v = iprop(⌜False⌝) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

/-! ### References, `Box`, `Array`, `Pattern`, `TypeVar`, `TraitType` unfoldings -/

theorem evalTyAppPreds_poly_ownNoAddr_refMut (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' v_in) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, evalTyAppPreds_ownPlace]

theorem evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (ℓ : Loan) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.borrowRes ℓ) = iprop(emp) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownPlace_refMut (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' v_in) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, evalTyAppPreds_ownPlace]

theorem evalTyAppPreds_poly_ownPlace_refMut_borrowRes (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.borrowRes ℓ) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_shrPlace_refMut (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' v_in) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, evalTyAppPreds_shrPlace]

theorem evalTyAppPreds_poly_shrPlace_refMut_borrowRes (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.borrowRes ℓ) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
  conv => lhs; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownPlace_refShr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ (ℓ : Loan) (p' : MrPlace),
        ⌜v = .borrowShr ℓ⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_shrPlace_refShr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      iprop(∃ (ℓ : Loan) (p' : MrPlace),
        ⌜v = .borrowShr ℓ⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

theorem evalTyAppPreds_poly_ownNoAddr_box (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p' : MrPlace) (inner_v : LLBCVal) :
    let innerApp := TyApp.poly inner tyApps cArgs trArgs
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (evalTyAppPreds κ innerApp).ownPlace γt p' inner_v) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, evalTyAppPreds_ownPlace]

theorem evalTyAppPreds_poly_ownPlace_box (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    let innerApp := TyApp.poly inner tyApps cArgs trArgs
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (evalTyAppPreds κ innerApp).ownPlace γt p' inner_v) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, evalTyAppPreds_ownPlace]

theorem evalTyAppPreds_poly_shrPlace_box (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    let innerApp := TyApp.poly inner tyApps cArgs trArgs
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own q) else emp) ∗
        (evalTyAppPreds κ innerApp).shrPlace γt q p' inner_v) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, evalTyAppPreds_shrPlace]

theorem evalTyAppPreds_poly_ownPlace_typeVar (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {vid : Nat} {a : TyApp}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid))
    (harg : tyApps[vid]? = some a)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      (evalTyAppPreds κ a).ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno,
    beq_self_eq_true, ↓reduceIte]
  split
  · rename_i a' ha'; rw [harg] at ha'; cases ha'; rw [← evalTyAppPreds_ownPlace]
  · rename_i hn; rw [harg] at hn; cases hn

theorem evalTyAppPreds_poly_shrPlace_typeVar (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {vid : Nat} {a : TyApp}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid))
    (harg : tyApps[vid]? = some a)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      (evalTyAppPreds κ a).shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, beq_self_eq_true, ↓reduceIte]
  split
  · rename_i a' ha'; rw [harg] at ha'; cases ha'; rw [← evalTyAppPreds_shrPlace]
  · rename_i hn; rw [harg] at hn; cases hn

theorem evalTyAppPreds_poly_ownNoAddr_traitType (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (γt : LLBCThreadId) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt v =
      match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
              trId assocId extraTys extraConsts extraTrs with
      | some a =>
        iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) a γt v 63)
      | none =>
        if isPureScalarTy rty.ty then
          iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
        else iprop(⌜False⌝) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
  conv => lhs; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanNoAddr?_eq_none v hne hno]

theorem evalTyAppPreds_poly_ownPlace_traitType (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
              trId assocId extraTys extraConsts extraTrs with
      | some a =>
        iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
          evalOwnPlace κ (evalTyAppPreds κ) a γt p v 63)
      | none =>
        if isPureScalarTy rty.ty then
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesResolvedTy T pc rty.ty v mv)
        else iprop(⌜False⌝) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  conv => lhs; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno]

theorem evalTyAppPreds_poly_shrPlace_traitType (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
              trId assocId extraTys extraConsts extraTrs with
      | some a =>
        iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
          evalShrPlace κ (evalTyAppPreds κ) a γt q p v 63)
      | none =>
        if isPureScalarTy rty.ty then
          iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
            concretizesResolvedTy T pc rty.ty v mv)
        else iprop(⌜False⌝) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
  conv => lhs; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

/-! ### ADT unfoldings (Custom ADT, `Box` ADT, `UnsafeCell`, `Struct`, `Enum`, `Union`, `Alias`) -/

theorem evalTyAppPreds_poly_ownPlace_customAdt (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {entry : SemAdtEntry T GF pc} {rSub : List ResolvedTy}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hent : sem.adtEnv declId = some entry)
    (hsub : TyApp.resolveList? T pc κ
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 = .ok rSub)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let argPreds := (subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
          else { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a })
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      (entry.mkPreds argPreds mConsts' rty).ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno,
    hadt, hct, hent, hsub]

theorem evalTyAppPreds_poly_shrPlace_customAdt (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {entry : SemAdtEntry T GF pc} {rSub : List ResolvedTy}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hent : sem.adtEnv declId = some entry)
    (hsub : TyApp.resolveList? T pc κ
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 = .ok rSub)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let argPreds := (subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
          else { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a })
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      (entry.mkPreds argPreds mConsts' rty).shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hent, hsub]

theorem evalTyAppPreds_poly_ownNoAddr_adtBox (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_v : LLBCVal) :
    let innerApp := TyApp.poly inner tyApps cArgs trArgs
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (evalTyAppPreds κ innerApp).ownPlace γt p' inner_v) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hnone, hbox, ht0, ↓reduceIte,
    evalTyAppPreds_ownPlace]

theorem evalTyAppPreds_poly_ownPlace_adtBox (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    let innerApp := TyApp.poly inner tyApps cArgs trArgs
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (evalTyAppPreds κ innerApp).ownPlace γt p' inner_v) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hnone, hbox, ht0, ↓reduceIte,
    evalTyAppPreds_ownPlace]

theorem evalTyAppPreds_poly_shrPlace_adtBox (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    let innerApp := TyApp.poly inner tyApps cArgs trArgs
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own q) else emp) ∗
        (evalTyAppPreds κ innerApp).shrPlace γt q p' inner_v) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hnone, hbox, ht0, ↓reduceIte,
    evalTyAppPreds_shrPlace]

theorem evalTyAppPreds_poly_ownPlace_unsafeCell (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sz : Size} {al : Align}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (huc : (adt.isUnsafeCell || adt.isUnsafePinned) = true)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (γt : LLBCThreadId) (p : MrPlace) (cid : Nat) (bs : List ByteVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.unsafeCell cid bs) =
      iprop(⌜bs.length = sz.bytesNat⌝ ∗
        live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
        pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle)) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hnone, hnotBox, huc, hlay,
    Bool.false_eq_true, ↓reduceIte]

theorem evalTyAppPreds_poly_shrPlace_unsafeCell (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sz : Size} {al : Align}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (huc : (adt.isUnsafeCell || adt.isUnsafePinned) = true)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (cid : Nat) (γ_sh : GName) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.unsafeCellShr cid γ_sh) =
      iprop(∃ id off kind ba asz aal,
        ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
        place_meta T p rty.ty id off ∗
        alloc_info (T := T) id kind ba asz aal ∗
        (if h : asz.bytesNat > 0 then
          alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat
         else emp) ∗
        pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
        CancelableInvariant.own γ_sh q) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hnone, hnotBox, huc, hlay,
    Bool.false_eq_true, ↓reduceIte]

theorem evalTyAppPreds_poly_ownPlace_struct_aligned (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length)
    (hal : tupleFieldsAligned T p sizedFields = true) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.tuple vs) =
      iprop(∃ id off, place_meta T p rty.ty id off ∗
        evalOwnPlaceFieldList κ (evalTyAppPreds κ) fieldApps p sizedFields γt vs 64 ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs)) := by
  have h2 : sizedFields.length = fields.length := hlen.1.symm.trans hlen.2
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    htup, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map, beq_self_eq_true,
    Bool.and_self, hal]

theorem evalTyAppPreds_poly_shrPlace_struct_aligned (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length)
    (hal : tupleFieldsAligned T p sizedFields = true) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.tuple vs) =
      iprop(∃ id off, place_meta T p rty.ty id off ∗
        evalShrPlaceFieldList κ (evalTyAppPreds κ) fieldApps q p sizedFields γt vs 64 ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs)) := by
  have h2 : sizedFields.length = fields.length := hlen.1.symm.trans hlen.2
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    htup, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map, beq_self_eq_true,
    Bool.and_self, hal]

theorem evalTyAppPreds_poly_shrPlace_struct_unaligned (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hal : tupleFieldsAligned T p sizedFields = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.tuple vs) =
      iprop(⌜False⌝) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    htup, Bool.false_eq_true, ↓reduceIte, hal]
  split <;> rfl

theorem evalTyAppPreds_poly_ownPlace_enum_aligned (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (hal : tupleFieldsAligned T p vSized = true) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.variant d vs) =
      iprop(∃ id off, place_meta T p rty.ty id off ∗
        evalOwnPlaceFieldList κ (evalTyAppPreds κ) vFieldApps p vSized γt vs 64 ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
        ([∗list] g ∈ complementGaps size
            (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs)) := by
  have h2 : vSized.length = vFields.length := hlen.1.symm.trans hlen.2
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    henum, hvf, hvm, hvty, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map,
    beq_self_eq_true, Bool.and_self, hdisj, hal]

theorem evalTyAppPreds_poly_shrPlace_enum_aligned (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (hal : tupleFieldsAligned T p vSized = true) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.variant d vs) =
      iprop(∃ id off, place_meta T p rty.ty id off ∗
        evalShrPlaceFieldList κ (evalTyAppPreds κ) vFieldApps q p vSized γt vs 64 ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs) ∗
        ([∗list] g ∈ complementGaps size
            (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs)) := by
  have h2 : vSized.length = vFields.length := hlen.1.symm.trans hlen.2
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    henum, hvf, hvm, hvty, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map,
    beq_self_eq_true, Bool.and_self, hdisj, hal]

theorem evalTyAppPreds_poly_shrPlace_enum_unaligned (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hbad : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
      tupleFieldsAligned T p vSized) = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.variant d vs) =
      iprop(⌜False⌝) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    henum, hvf, hvm, hvty, Bool.false_eq_true, ↓reduceIte, hbad]
  split <;> rfl

theorem evalTyAppPreds_poly_ownPlace_union (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {ufields : List PolyTyId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Union ufields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Union cs) rty.ty) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno,
    hadt, hct, hkind, hnone, hnotBox, hnotUC, Bool.false_eq_true, ↓reduceIte]

theorem evalTyAppPreds_poly_ownPlace_adtAlias (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hres_mid : TyApp.resolve? T pc κ
      (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      evalOwnPlace κ (evalTyAppPreds κ) (.poly inner subApps mConsts' subTrArgs) γt p v 63 := by
  rw [evalTyAppPreds_ownPlace]
  let rhs : IProp GF := evalOwnPlace κ (evalTyAppPreds κ)
    (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
    γt p v 63
  change evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p v 64 = rhs
  rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, outerLoanPlace?_eq_none v hne hno,
    hadt, hct, hkind]
  exact guardAliasResolve_true hres_mid _

/-! ### User-facing `ownValPlace` & `shrValPlace` wrappers -/

theorem ownValPlace_bool (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok .Bool)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    ownValPlace κ γt p id v =
      iprop(∃ b : Bool, ⌜v = .bool b⌝ ∗ live_place_pts T pc.env p (.own 1) (.Bool b) rty.ty) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_bool κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p hne hno

theorem ownValPlace_int (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {it : IntType}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Int it))
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    ownValPlace κ γt p id v =
      iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Int n) rty.ty) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_int κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p hne hno

theorem ownValNoAddr_refMut (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (ℓ : Loan) (v_in : LLBCVal) :
    ownValNoAddr κ γt id (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        (ℓ ↦addr p') ∗ ownValPlace κ γt p' inner v_in) := by
  unfold ownValNoAddr ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownNoAddr_refMut κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt ℓ v_in

theorem ownValNoAddr_refMut_borrowRes (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (ℓ : Loan) :
    ownValNoAddr κ γt id (.borrowRes ℓ) = iprop(emp) := by
  unfold ownValNoAddr TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt ℓ

theorem ownValPlace_refMut (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    ownValPlace κ γt p id (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗ ownValPlace κ γt p' inner v_in) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_refMut κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p ℓ v_in

theorem ownValPlace_refMut_borrowRes (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    ownValPlace κ γt p id (.borrowRes ℓ) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_refMut_borrowRes κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p ℓ

theorem shrValPlace_refMut (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    shrValPlace κ γt q p id (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗ shrValPlace κ γt q p' inner v_in) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_shrPlace_refMut κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p ℓ v_in

theorem shrValPlace_refMut_borrowRes (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) :
    shrValPlace κ γt q p id (.borrowRes ℓ) =
      iprop(∃ p' : MrPlace,
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_shrPlace_refMut_borrowRes κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p ℓ

theorem ownValPlace_refShr (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    ownValPlace κ γt p id v =
      iprop(∃ (ℓ : Loan) (p' : MrPlace),
        ⌜v = .borrowShr ℓ⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_ownPlace_refShr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p hne hno

theorem shrValPlace_refShr (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty) (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ γt q p id v =
      iprop(∃ (ℓ : Loan) (p' : MrPlace),
        ⌜v = .borrowShr ℓ⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_poly_shrPlace_refShr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p v

theorem ownValPlace_box (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    ownValPlace κ γt p id (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match κ.resolvePoly? inner false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        ownValPlace κ γt p' inner inner_v) := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  have h2 : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = κ.resolvePoly? inner false 64 :=
    TyApp.resolve?_ofPoly pc κ inner false 64
  unfold ownValPlace TyApp.ofPoly at h1 h2 ⊢
  simpa only [h2] using
    evalTyAppPreds_poly_ownPlace_box κ h1 (resolveList?_ofPoly_base κ)
      (resolveTraitArgs?_ofPoly_clause κ) hgp γt p p' inner_v

theorem shrValPlace_box (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    shrValPlace κ γt q p id (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match κ.resolvePoly? inner false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own q) else emp) ∗
        shrValPlace κ γt q p' inner inner_v) := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  have h2 : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = κ.resolvePoly? inner false 64 :=
    TyApp.resolve?_ofPoly pc κ inner false 64
  unfold shrValPlace TyApp.ofPoly at h1 h2 ⊢
  simpa only [h2] using
    evalTyAppPreds_poly_shrPlace_box κ h1 (resolveList?_ofPoly_base κ)
      (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p p' inner_v

theorem ownValPlace_adtBox (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    ownValPlace κ γt p id (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match κ.resolvePoly? inner false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        ownValPlace κ γt p' inner inner_v) := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  have h2 : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = κ.resolvePoly? inner false 64 :=
    TyApp.resolve?_ofPoly pc κ inner false 64
  have hct' : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits') := hct
  unfold ownValPlace TyApp.ofPoly at h1 h2 ⊢
  simpa only [h2] using
    evalTyAppPreds_poly_ownPlace_adtBox κ h1 (resolveList?_ofPoly_base κ)
      (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hnotAlias hct' hnone hbox ht0 γt p p' inner_v

theorem shrValPlace_adtBox (κ : InstCtx T GF pc sem) {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    shrValPlace κ γt q p id (.box p' inner_v) =
      iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match κ.resolvePoly? inner false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own q) else emp) ∗
        shrValPlace κ γt q p' inner inner_v) := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  have h2 : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = κ.resolvePoly? inner false 64 :=
    TyApp.resolve?_ofPoly pc κ inner false 64
  have hct' : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits') := hct
  unfold shrValPlace TyApp.ofPoly at h1 h2 ⊢
  simpa only [h2] using
    evalTyAppPreds_poly_shrPlace_adtBox κ h1 (resolveList?_ofPoly_base κ)
      (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hnotAlias hct' hnone hbox ht0 γt q p p' inner_v

end ConstructorUnfoldings

end LLBC
