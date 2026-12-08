import Proofs.LLBC.ValOwnLaws

/-!
# Place-to-Value Ownership Bridge (`LLBC/ValOwnPlaceIff.lean`)

Proves `evalTyAppPreds_ownPlace_iff_ownVal` and `ownValPlace_iff_ownVal`,
completing the place-to-value ownership bridge started in `LLBC/ValOwnLaws.lean`.
-/

namespace LLBC

local stepindex Nat

open Iris Iris.BI Iris.ProofMode Specr MiniRust MiniRust.Poly MiniRust.Iris

section OwnPlaceIffOwnVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [Target T] in
private theorem match_clean_val_place (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (p : MrPlace) (A D : IProp GF) :
    (match (match v with | .bot => some A | .loanMut ℓ => some iprop(ℓ ↦addr p) | .loanShr ℓ _ => some iprop(ℓ ↦addr p) | _ => none) with
     | some P => P | none => D) = D := by
  cases v <;> simp_all

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem match_clean_val_noAddr (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (A D : IProp GF) :
    (match (match v with | .bot | .loanMut _ | .loanShr _ _ => some A | _ => none) with
     | some P => P | none => D) = D := by
  cases v <;> simp_all

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem hne_of_hasNoBot {v : LLBCVal} (hbot : v.hasNoBot = true) : v ≠ .bot := by
  intro h; subst h; simp at hbot

local macro "clean_outer_loan" hno:ident hbot:ident : tactic =>
  `(tactic| (
    split
    { rename_i heq_ol
      split at heq_ol
      { simp [LLBCVal.hasNoBot] at $hbot:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { cases heq_ol } }
    try dsimp only))

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem outerLoanPlace?_eq_none_laws (v : LLBCVal) (hne : v ≠ .bot)
    (hno : v.hasOuterLoan = false) (fBot : Option (IProp GF)) (fMut fShr : Loan → Option (IProp GF)) :
    (match v with | .bot => fBot | .loanMut ℓ => fMut ℓ | .loanShr ℓ _ => fShr ℓ | _ => none) =
      none := by
  cases v with
  | bot => exact absurd rfl hne
  | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
  | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
  | _ => rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem outerLoanNoAddr?_eq_none_laws (v : LLBCVal) (hne : v ≠ .bot)
    (hno : v.hasOuterLoan = false) (P : IProp GF) :
    (match v with | .bot | .loanMut _ | .loanShr _ _ => some P | _ => none) = none := by
  cases v with
  | bot => exact absurd rfl hne
  | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
  | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
  | _ => rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_bind_ok_laws {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem forIn_zipIdx_to_resolveList_laws
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (adt : PolyAdtDecl) :
    ∀ (xs : List PolyTyId) (off : Nat) (acc res : List ResolvedTy),
      (forIn (xs.zipIdx off) acc fun (t, idx) acc => do
        let argPo := false || !adtUsesTypeVarByValue pc.bundle adt idx
        return ForInStep.yield (acc ++ [← MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t argPo 63])) = .ok res →
      ∃ ys, res = acc ++ ys ∧
        TyApp.resolveList? T pc κ (xs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true 64 = .ok ys
  | [], _off, acc, res, hfor => by
    simp only [List.zipIdx] at hfor
    have : acc = res := by simpa [Pure.pure, Except.pure] using hfor
    exact ⟨[], by simp [this], rfl⟩
  | t :: xs, off, acc, res, hfor => by
    simp only [List.zipIdx_cons, List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off) 63 with
    | error _ => simp only [hr1] at hfor; contradiction
    | ok r1 =>
      simp only [hr1] at hfor
      have hr1_po := resolvePoly?_allowPo_mono 63
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off) r1 hr1
      have hr1_64 := hFuel.up63 hr1_po
      have hhead : TyApp.resolve? T pc κ (.poly t tyApps cArgs trArgs) true 64 = .ok r1 := by
        unfold TyApp.resolve?; rw [hlist]; dsimp only [bind, Except.bind]; rw [htrs]; exact hr1_64
      obtain ⟨ys, hres, htail⟩ := forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt xs (off + 1) (acc ++ [r1]) res hfor
      refine ⟨r1 :: ys, ?_, ?_⟩
      · simp [hres, List.append_assoc]
      · simp only [List.map_cons, TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure]
        rw [hhead, htail]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forIn_resolveTraitRef_wf_laws
    (env : MonoEnv) (henv : LLBC.Poly.MonoEnvWf T pc.env.prog env) :
    ∀ (trArgs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (∀ tr ∈ acc, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr) →
      (forIn trArgs acc fun tr acc => do
        return ForInStep.yield (acc ++ [← resolveTraitRef? T pc.bundle env tr 63])) = .ok res →
      ∀ tr ∈ res, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr
  | [], acc, res, hacc, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hacc
  | tr :: trs, acc, res, hacc, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr : resolveTraitRef? T pc.bundle env tr 63 with
    | error _ => simp only [hr] at hfor; contradiction
    | ok r =>
      simp only [hr] at hfor
      refine forIn_resolveTraitRef_wf_laws env henv trs (acc ++ [r]) res ?_ hfor
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc x hx
      · exact LLBC.Poly.resolveTraitRef?_wf pc.oracleValid pc.polyTysWf henv hr

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolveConstsAndTraitsLocal_traitsWf
    (env : MonoEnv) (henv : LLBC.Poly.MonoEnvWf T pc.env.prog env)
    (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (mConsts : List Int) (rTraits : List ResolvedTraitRef)
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    ∀ tr ∈ rTraits, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr := by
  unfold resolveConstsAndTraitsLocal resolveConstsAndTraits at h
  obtain ⟨_, _, hrest⟩ := except_bind_ok_laws h
  obtain ⟨rt, hfor, hret⟩ := except_bind_ok_laws hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rw [← hret.2]
  exact forIn_resolveTraitRef_wf_laws env henv trArgs [] rt (fun _ hx => by cases hx) hfor

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forIn_resolveTraitRef_length_laws
    (env : MonoEnv) :
    ∀ (trArgs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (forIn trArgs acc fun tr acc => do
        return ForInStep.yield (acc ++ [← resolveTraitRef? T pc.bundle env tr 63])) = .ok res →
      res.length = acc.length + trArgs.length
  | [], acc, res, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; simp
  | tr :: trs, acc, res, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr : resolveTraitRef? T pc.bundle env tr 63 with
    | error _ => simp only [hr] at hfor; contradiction
    | ok r =>
      simp only [hr] at hfor
      have ih := forIn_resolveTraitRef_length_laws env trs (acc ++ [r]) res hfor
      simp only [List.length_append, List.length_singleton] at ih
      simp only [List.length_cons]; omega

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolveConstsAndTraitsLocal_length
    {env : MonoEnv} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    rTraits.length = trArgs.length := by
  unfold resolveConstsAndTraitsLocal resolveConstsAndTraits at h
  obtain ⟨_, _, hrest⟩ := except_bind_ok_laws h
  obtain ⟨rt, hfor, hret⟩ := except_bind_ok_laws hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rw [← hret.2]
  have hlen := forIn_resolveTraitRef_length_laws env trArgs [] rt hfor
  simpa using hlen

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_adt_entry_direct
    {env : MonoEnv} {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {rty : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 = .ok rty) :
    ∃ (rTys63 : List ResolvedTy) (mConsts63 : List Int) (rTraits63 : List ResolvedTraitRef)
      (entry : OracleEntry) (spec : AdtReprSpec),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let argPo := false || !adtUsesTypeVarByValue pc.bundle adt idx
        return ForInStep.yield (acc ++ [← MiniRust.Poly.resolvePoly? T pc.bundle env t argPo 63])) = .ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      entry ∈ pc.bundle.oracle.entries ∧
      entry.matchesKeyDestructCompat declId (rTys63.map (·.ty)) mConsts63 (rTys63.map (·.pointee))
        rTraits63 (rTys63.map (·.isPointeeOnly)) = true ∧
      entry.declId = declId ∧
      entry.pointeeOnly = false ∧
      entry.pointeeInfo = some rty.pointee ∧
      entry.monoTy = rty.ty ∧
      buildEntrySpec? T pc.bundle entry = .ok (spec, { ty := rty.ty, pointee := rty.pointee }) ∧
      AdtHasRepr T pc.env.prog spec { ty := rty.ty, pointee := rty.pointee } pc.bundle.cEnumMinBytes := by
  unfold MiniRust.Poly.resolvePoly? at hpoly
  rw [hget] at hpoly
  dsimp only [bind, Except.bind] at hpoly
  obtain ⟨adt', hadt', hrest1⟩ := except_bind_ok_laws hpoly
  have hadtEq : adt' = adt := by rw [hadt] at hadt'; exact (Except.ok.inj hadt').symm
  cases hadtEq
  obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_laws hrest1
  obtain ⟨mConsts63, hmC, hrest3⟩ := except_bind_ok_laws hrest2
  obtain ⟨rTraits63, hforTr, hrest4⟩ := except_bind_ok_laws hrest3
  have hct : resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) := by
    unfold resolveConstsAndTraitsLocal resolveConstsAndTraits
    simp only [bind, Except.bind, Pure.pure, Except.pure] at hmC hforTr ⊢
    rw [hmC]; dsimp only; rw [hforTr]
  have hOracleOk : ∃ entry,
      pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
          (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly)) = some entry ∧
        entry.pointeeOnly = false ∧
        entry.pointeeInfo = some rty.pointee ∧
        entry.monoTy = rty.ty := by
    cases hk : adt.kind with
    | Alias inner => exact absurd hk (hnotAlias inner)
    | Struct _ | Union _ | Enum _ | Opaque =>
      rw [hk] at hrest4
      dsimp only at hrest4
      cases hlook : pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
          (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly)) with
      | none =>
        rw [hlook] at hrest4; dsimp only at hrest4
        by_cases hunpin : adt.unpinRule == .Unknown <;>
          simp [hunpin, throw, throwThe, MonadExceptOf.throw] at hrest4
      | some entry =>
        rw [hlook] at hrest4; dsimp only at hrest4
        cases hpo : entry.pointeeOnly with
        | true =>
          simp [hpo, throw, throwThe, MonadExceptOf.throw] at hrest4
        | false =>
          simp only [hpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrest4
          cases hpi : entry.pointeeInfo with
          | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest4
          | some pi =>
            simp only [hpi, Pure.pure, Except.pure, Except.ok.injEq] at hrest4
            exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
  rcases hOracleOk with ⟨entry, hlook, hpo, hpiEq, htyEq⟩
  have hpi : entry.pointeeInfo = some rty.pointee := hpiEq
  obtain ⟨hmem, hcompat⟩ := LLBC.Poly.oracle_lookup?_mem hlook
  obtain ⟨spec, r0, hspec, hrepr⟩ := pc.oracleValid.2 entry hmem
  have hr0 : r0 = { ty := entry.monoTy, pointee := rty.pointee } := by
    unfold buildEntrySpec? at hspec
    cases hf : pc.bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hspec
    | some a =>
      rw [hf, hpiEq] at hspec
      dsimp only [bind, Except.bind] at hspec
      cases hbox : a.isBox
      · simp only [hbox, hpo, Bool.false_eq_true, ↓reduceIte] at hspec
        obtain ⟨_, _, hrest⟩ := except_bind_ok_laws hspec
        cases hk : a.kind <;> rw [hk] at hrest <;> dsimp only at hrest <;>
          first
          | (obtain ⟨_, _, hret⟩ := except_bind_ok_laws hrest
             simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
             exact hret.2.symm)
          | (simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrest
             exact hrest.2.symm)
      · simp only [hbox, ↓reduceIte, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hspec
        split at hspec
        · cases hspec; rfl
        · cases hspec
  subst hr0
  have hdeclId : entry.declId = declId := by
    unfold OracleEntry.matchesKeyDestructCompat at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
    exact hcompat.1.1.1.1.1
  refine ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, htyEq, ?_, ?_⟩
  · simpa [htyEq] using hspec
  · simpa [htyEq] using hrepr

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_struct_fields_direct
    {env : MonoEnv} {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {fields : List PolyTyId} {rty : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Struct fields)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 = .ok rty) :
    ∃ (rTys63 : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (sizedFields : List (Offset × Ty))
      (head : TupleHeadLayout) (unsizedField : Option Ty),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let argPo := false || !adtUsesTypeVarByValue pc.bundle adt idx
        return ForInStep.yield (acc ++ [← MiniRust.Poly.resolvePoly? T pc.bundle env t argPo 63])) = .ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys63, constArgs := mConsts63, traitArgs := entryTraits }) = .ok rFields ∧
      (∀ fid ∈ fields, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁ = r₂) ∧
      rty.ty = .Tuple sizedFields head unsizedField ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ :=
    resolvePoly?_adt_entry_direct hget hadt hnotAlias hpoly
  have hfind : pc.bundle.adts.find? (·.id == entry.declId) = some adt := by
    have hadt' : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
    unfold findAdt? at hadt'
    cases hf : pc.bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt'
    | some a =>
      simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt'
      cases hadt'; rfl
  have hspec' := hspec
  unfold buildEntrySpec? at hspec'
  rw [hfind, hpiEq] at hspec'
  simp only [hnotBox, hpo, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hspec'
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_laws hspec'
  rw [hkind] at hrest; dsimp only at hrest
  obtain ⟨rFields, hmap, hret⟩ := except_bind_ok_laws hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, hcongr⟩ := hEntries entry hmem hdeclId
  have henvEq := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv
  rw [← hret.1] at hrepr
  obtain ⟨sizedFields, head, unsizedField, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_struct hrepr
  refine ⟨rTys63, mConsts63, rTraits63, entry.resolvedTraitArgs, rFields, sizedFields, head, unsizedField,
    hforT, hct, hmap, ?_, hinv.1, fun hu => ⟨(hinv.2.2.2.2.1 hu).1, (hinv.2.2.2.2.1 hu).2⟩⟩
  intro fid hfid r₁ r₂ hr₁ hr₂
  exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hcompat fid r₁ r₂
    (by rw [hkind]; exact hfid) hr₁ hr₂

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_enum_fields_direct
    {env : MonoEnv} {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {rty : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 = .ok rty) :
    ∃ (rTys63 : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rVariants : List (Int × List ResolvedTy)) (vmap : SpecMap Int Variant)
      (discTy : IntType) (disc : Discriminator) (size : Size) (align : Align),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let argPo := false || !adtUsesTypeVarByValue pc.bundle adt idx
        return ForInStep.yield (acc ++ [← MiniRust.Poly.resolvePoly? T pc.bundle env t argPo 63])) = .ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := entryTraits })
        pure (disc, rFs)) = .ok rVariants ∧
      (∀ vn vd fs, (vn, vd, fs) ∈ variants → ∀ fid ∈ fs, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁ = r₂) ∧
      rty.ty = .Enum vmap discTy disc size align ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          vSized.length = rFs.length ∧
          ∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ :=
    resolvePoly?_adt_entry_direct hget hadt hnotAlias hpoly
  have hfind : pc.bundle.adts.find? (·.id == entry.declId) = some adt := by
    have hadt' : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
    unfold findAdt? at hadt'
    cases hf : pc.bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt'
    | some a =>
      simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt'
      cases hadt'; rfl
  have hspec' := hspec
  unfold buildEntrySpec? at hspec'
  rw [hfind, hpiEq] at hspec'
  simp only [hnotBox, hpo, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hspec'
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_laws hspec'
  rw [hkind] at hrest; dsimp only at hrest
  obtain ⟨rVariants, hmap, hret⟩ := except_bind_ok_laws hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, hcongr⟩ := hEntries entry hmem hdeclId
  have henvEq := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv
  rw [← hret.1] at hrepr
  obtain ⟨vmap, discTy, disc, size, align, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_enum hrepr
  refine ⟨rTys63, mConsts63, rTraits63, entry.resolvedTraitArgs, rVariants, vmap, discTy, disc, size, align,
    hforT, hct, hmap, ?_, hinv.1, fun d rFs hd => ?_⟩
  · intro vn vd fs hmem_v fid hfid r₁ r₂ hr₁ hr₂
    exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hcompat fid r₁ r₂
      (by rw [hkind]; exact ⟨vn, vd, fs, hmem_v, hfid⟩) hr₁ hr₂
  · rcases hinv.2.2.2.2.2.2.1 d rFs hd with ⟨var, vSized, vHead, h1, h2, _, _, h5, h6, _⟩
    exact ⟨var, vSized, vHead, h1, h2, h5, h6⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem mapM_eq_of_pointwise_agree {α β ε : Type _}
    {f g : α → Except ε β} :
    ∀ {xs : List α} {rs₁ rs₂ : List β},
      xs.mapM f = .ok rs₁ →
      xs.mapM g = .ok rs₂ →
      (∀ x ∈ xs, ∀ a b, f x = .ok a → g x = .ok b → a = b) →
      rs₁ = rs₂
  | [], rs₁, rs₂, h1, h2, _ => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h1 h2
    rw [← h1, ← h2]
  | x :: xs, rs₁, rs₂, h1, h2, hagree => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h1 h2
    obtain ⟨a, ha, hrest1⟩ := except_bind_ok_laws h1
    obtain ⟨b, hb, hrest2⟩ := except_bind_ok_laws h2
    obtain ⟨rs1', has, hret1⟩ := except_bind_ok_laws hrest1
    obtain ⟨rs2', hbs, hret2⟩ := except_bind_ok_laws hrest2
    simp only [Except.ok.injEq] at hret1 hret2
    subst hret1; subst hret2
    have hab : a = b := hagree x (by simp) a b ha hb
    have hrest := mapM_eq_of_pointwise_agree has hbs (fun y hy => hagree y (by simp [hy]))
    rw [hab, hrest]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem exists_getElem_error_of_mapM_error {α β ε : Type _}
    {g : α → Except ε β} :
    ∀ {xs : List α} {e : ε},
      xs.mapM g = .error e →
      ∃ (i : Nat) (hi : i < xs.length) (e' : ε), g (xs[i]'hi) = .error e'
  | [], e, h => by
    simp [List.mapM_nil, Pure.pure, Except.pure] at h
  | x :: xs, e, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hx : g x with
    | error e' => exact ⟨0, by simp, e', by simpa using hx⟩
    | ok b =>
      simp only [hx] at h
      cases hxs : xs.mapM g with
      | ok bs => simp [hxs] at h
      | error e' =>
        obtain ⟨j, hj, e'', hgj⟩ := exists_getElem_error_of_mapM_error hxs
        exact ⟨j + 1, Nat.succ_lt_succ hj, e'', by simpa using hgj⟩

private theorem evalOwnPlace_poly_error
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) {e : String}
    (herr : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v 64 ⊢@{IProp GF} iprop(⌜False⌝) := by
  unfold evalOwnPlace
  rw [herr]

private theorem concretizesApp_poly_error
    (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (v : LLBCVal) (mv : MrValue) {e : String}
    (herr : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e) :
    concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 64 ⊢@{IProp GF} iprop(⌜False⌝) := by
  unfold concretizesApp
  rw [herr]

private theorem evalOwnPlaceFieldList_poly_error
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) :
    ∀ (fieldApps : List TyApp) (p : MrPlace) (sizedFields : List (Offset × Ty))
      (γt : LLBCThreadId) (vs : List LLBCVal) (i : Nat) (hi : i < fieldApps.length)
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {e : String},
      vs.length = fieldApps.length →
      sizedFields.length = fieldApps.length →
      fieldApps[i]'hi = .poly id tyApps cArgs trArgs →
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e →
      evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs 64 ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, _, _, hi, _, _, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, hsf, _, _ => by simp at hsf
  | _ :: _, _, _ :: _, _, [], _, _, _, _, _, _, _, hvs, _, _, _ => by simp at hvs
  | t :: ts, p, sf :: sfs, γt, v :: vs, 0, _, id, tyApps, cArgs, trArgs, e, _, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    subst hfa
    unfold evalOwnPlaceFieldList
    iintro ⟨Ht, _⟩
    iapply (evalOwnPlace_poly_error κ Φ γt (placeOffset p sf.1) v herr)
    iexact Ht
  | _ :: ts, p, _ :: sfs, γt, _ :: vs, j + 1, hi, id, tyApps, cArgs, trArgs, e, hvs, hsf, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa
    unfold evalOwnPlaceFieldList
    iintro ⟨_, Hrest⟩
    iapply (evalOwnPlaceFieldList_poly_error κ Φ ts p sfs γt vs j (Nat.lt_of_succ_lt_succ hi)
      (by simpa using hvs) (by simpa using hsf) hfa herr)
    iexact Hrest

private theorem concretizesList_poly_error
    (κ : InstCtx T GF pc sem) :
    ∀ (fieldApps : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
      (i : Nat) (hi : i < fieldApps.length)
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {e : String},
      vs.length = fieldApps.length →
      mvs.length = fieldApps.length →
      fieldApps[i]'hi = .poly id tyApps cArgs trArgs →
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e →
      concretizesList κ 64 fieldApps vs mvs ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, hi, _, _, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, [], _, _, _, _, _, _, _, _, hvs, _, _, _ => by simp at hvs
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, hmvs, _, _ => by simp at hmvs
  | t :: ts, v :: vs, mv :: mvs, 0, _, id, tyApps, cArgs, trArgs, e, _, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    subst hfa
    unfold concretizesList
    iintro ⟨Ht, _⟩
    iapply (concretizesApp_poly_error κ v mv herr)
    iexact Ht
  | _ :: ts, _ :: vs, _ :: mvs, j + 1, hi, id, tyApps, cArgs, trArgs, e, hvs, hmvs, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa
    unfold concretizesList
    iintro ⟨_, Hrest⟩
    iapply (concretizesList_poly_error κ ts vs mvs j (Nat.lt_of_succ_lt_succ hi)
      (by simpa using hvs) (by simpa using hmvs) hfa herr)
    iexact Hrest

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mapM_resolvePoly_getElem
    (env : MonoEnv) :
    ∀ (fids : List PolyTyId) (rs : List ResolvedTy),
      fids.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) = .ok rs →
      rs.length = fids.length ∧
      ∀ (i : Nat) (hi1 : i < fids.length) (hi2 : i < rs.length),
        MiniRust.Poly.resolvePoly? T pc.bundle env (fids[i]'hi1) false 64 = .ok (rs[i]'hi2)
  | [], rs, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | fid :: fids', rs, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hr0 : MiniRust.Poly.resolvePoly? T pc.bundle env fid false 64 with
    | error _ => simp [hr0] at h
    | ok r0 =>
      simp only [hr0] at h
      cases hrs : fids'.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) with
      | error _ => simp [hrs] at h
      | ok rs' =>
        simp only [hrs, Except.ok.injEq] at h
        subst h
        have ih := mapM_resolvePoly_getElem env fids' rs' hrs
        refine ⟨by simp [ih.1], fun i hi1 hi2 => ?_⟩
        cases i with
        | zero => exact hr0
        | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem enum_variants_find_mapM
    (env : MonoEnv) (d : Int) (vn : String) (vd : Int) (vFields : List PolyTyId) :
    ∀ (variants : List (String × Int × List PolyTyId)) (rVariants : List (Int × List ResolvedTy)),
      variants.find? (fun (_, d', _) => d' == d) = some (vn, vd, vFields) →
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env)
        Pure.pure (disc, rFs)) = .ok rVariants →
      ∃ rFs, (d, rFs) ∈ rVariants ∧ vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) = .ok rFs
  | [], _, hf, _ => by simp at hf
  | (n, disc, fs) :: vs, rVariants, hf, hm => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hm
    cases hfs : fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) with
    | error _ => simp [hfs] at hm
    | ok rFs =>
      simp only [hfs] at hm
      split at hm
      · cases hm
      · rename_i rRest hrest
        simp only [Except.ok.injEq] at hm
        subst hm
        dsimp only [List.find?] at hf
        cases heq : (disc == d) with
        | true =>
          simp only [heq] at hf; cases hf
          have hd : vd = d := beq_iff_eq.mp heq
          subst hd
          exact ⟨rFs, by simp, hfs⟩
        | false =>
          simp only [heq] at hf
          have hrest' : vs.mapM (fun (_, disc, fs) => do
              let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env)
              Pure.pure (disc, rFs)) = .ok rRest := by
            simpa only [bind, Except.bind, Pure.pure, Except.pure] using hrest
          obtain ⟨rFs', hmem, hmap'⟩ := enum_variants_find_mapM env d vn vd vFields vs rRest hf hrest'
          exact ⟨rFs', by simp [hmem], hmap'⟩

private theorem resolveList?_zip_mem_resolve?
    (κ : InstCtx T GF pc sem) :
    ∀ (ts : List TyApp) (rs : List ResolvedTy),
      TyApp.resolveList? T pc κ ts true 64 = .ok rs →
      ∀ a r, (a, r) ∈ ts.zip rs → TyApp.resolve? T pc κ a true 64 = .ok r
  | [], rs, h, _, _, hm => by simp at hm
  | t :: ts', rs, h, a, r, hm => by
    simp only [TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure] at h
    cases ht : TyApp.resolve? T pc κ t true 64 with
    | error _ => simp [ht] at h
    | ok r0 =>
      simp only [ht] at h
      cases hts : TyApp.resolveList? T pc κ ts' true 64 with
      | error _ => simp [hts] at h
      | ok rs' =>
        simp only [hts, Except.ok.injEq] at h
        subst h
        simp only [List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm'
        · exact ht
        · exact resolveList?_zip_mem_resolve? κ ts' rs' hts a r hm'

private theorem resolveList?_length_laws
    (κ : InstCtx T GF pc sem) :
    ∀ (ts : List TyApp) (allowPo : Bool) (fuel : Nat) (rs : List ResolvedTy),
      TyApp.resolveList? T pc κ ts allowPo fuel = .ok rs → rs.length = ts.length
  | [], _, _, rs, h => by
    simp only [TyApp.resolveList?, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | t :: ts', allowPo, fuel, rs, h => by
    simp only [TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure] at h
    cases ht : TyApp.resolve? T pc κ t allowPo fuel with
    | error _ => simp [ht] at h
    | ok r0 =>
      simp only [ht] at h
      cases hts : TyApp.resolveList? T pc κ ts' allowPo fuel with
      | error _ => simp [hts] at h
      | ok rs' =>
        simp only [hts, Except.ok.injEq] at h
        subst h
        simp [resolveList?_length_laws κ ts' allowPo fuel rs' hts]

private theorem evalOwnPlace_struct_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (p : MrPlace) (γt : LLBCThreadId) (vs : List LLBCVal)
    (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf_ty : Ty.Wf T pc.env.prog (.Tuple sizedFields head none))
    (hlen_sf : vs.length = sizedFields.length)
    (hlen_fa : vs.length = fieldApps.length)
    (hfields_iff : evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs 64 ⊣⊢@{IProp GF}
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        ([∗list] f;mv ∈ sizedFields;mvs,
          live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
        concretizesList κ 64 fieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ fieldApps γt vs 64)) :
    (if tupleFieldsAligned T p sizedFields then
      iprop(∃ id off, place_meta T p (.Tuple sizedFields head none) id off ∗
        evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs 64 ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
     else
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none) ∗
        concretizesList κ 64 fieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ fieldApps γt vs 64)) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv (.Tuple sizedFields head none) ∗
        (match mv with
         | .Tuple mvs =>
           ⌜vs.length = fieldApps.length ∧ mvs.length = fieldApps.length⌝ ∗
             concretizesList κ 64 fieldApps vs mvs ∗
             val_valid T pc.env (.Tuple mvs) (.Tuple sizedFields head none)
         | _ => ⌜False⌝) ∗
        (⌜vs.length = fieldApps.length⌝ ∗ evalOwnNoAddrList κ Φ fieldApps γt vs 64)) := by
  by_cases halign : tupleFieldsAligned T p sizedFields = true
  · simp only [halign, ↓reduceIte]
    have hsplit := fun mvs => live_place_pts_tuple_split (GF := GF) pc.env p (.own 1) mvs sizedFields head
      hwf_ty (tupleFieldsAligned_implies p sizedFields halign)
    isplit
    · iintro ⟨%id, %off, #Hm, Hfl, Hgaps⟩
      ihave Hfl' := hfields_iff.mp $$ Hfl
      icases Hfl' with ⟨%mvs, %hmvs, Hpts_f, Hc, Hna⟩
      ihave Hpts := (hsplit mvs).mpr $$ [Hm Hpts_f Hgaps]
      · iexists id, off; isplitr; · iexact Hm
        isplitr; · { ipureintro; omega }
        isplitl [Hpts_f]; · iexact Hpts_f
        · iexact Hgaps
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none)) $$ Hpts
      iexists (.Tuple mvs)
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Tuple mvs =>
        icases Hc with ⟨⟨_, %hmvs⟩, Hc, _⟩
        ihave Htup := (hsplit mvs).mp $$ Hpts
        icases Htup with ⟨%id, %off, #Hm, _, Hpts_f, Hgaps⟩
        iexists id, off
        isplitr; · iexact Hm
        isplitr [Hgaps]
        · iapply hfields_iff.mpr
          iexists mvs
          isplitr; · { ipureintro; omega }
          iframe Hpts_f Hc Hna
        · iexact Hgaps
      | _ => icases Hc with %hf; cases hf
  · have halign_f : tupleFieldsAligned T p sizedFields = false := by
      cases h : tupleFieldsAligned T p sizedFields <;> simp_all
    simp only [halign_f, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro ⟨%mvs, %hmvs, Hpts, Hc, Hna⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none)) $$ Hpts
      iexists (.Tuple mvs)
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Tuple mvs =>
        icases Hc with ⟨⟨_, %hmvs⟩, Hc, _⟩
        iexists mvs
        isplitr; · { ipureintro; omega }
        iframe Hpts Hc Hna
      | _ => icases Hc with %hf; cases hf

private theorem evalOwnPlace_enum_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (p : MrPlace) (γt : LLBCThreadId) (d : Int) (vs : List LLBCVal)
    (vFieldApps : List TyApp) (vmap : SpecMap Int Variant)
    (dt : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (var : Variant) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hwf_ty : Ty.Wf T pc.env.prog (.Enum vmap dt disc size align))
    (hvg : vmap.get d = some var)
    (hvt : var.ty = .Tuple vSized vHead none)
    (hlen_vs : vs.length = vSized.length)
    (hlen_fa : vs.length = vFieldApps.length)
    (hfields_iff : evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs 64 ⊣⊢@{IProp GF}
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        ([∗list] f;mv ∈ vSized;mvs,
          live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
        concretizesList κ 64 vFieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ vFieldApps γt vs 64)) :
    (if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        tupleFieldsAligned T p vSized then
      iprop(∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs 64 ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
        ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
     else
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) (.Enum vmap dt disc size align) ∗
        concretizesList κ 64 vFieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ vFieldApps γt vs 64)) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv (.Enum vmap dt disc size align) ∗
        (match mv with
         | .Variant d' (.Tuple mvs) =>
           if d == d' then
             ⌜vs.length = vFieldApps.length ∧ mvs.length = vFieldApps.length⌝ ∗
               concretizesList κ 64 vFieldApps vs mvs ∗
               val_valid T pc.env (.Variant d' (.Tuple mvs)) (.Enum vmap dt disc size align)
           else ⌜False⌝
         | _ => ⌜False⌝) ∗
        (⌜vs.length = vFieldApps.length⌝ ∗ evalOwnNoAddrList κ Φ vFieldApps γt vs 64)) := by
  have hif_elim : ∀ (d' : Int) (P : IProp GF),
      (if d == d' then P else iprop(⌜False⌝)) ⊢@{IProp GF} ⌜d = d'⌝ ∗ P := by
    intro d' P
    by_cases hd : (d == d') = true
    · simp only [hd, ↓reduceIte]
      iintro H; isplitr; · { ipureintro; exact beq_iff_eq.mp hd }
      · iexact H
    · have hdf : (d == d') = false := by cases h : (d == d') <;> simp_all
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      iintro %hf; cases hf
  by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
      tupleFieldsAligned T p vSized) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true] at hcond
    isplit
    · iintro ⟨%id, %off, #Hm, Hfl, Htag, Hgaps⟩
      ihave Hfl' := hfields_iff.mp $$ Hfl
      icases Hfl' with ⟨%mvs, %hmvs, Hpts_f, Hc, Hna⟩
      have hsplit := live_place_pts_enum_fields_split (GF := GF) pc.env p d mvs vmap dt disc size align
        var vSized vHead hwf_ty hvg hvt hcond.1 hcond.2
      ihave Hpts := hsplit.mpr $$ [Hm Hpts_f Htag Hgaps]
      · iexists id, off
        isplitr; · iexact Hm
        isplitr; · { ipureintro; omega }
        isplitl [Hpts_f]; · iexact Hpts_f
        isplitl [Htag]; · iexact Htag
        · iexact Hgaps
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Variant d (.Tuple mvs))
        (.Enum vmap dt disc size align)) $$ Hpts
      iexists (.Variant d (.Tuple mvs))
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · simp only [beq_self_eq_true, ↓reduceIte]
        isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Variant d' inner =>
        cases inner with
        | Tuple mvs =>
          ihave ⟨%hdeq, Hc'⟩ := (hif_elim d' _) $$ Hc
          subst hdeq
          icases Hc' with ⟨⟨_, %hmvs⟩, Hc', _⟩
          have hsplit := live_place_pts_enum_fields_split (GF := GF) pc.env p d mvs vmap dt disc size align
            var vSized vHead hwf_ty hvg hvt hcond.1 hcond.2
          ihave Henum := hsplit.mp $$ Hpts
          icases Henum with ⟨%id, %off, #Hm, _, Hpts_f, Htag, Hgaps⟩
          iexists id, off
          isplitr; · iexact Hm
          isplitr [Htag Hgaps]
          · iapply hfields_iff.mpr
            iexists mvs
            isplitr; · { ipureintro; omega }
            iframe Hpts_f Hc' Hna
          · iframe Htag Hgaps
        | _ => icases Hc with %hf; cases hf
      | _ => icases Hc with %hf; cases hf
  · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        tupleFieldsAligned T p vSized) = false := by
      cases h : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
          tupleFieldsAligned T p vSized) <;> simp_all
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro ⟨%mvs, %hmvs, Hpts, Hc, Hna⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Variant d (.Tuple mvs))
        (.Enum vmap dt disc size align)) $$ Hpts
      iexists (.Variant d (.Tuple mvs))
      isplitl [Hpts]; · iexact Hpts
      isplitr [Hna]
      · simp only [beq_self_eq_true, ↓reduceIte]
        isplitr; · { ipureintro; exact ⟨hlen_fa, by omega⟩ }
        isplitl [Hc]; · iexact Hc
        · iexact Hv
      · isplitr; · { ipureintro; exact hlen_fa }
        · iexact Hna
    · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
      cases mv with
      | Variant d' inner =>
        cases inner with
        | Tuple mvs =>
          ihave ⟨%hdeq, Hc'⟩ := (hif_elim d' _) $$ Hc
          subst hdeq
          icases Hc' with ⟨⟨_, %hmvs⟩, Hc', _⟩
          iexists mvs
          isplitr; · { ipureintro; omega }
          iframe Hpts Hc' Hna
        | _ => icases Hc with %hf; cases hf
      | _ => icases Hc with %hf; cases hf

private theorem map_snd_zip_of_length {α β : Type _} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map (·.2) = ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1; exact map_snd_zip_of_length xs ys (by simpa using h)

private theorem evalOwnNoAddr_adt_nonAlias_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      (match sem.adtEnv declId with
       | some entry =>
         match TyApp.resolveList? T pc κ subApps true 64 with
         | .ok rSub =>
           let argPreds := (subApps.zip rSub).map fun (a, r) =>
             (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                 else { (Φ a).later with concretizes := concretizesApp κ a })
           (entry.mkPreds argPreds mConsts' rty').ownNoAddr γt v
         | .error _ => iprop(⌜False⌝)
       | none =>
         if adt.isBox then
           match subApps[0]? with
           | some innerApp =>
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
         else if adt.isUnsafeCell then
           match v, rty'.ty.layout? T with
           | .unsafeCell cid bs, some (.Sized sz _) =>
             iprop(⌜bs.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs) ∗
               (∃ q_idle, pcellPark cid 1 q_idle))
           | _, _ => iprop(⌜False⌝)
         else
           match adt.kind with
           | .Struct fields =>
             match rty'.ty, v with
             | .Tuple _ _ none, .tuple vs =>
               iprop(⌜vs.length = fields.length⌝ ∗
                 evalOwnNoAddrList κ Φ
                   (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) γt vs 64)
             | _, _ => iprop(⌜False⌝)
           | .Enum variants =>
             match rty'.ty, v with
             | .Enum vmap _ _ _ _, .variant d vs =>
               match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
               | some (_, _, vFields), some _ =>
                 iprop(⌜vs.length = vFields.length⌝ ∗
                   evalOwnNoAddrList κ Φ
                     (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs))
                     γt vs 64)
               | _, _ => iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | .Union _ =>
             iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝)
           | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro hno hbot
  unfold evalOwnNoAddr
  rw [hres_f, hlist, htrs, hget_p]; dsimp only
  clean_outer_loan hno hbot
  rw [hadt, hct]; dsimp only
  exact match_adtKind_nonAlias adt.kind _ _ hna

private theorem evalOwnPlace_adt_nonAlias_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      (match sem.adtEnv declId with
       | some entry =>
         match TyApp.resolveList? T pc κ subApps true 64 with
         | .ok rSub =>
           let argPreds := (subApps.zip rSub).map fun (a, r) =>
             (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                 else { (Φ a).later with concretizes := concretizesApp κ a })
           (entry.mkPreds argPreds mConsts' rty').ownPlace γt p v
         | .error _ => iprop(⌜False⌝)
       | none =>
         if adt.isBox then
           match subApps[0]? with
           | some innerApp =>
             match v with
             | .box p' inner_v =>
               iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                 ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                   p'.ptr.metadata = none ∧
                   p'.aligned = true ∧
                   0 < p'.ptr.thin_pointer.addr ∧
                   al.isAligned p'.ptr.thin_pointer.addr = true ∧
                   (match TyApp.resolve? T pc κ innerApp false 64 with
                    | .ok irty => irty.ty.layout? T = some (.Sized sz al)
                    | .error _ => False)⌝ ∗
                 live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗
                 stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                 evalOwnPlace κ Φ innerApp γt p' inner_v 64)
             | _ => iprop(⌜False⌝)
           | none => iprop(⌜False⌝)
         else if adt.isUnsafeCell then
           match v, rty'.ty.layout? T with
           | .unsafeCell cid bs, some (.Sized sz _) =>
             iprop(⌜bs.length = sz.bytesNat⌝ ∗
               live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗
               pcellAuth cid (some bs) ∗
               (∃ q_idle, pcellPark cid 1 q_idle))
           | _, _ => iprop(⌜False⌝)
         else
           match adt.kind with
           | .Struct fields =>
             let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
             match rty'.ty, v with
             | .Tuple sizedFields head none, .tuple vs =>
               if vs.length == sizedFields.length && vs.length == fieldApps.length then
                 if tupleFieldsAligned T p sizedFields then
                   iprop(∃ id off, place_meta T p rty'.ty id off ∗
                     evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs 64 ∗
                     ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                       ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                         live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                 else
                   iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                     live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty'.ty ∗
                     concretizesList κ 64 fieldApps vs mvs ∗
                     evalOwnNoAddrList κ Φ fieldApps γt vs 64)
               else iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | .Enum variants =>
             match rty'.ty, v with
             | .Enum vmap _ _ size _, .variant d vs =>
               match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
               | some (_, _, vFields), some var =>
                 let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                 match var.ty with
                 | .Tuple vSized _ none =>
                   if vs.length == vSized.length && vs.length == vFieldApps.length then
                     if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                        tupleFieldsAligned T p vSized then
                       iprop(∃ id off, place_meta T p rty'.ty id off ∗
                         evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs 64 ∗
                         ([∗list] e ∈ var.tagger.entries,
                           ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                             live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                         ([∗list] g ∈ complementGaps size
                             (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                           ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                             live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                     else
                       iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                         live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty'.ty ∗
                         concretizesList κ 64 vFieldApps vs mvs ∗
                         evalOwnNoAddrList κ Φ vFieldApps γt vs 64)
                   else iprop(⌜False⌝)
                 | _ => iprop(⌜False⌝)
               | _, _ => iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | .Union _ =>
             iprop(∃ cs : List (List ByteVal), ⌜v = .union cs⌝ ∗
               live_place_pts T pc.env p (.own 1) (.Union cs) rty'.ty)
           | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro hno hbot
  dsimp only
  conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]; dsimp only
  apply Eq.trans
  · exact match_clean_val_place v hno hbot p _ _
  rw [hadt, hct]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hna inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rfl

private theorem concretizesApp_adt_nonAlias_eq
    (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
      (match sem.adtEnv declId with
       | some entry =>
         match TyApp.resolveList? T pc κ subApps true 64 with
         | .ok rSub =>
           iprop(□ entry.concretizes rSub mConsts' rty' v mv ∗ val_valid T pc.env mv rty'.ty)
         | .error _ => iprop(⌜False⌝)
       | none =>
         if adt.isBox then
           iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
             ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
             val_valid T pc.env (.Ptr p'.ptr) rty'.ty)
         else if adt.isUnsafeCell then
           iprop(∃ (cid : CellId) (bs : List ByteVal) (sz : Size) (al : Align),
             ⌜rty'.ty.layout? T = some (.Sized sz al) ∧
               v = .unsafeCell cid bs ∧ bs.length = sz.bytesNat ∧
               OptionT.run (rty'.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
             val_valid T pc.env mv rty'.ty)
         else
           match adt.kind with
           | .Struct fields =>
             match rty'.ty, v, mv with
             | .Tuple _ _ none, .tuple vs, .Tuple mvs =>
               iprop(⌜vs.length = fields.length ∧ mvs.length = fields.length⌝ ∗
                 concretizesList κ 64
                   (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs mvs ∗
                 val_valid T pc.env (.Tuple mvs) rty'.ty)
             | _, _, _ => iprop(⌜False⌝)
           | .Enum variants =>
             match rty'.ty, v, mv with
             | .Enum vmap _ _ _ _, .variant d vs, .Variant d' (.Tuple mvs) =>
               if d == d' then
                 match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                 | some (_, _, vFields), some _ =>
                   iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                     concretizesList κ 64
                       (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs mvs ∗
                     val_valid T pc.env (.Variant d' (.Tuple mvs)) rty'.ty)
                 | _, _ => iprop(⌜False⌝)
               else iprop(⌜False⌝)
             | _, _, _ => iprop(⌜False⌝)
           | .Union _ =>
             iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧ mv = .Union cs⌝ ∗
               val_valid T pc.env (.Union cs) rty'.ty)
           | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro subApps subTrArgs
  unfold concretizesApp
  rw [hres_f, hlist, htrs, hget_p]; dsimp only
  rw [hadt]
  split
  · rename_i adt' mConsts'' rTraits'' hadt' hct'
    cases hadt'
    change resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts'', rTraits'') at hct'
    rw [hct] at hct'
    cases hct'
    exact match_adtKind_nonAlias adt.kind _ _ hna
  · rename_i hne_ct
    exfalso
    apply hne_ct adt mConsts' rTraits' rfl
    change resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits')
    exact hct

private theorem evalOwnPlace_adt_nonAlias_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (hΦ : ∀ (t : TyApp) (rty : ResolvedTy),
      TyApp.TraitRefsWf T pc.env.prog t →
      TyApp.resolve? T pc κ t true 64 = .ok rty →
      ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesApp κ t v mv 64 ∗
            (Φ t).ownNoAddr γt v))
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (htr : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty')
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true) (aliasFuel : Nat)
    (hstruct : ∀ (fields : List PolyTyId) (rTys63 rFields : List ResolvedTy)
        (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout) (vs : List LLBCVal),
        adt.isBox = false → adt.isUnsafeCell = false →
        adt.kind = .Struct fields →
        TyApp.resolveList? T pc κ (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) true 64 = .ok rTys63 →
        fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFields →
        rty'.ty = .Tuple sizedFields head none →
        v = .tuple vs →
        sizedFields.length = rFields.length →
        (∀ i (hi : i < rFields.length) (hs : i < sizedFields.length), (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) →
        vs.length = fields.length →
        let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
        let fieldApps := fields.map (fun fid => TyApp.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) mConsts' subTrArgs)
        evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs 64 ⊣⊢@{IProp GF}
          iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
            ([∗list] f;mv ∈ sizedFields;mvs,
              live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
            concretizesList κ 64 fieldApps vs mvs ∗
            evalOwnNoAddrList κ Φ fieldApps γt vs 64))
    (henum : ∀ (variants : List (String × Int × List PolyTyId)) (rTys63 : List ResolvedTy)
        (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator) (size : Size) (align : Align)
        (d : Int) (vs : List LLBCVal) (vn : String) (vd : Int) (vFields : List PolyTyId)
        (var : Variant) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout) (rFs : List ResolvedTy),
        adt.isBox = false → adt.isUnsafeCell = false →
        adt.kind = .Enum variants →
        TyApp.resolveList? T pc κ (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) true 64 = .ok rTys63 →
        rty'.ty = .Enum vmap dt disc size align →
        v = .variant d vs →
        variants.find? (fun (_, vd, _) => vd == d) = some (vn, vd, vFields) →
        vmap.get d = some var →
        var.ty = .Tuple vSized vHead none →
        vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFs →
        vSized.length = rFs.length →
        (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) →
        vs.length = vFields.length →
        let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
        let vFieldApps := vFields.map (fun fid => TyApp.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) mConsts' subTrArgs)
        evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs 64 ⊣⊢@{IProp GF}
          iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
            ([∗list] f;mv ∈ vSized;mvs,
              live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
            concretizesList κ 64 vFieldApps vs mvs ∗
            evalOwnNoAddrList κ Φ vFieldApps γt vs 64)) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
    resolveTraitArgs?_buildTraitArgs κ htrs hct
  have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s := by
    intro s hs; simp only [subApps, List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; exact htr
  have hona_eq := evalOwnNoAddr_adt_nonAlias_eq κ Φ hres_f hlist htrs hget_p hadt hct hna γt v aliasFuel hno hbot
  dsimp only at hona_eq
  have hcon_eq := fun mv => concretizesApp_adt_nonAlias_eq κ hres_f hlist htrs hget_p hadt hct hna v mv aliasFuel
  dsimp only at hcon_eq
  have hopl_eq := evalOwnPlace_adt_nonAlias_eq κ Φ hres_f hlist htrs hget_p hadt hct hna γt p v aliasFuel hno hbot
  dsimp only at hopl_eq
  rw [hopl_eq, hona_eq]
  simp only [hcon_eq]
  cases hsem : sem.adtEnv declId with
  | some entry =>
    dsimp only
    cases hrsub : TyApp.resolveList? T pc κ subApps true 64 with
    | error _ => dsimp only; exact hfalse
    | ok rSub =>
      dsimp only
      let args := (subApps.zip rSub).map fun (a, r) =>
        (r, { Φ a with concretizes := concretizesApp κ a })
      have heff : (args.map fun (r, P) =>
            (r, if entry.isContractive then P else P.later)) =
          ((subApps.zip rSub).map fun x =>
            (x.2, if entry.isContractive then
                { concretizes := fun v mv => concretizesApp κ x.1 v mv,
                  ownNoAddr := (Φ x.1).ownNoAddr, ownPlace := (Φ x.1).ownPlace, shrPlace := (Φ x.1).shrPlace }
              else
                { concretizes := fun v mv => concretizesApp κ x.1 v mv,
                  ownNoAddr := (Φ x.1).later.ownNoAddr, ownPlace := (Φ x.1).later.ownPlace, shrPlace := (Φ x.1).later.shrPlace })) := by
        simp only [args, List.map_map, Function.comp_def]
        congr 1
      have hmap1 : args.map (·.1) = rSub := by
        simp only [args, List.map_map, Function.comp_def]
        exact map_snd_zip_of_length subApps rSub (resolveList?_length_laws κ subApps true 64 rSub hrsub).symm
      have hargs : ∀ arg ∈ args, ∀ γt p w,
          w.hasOuterLoan = false → w.hasNoBot = true → w.hasNoOuterUnsafeCell = true →
          arg.2.ownPlace γt p w ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv arg.1.ty ∗
              arg.2.concretizes w mv ∗ arg.2.ownNoAddr γt w) := by
        intro arg harg γt' p' w hw1 hw2 hw3
        simp only [args, List.mem_map] at harg
        rcases harg with ⟨⟨a, r⟩, hmem, rfl⟩
        exact hΦ a r (htr_sub a (List.of_mem_zip hmem).1)
          (resolveList?_zip_mem_resolve? κ subApps rSub hrsub a r hmem) γt' p' w hw1 hw2 hw3
      have hbridge := (hSemWf declId entry hsem).mkPreds_ownPlace_iff_ownVal
        args mConsts' rty' hargs γt p v hno hbot huc
      rw [heff, hmap1] at hbridge
      isplit
      · iintro H
        ihave H' := hbridge.mp $$ H
        icases H' with ⟨%mv, Hpts, #Hc, #Hv, Hna⟩
        iexists mv; iframe Hpts Hc Hv Hna
      · iintro ⟨%mv, Hpts, ⟨#Hc, #Hv⟩, Hna⟩
        iapply hbridge.mpr
        iexists mv; iframe Hpts Hc Hv Hna
  | none =>
    by_cases hbox : adt.isBox = true
    · simp only [hbox, ↓reduceIte]
      cases subApps[0]? with
      | none =>
        dsimp only
        isplit
        · iintro %hf; cases hf
        · iintro ⟨%mv, _, _, %hf⟩; cases hf
      | some innerApp =>
        cases v with
        | box p' iv =>
          isplit
          · iintro ⟨%id, %sz, %al, %hp, Hpts, Hss, Hinner⟩
            ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
            iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
            isplitr [Hss Hinner]
            · iexists p', iv; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
              · iexact Hv
            · iexists id, sz, al; isplitr; · { ipureintro; exact hp }
              · iframe Hss Hinner
          · iintro ⟨%mv, Hpts, ⟨%p'', %_iv, ⟨%hv, %hmv⟩, _⟩, ⟨%id, %sz, %al, %hp, Hss, Hinner⟩⟩
            cases hv; subst hmv
            iexists id, sz, al; isplitr; · { ipureintro; exact hp }
            · iframe Hpts Hss Hinner
        | _ =>
          dsimp only
          isplit
          · iintro %hf; cases hf
          · iintro ⟨%mv, _, _, %hf⟩; cases hf
    · have hbox_f : adt.isBox = false := Bool.eq_false_iff.mpr hbox
      simp only [hbox_f, Bool.false_eq_true, ↓reduceIte]
      by_cases huc_adt : adt.isUnsafeCell = true
      · simp only [huc_adt, ↓reduceIte]
        cases v with
        | unsafeCell _ _ => simp [LLBCVal.hasNoOuterUnsafeCell] at huc
        | _ =>
          dsimp only
          isplit
          · iintro %hf; cases hf
          · iintro ⟨%mv, _, _, %hf⟩; cases hf
      · have huc_f : adt.isUnsafeCell = false := Bool.eq_false_iff.mpr huc_adt
        simp only [huc_f, Bool.false_eq_true, ↓reduceIte]
        cases hkind : adt.kind with
        | Opaque => dsimp only; exact hfalse
        | Alias inner => exact False.elim (hna inner hkind)
        | Union _ =>
          dsimp only
          isplit
          · iintro ⟨%cs, %hv, Hpts⟩
            ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Union cs) rty'.ty) $$ Hpts
            iexists (.Union cs); isplitl [Hpts]; · iexact Hpts
            isplitr
            · iexists cs; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
              · iexact Hv
            · iexists cs; ipureintro; exact hv
          · iintro ⟨%mv, Hpts, ⟨%cs₁, ⟨%hv, %hmv⟩, _⟩, ⟨%cs₂, %hv₂⟩⟩
            subst hmv; rw [hv] at hv₂; cases hv₂
            iexists cs₁; isplitr; · { ipureintro; exact hv }
            · iexact Hpts
        | Struct fields =>
          dsimp only
          obtain ⟨rTys63, mConsts63, rTraits63, entryTraits, rFields, sizedFields, head, unsizedField,
            hforT, hct63, hmap, hcongr, hr_ty, hu_none⟩ :=
            resolvePoly?_struct_fields_direct hget_p hadt hbox_f hkind hpoly
          rw [hct] at hct63; cases hct63
          have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
            obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt tArgs 0 [] rTys63 hforT
            simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
          rw [hr_ty] at hfalse ⊢
          cases unsizedField with
          | some _ => dsimp only; exact hfalse
          | none =>
            obtain ⟨hlen_sf_rf, hfield_tys⟩ := hu_none rfl
            have hwf_ty : Ty.Wf T pc.env.prog (.Tuple sizedFields head none) := by
              rw [← hr_ty]
              exact (TyApp.resolve?_wf pc κ htr hres_f).1
            cases v with
            | tuple vs =>
              dsimp only
              let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
              have hlen_fa : fieldApps.length = sizedFields.length := by
                have := (mapM_resolvePoly_getElem
                  { tyArgs := rTys63, constArgs := mConsts', traitArgs := entryTraits } fields rFields hmap).1
                simp only [fieldApps, List.length_map]; omega
              by_cases hlen_vs : vs.length = fieldApps.length
              · have hlen_sf : vs.length = sizedFields.length := by omega
                have hlen_f : vs.length = fields.length := by simpa [fieldApps] using hlen_vs
                have h_if : (vs.length == sizedFields.length &&
                    vs.length == (fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = true := by
                  rw [List.length_map, ← hlen_f, ← hlen_sf, beq_self_eq_true, Bool.and_self]
                rw [h_if]; simp only [↓reduceIte]
                cases hmap_adt : fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
                    { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
                | ok rFields' =>
                  have hrf_eq : rFields' = rFields :=
                    mapM_eq_of_pointwise_agree hmap_adt hmap
                      (fun fid hfid a b ha hb => (hcongr fid hfid b a hb ha).symm)
                  subst hrf_eq
                  have hfields_iff := hstruct fields rTys63 rFields' sizedFields head vs hbox_f huc_f hkind
                    hsub_list hmap_adt hr_ty rfl hlen_sf_rf hfield_tys hlen_f
                  have hres_s := evalOwnPlace_struct_iff_ownVal κ Φ p γt vs fieldApps sizedFields head
                    hwf_ty hlen_sf hlen_vs hfields_iff
                  simp only [fieldApps, List.length_map] at hres_s
                  isplit
                  · iintro H
                    ihave ⟨%mv, Hpts, Hc, Hna⟩ := hres_s.mp $$ H
                    iexists mv; isplitl [Hpts]; · iexact Hpts
                    isplitr [Hna]
                    · cases mv with
                      | Tuple mvs => iexact Hc
                      | _ => iexact Hc
                    · iexact Hna
                  · iintro ⟨%mv, Hpts, Hc, Hna⟩
                    iapply hres_s.mpr
                    iexists mv; isplitl [Hpts]; · iexact Hpts
                    isplitr [Hna]
                    · cases mv with
                      | Tuple mvs => iexact Hc
                      | _ => iexact Hc
                    · iexact Hna
                | error err =>
                  obtain ⟨i, hi_f, err', herr_i⟩ := exists_getElem_error_of_mapM_error hmap_adt
                  have hi_fa : i < fieldApps.length := by simpa [fieldApps] using hi_f
                  have hfa_i : fieldApps[i]'hi_fa = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by
                    simp [fieldApps]
                  have hres_err : TyApp.resolve? T pc κ
                      (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err' := by
                    unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                    rw [hsubTrs]; exact herr_i
                  have hfl_err := evalOwnPlaceFieldList_poly_error κ Φ fieldApps p sizedFields γt vs
                    i hi_fa hlen_vs (by omega) hfa_i hres_err
                  have hcl_err := fun (mvs : List MrValue) (hmvs : mvs.length = fieldApps.length) =>
                    concretizesList_poly_error κ fieldApps vs mvs i hi_fa hlen_vs hmvs hfa_i hres_err
                  isplit
                  · by_cases halign : tupleFieldsAligned T p sizedFields = true
                    · simp only [halign, ↓reduceIte]
                      iintro ⟨%id, %off, _, Hfl, _⟩
                      ihave %hf := hfl_err $$ Hfl
                      cases hf
                    · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
                      simp only [halign_f, Bool.false_eq_true, ↓reduceIte]
                      iintro ⟨%mvs, %hmvs, _, Hc, _⟩
                      ihave %hf := (hcl_err mvs (by omega)) $$ Hc
                      cases hf
                  · iintro ⟨%mv, _, Hmv, _⟩
                    cases mv with
                    | Tuple mvs =>
                      dsimp only
                      icases Hmv with ⟨⟨_, %hlen2⟩, Hc, _⟩
                      ihave %hf := (hcl_err mvs (by simpa [fieldApps] using hlen2)) $$ Hc
                      cases hf
                    | _ => icases Hmv with %hf; cases hf
              · have hne_f : vs.length ≠ fields.length := by simpa [fieldApps] using hlen_vs
                have h_if_f : (vs.length == sizedFields.length &&
                    vs.length == (fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = false := by
                  rw [List.length_map, beq_false_of_ne hne_f, Bool.and_false]
                rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]
                isplit
                · iintro %hf; cases hf
                · iintro ⟨%mv, _, _, %hf, _⟩; exact False.elim (hne_f hf)
            | _ => dsimp only; exact hfalse
        | Enum variants =>
          dsimp only
          obtain ⟨rTys63, mConsts63, rTraits63, entryTraits, rVariants, vmap, discTy, disc, size, align,
            hforT, hct63, hmap, hcongr, hr_ty, hvar_inv⟩ :=
            resolvePoly?_enum_fields_direct hget_p hadt hbox_f hkind hpoly
          rw [hct] at hct63; cases hct63
          have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
            obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt tArgs 0 [] rTys63 hforT
            simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
          rw [hr_ty] at hfalse ⊢
          have hwf_ty : Ty.Wf T pc.env.prog (.Enum vmap discTy disc size align) := by
            rw [← hr_ty]
            exact (TyApp.resolve?_wf pc κ htr hres_f).1
          cases v with
          | variant d vs =>
            dsimp only
            cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
            | none =>
              dsimp only
              isplit
              · iintro %hf; cases hf
              · iintro ⟨%mv, _, _, %hf⟩; cases hf
            | some vd_res =>
              rcases vd_res with ⟨vn, vd, vFields⟩
              cases hvg : vmap.get d with
              | none =>
                dsimp only
                isplit
                · iintro %hf; cases hf
                · iintro ⟨%mv, _, _, %hf⟩; cases hf
              | some var =>
                obtain ⟨rFs, hrFs_mem, hmap_rFs⟩ :=
                  enum_variants_find_mapM { tyArgs := rTys63, constArgs := mConsts', traitArgs := entryTraits }
                    d vn vd vFields variants rVariants hvf hmap
                obtain ⟨var', vSized', vHead', hvg', hvt', hlen_vs_rf, hfield_tys⟩ :=
                  hvar_inv d rFs hrFs_mem
                rw [hvg] at hvg'; cases hvg'
                dsimp only; rw [hvt']; dsimp only
                let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                have hlen_fa : vFieldApps.length = vSized'.length := by
                  have := (mapM_resolvePoly_getElem
                    { tyArgs := rTys63, constArgs := mConsts', traitArgs := entryTraits } vFields rFs hmap_rFs).1
                  simp only [vFieldApps, List.length_map]; omega
                by_cases hlen_vs : vs.length = vFieldApps.length
                · have hlen_vs' : vs.length = vSized'.length := by omega
                  have hlen_vf : vs.length = vFields.length := by simpa [vFieldApps] using hlen_vs
                  have h_if : (vs.length == vSized'.length &&
                      vs.length == (vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = true := by
                    rw [List.length_map, ← hlen_vf, ← hlen_vs', beq_self_eq_true, Bool.and_self]
                  rw [h_if]; simp only [↓reduceIte]
                  cases hmap_adt : vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
                      { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
                  | ok rFs' =>
                    have hvf_mem : (vn, vd, vFields) ∈ variants := List.mem_of_find?_eq_some hvf
                    have hrfs_eq : rFs' = rFs :=
                      mapM_eq_of_pointwise_agree hmap_adt hmap_rFs
                        (fun fid hfid a b ha hb => (hcongr vn vd vFields hvf_mem fid hfid b a hb ha).symm)
                    subst hrfs_eq
                    have hfields_iff := henum variants rTys63 vmap discTy disc size align d vs vn vd vFields
                      var vSized' vHead' rFs' hbox_f huc_f hkind hsub_list hr_ty rfl hvf hvg hvt'
                      hmap_adt hlen_vs_rf hfield_tys hlen_vf
                    have hres_e := evalOwnPlace_enum_iff_ownVal κ Φ p γt d vs vFieldApps vmap discTy disc size align
                      var vSized' vHead' hwf_ty hvg hvt' hlen_vs' hlen_vs hfields_iff
                    simp only [vFieldApps, List.length_map] at hres_e
                    have hc_red : ∀ (d' : Int) (mvs : List MrValue),
                        (if d == d' then
                          match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                          | some (_, _, vFields), some _ =>
                            iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                              concretizesList κ 64
                                (vFields.map fun fid => TyApp.poly fid subApps mConsts' subTrArgs) vs mvs ∗
                              val_valid T pc.env (.Variant d' (.Tuple mvs)) (.Enum vmap discTy disc size align))
                          | _, _ => iprop(⌜False⌝)
                         else iprop(⌜False⌝)) =
                        (if d == d' then
                          iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                            concretizesList κ 64
                              (vFields.map fun fid => TyApp.poly fid subApps mConsts' subTrArgs) vs mvs ∗
                            val_valid T pc.env (.Variant d' (.Tuple mvs)) (.Enum vmap discTy disc size align))
                         else iprop(⌜False⌝)) := fun d' mvs => by rw [hvf, hvg]
                    isplit
                    · iintro H
                      ihave ⟨%mv, Hpts, Hc, Hna⟩ := hres_e.mp $$ H
                      iexists mv; isplitl [Hpts]; · iexact Hpts
                      isplitr [Hna]
                      · cases mv with
                        | Variant d' inner => cases inner with
                          | Tuple mvs => dsimp only; rw [hc_red d' mvs]; iexact Hc
                          | _ => iexact Hc
                        | _ => iexact Hc
                      · iexact Hna
                    · iintro ⟨%mv, Hpts, Hc, Hna⟩
                      iapply hres_e.mpr
                      iexists mv; isplitl [Hpts]; · iexact Hpts
                      isplitr [Hna]
                      · cases mv with
                        | Variant d' inner => cases inner with
                          | Tuple mvs =>
                            dsimp only; rw [← hc_red d' mvs]; iexact Hc
                          | _ => iexact Hc
                        | _ => iexact Hc
                      · iexact Hna
                  | error err =>
                    obtain ⟨i, hi_f, err', herr_i⟩ := exists_getElem_error_of_mapM_error hmap_adt
                    have hi_fa : i < vFieldApps.length := by simpa [vFieldApps] using hi_f
                    have hfa_i : vFieldApps[i]'hi_fa = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by
                      simp [vFieldApps]
                    have hres_err : TyApp.resolve? T pc κ
                        (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err' := by
                      unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                      rw [hsubTrs]; exact herr_i
                    have hfl_err := evalOwnPlaceFieldList_poly_error κ Φ vFieldApps p vSized' γt vs
                      i hi_fa hlen_vs (by omega) hfa_i hres_err
                    have hcl_err := fun (mvs : List MrValue) (hmvs : mvs.length = vFieldApps.length) =>
                      concretizesList_poly_error κ vFieldApps vs mvs i hi_fa hlen_vs hmvs hfa_i hres_err
                    isplit
                    · by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) &&
                          tupleFieldsAligned T p vSized') = true
                      · simp only [hcond, ↓reduceIte]
                        iintro ⟨%id, %off, _, Hfl, _⟩
                        ihave %hf := hfl_err $$ Hfl
                        cases hf
                      · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) &&
                            tupleFieldsAligned T p vSized') = false := Bool.eq_false_iff.mpr hcond
                        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
                        iintro ⟨%mvs, %hmvs, _, Hc, _⟩
                        ihave %hf := (hcl_err mvs (by omega)) $$ Hc
                        cases hf
                    · iintro ⟨%mv, _, Hmv, _⟩
                      cases mv with
                      | Variant d' inner =>
                        cases inner with
                        | Tuple mvs =>
                          dsimp only
                          by_cases hd : (d == d') = true
                          · simp only [hd, ↓reduceIte, hvf, hvg]
                            icases Hmv with ⟨⟨_, %hlen2⟩, Hc, _⟩
                            ihave %hf := (hcl_err mvs (by simpa [vFieldApps] using hlen2)) $$ Hc
                            cases hf
                          · have hdf : (d == d') = false := Bool.eq_false_iff.mpr hd
                            simp only [hdf, Bool.false_eq_true, ↓reduceIte]
                            icases Hmv with %hf; cases hf
                        | _ => icases Hmv with %hf; cases hf
                      | _ => icases Hmv with %hf; cases hf
                · have hne_vf : vs.length ≠ vFields.length := by simpa [vFieldApps] using hlen_vs
                  have h_if_f : (vs.length == vSized'.length &&
                      vs.length == (vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)).length) = false := by
                    rw [List.length_map, beq_false_of_ne hne_vf, Bool.and_false]
                  rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]
                  isplit
                  · iintro %hf; cases hf
                  · iintro ⟨%mv, _, _, %hf, _⟩; exact False.elim (hne_vf hf)
          | _ => dsimp only; exact hfalse

private theorem evalOwnPlace_ref_mut_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      (match v with
       | .borrowMut ℓ v_in =>
         iprop(∃ p' : MrPlace,
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗
           (ℓ ↦addr p') ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
       | .borrowRes ℓ =>
         iprop(∃ p' : MrPlace,
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗ (ℓ ↦addr p'))
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnNoAddr_ref_mut_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      (match v with
       | .borrowMut ℓ v_in =>
         iprop(∃ p' : MrPlace, (ℓ ↦addr p') ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
       | .borrowRes _ => iprop(emp)
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnPlace_box_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      (match v with
       | .box p' inner_v =>
         iprop(∃ (id : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
             p'.ptr.metadata = none ∧
             p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧
             al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (.Sized sz al)
              | .error _ => False)⌝ ∗
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗
           stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnNoAddr_box_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      (match v with
       | .box p' inner_v =>
         iprop(∃ (id : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
             p'.ptr.metadata = none ∧
             p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧
             al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (.Sized sz al)
              | .error _ => False)⌝ ∗
           stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace κ Φ (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnPlace_array_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      (match rty'.ty, v with
       | .Array mElem mCount, .array vs =>
         match mElem.layout? T with
         | some (.Sized elemSz _) =>
           if vs.length == mCount.toNat then
             iprop(∃ id off, place_meta T p rty'.ty id off ∗
               evalOwnPlaceArrayElems κ Φ (.poly elem tyApps cArgs trArgs) p elemSz 0 γt vs 64)
           else iprop(⌜False⌝)
         | _ => iprop(⌜False⌝)
       | _, _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem evalOwnNoAddr_array_eq
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v.hasNoBot = true →
    evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      (match rty'.ty, v with
       | .Array _ mCount, .array vs =>
         iprop(⌜vs.length = mCount.toNat⌝ ∗
           evalOwnNoAddrList κ Φ
             (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) γt vs 64)
       | _, _ => iprop(⌜False⌝)) := by
  intro hno hbot
  conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
  cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)

private theorem concretizesApp_array_eq
    (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
      (match rty'.ty with
       | .Array _ mCount =>
         match v, mv with
         | .array vs, .Tuple mvs =>
           iprop(⌜vs.length = mCount.toNat ∧ mvs.length = vs.length⌝ ∗
             concretizesList κ 64
               (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) vs mvs)
         | _, _ => iprop(⌜False⌝)
       | _ => iprop(⌜False⌝)) := by
  unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]; dsimp only; rfl

private theorem evalOwnPlace_ref_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {mutbl : Mutability} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Ref mutbl inner))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  cases mutbl with
  | Immutable =>
    have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ⌝ ∗
          live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗ (ℓ ↦addr p')) := by
      conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
      cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)
    have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
        iprop(∃ (ℓ : Loan), ⌜v = .borrowShr ℓ⌝) := by
      conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
      cases v <;> first | (simp at hbot; done) | (simp [LLBCVal.hasOuterLoan] at hno; done) | (dsimp only; try rfl)
    have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ ∧ mv = .Ptr p'.ptr⌝ ∗
          (ℓ ↦addr p') ∗ val_valid T pc.env (.Ptr p'.ptr) rty'.ty) := by
      intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
    rw [hopl_eq, hona_eq]; simp only [hcon_eq]
    isplit
    · iintro ⟨%ℓ, %p', %hv, Hpts, #Htok⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
      iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iexists ℓ, p'; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
        · iframe Htok Hv
      · iexists ℓ; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%ℓ, %p', ⟨%hv, %hmv⟩, #Htok, _⟩, _⟩
      subst hmv; iexists ℓ, p'
      isplitr; · { ipureintro; exact hv }
      · iframe Hpts Htok
  | Mutable =>
    have hopl_eq := evalOwnPlace_ref_mut_eq κ Φ hres_f hlist htrs hget_p γt p v aliasFuel hno hbot
    have hona_eq := evalOwnNoAddr_ref_mut_eq κ Φ hres_f hlist htrs hget_p γt v aliasFuel hno hbot
    have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
        (match v with
         | .borrowMut ℓ _ =>
           iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
             val_valid T pc.env (.Ptr p'.ptr) rty'.ty)
         | .borrowRes ℓ =>
           iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
             val_valid T pc.env (.Ptr p'.ptr) rty'.ty)
         | _ => iprop(⌜False⌝)) := by
      intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]; cases v <;> rfl
    rw [hopl_eq, hona_eq]; simp only [hcon_eq]
    cases v with
    | borrowMut ℓ v_in =>
      isplit
      · iintro ⟨%p', Hpts, #Htok, Hinner⟩
        ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
        iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
        isplitr [Hinner]
        · iexists p'; isplitr; · { ipureintro; rfl }
          · iframe Htok Hv
        · iexists p'; iframe Htok Hinner
      · iintro ⟨%mv, Hpts, ⟨%p₁, %hmv, #Htok1, _⟩, ⟨%p₂, #Htok2, Hinner⟩⟩
        subst hmv
        ihave %hp := loanAddrTok_agree_wand $$ Htok1 Htok2
        subst hp
        iexists p₁; iframe Hpts Htok1 Hinner
    | borrowRes ℓ =>
      isplit
      · iintro ⟨%p', Hpts, #Htok⟩
        ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
        iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
        isplitr
        · iexists p'; isplitr; · { ipureintro; rfl }
          · iframe Htok Hv
        · itrivial
      · iintro ⟨%mv, Hpts, ⟨%p', %hmv, #Htok, _⟩, _⟩
        subst hmv; iexists p'; iframe Hpts Htok
    | _ =>
      dsimp only
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, _, %hf⟩; cases hf

private theorem evalOwnPlace_box_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hopl_eq := evalOwnPlace_box_eq κ Φ hres_f hlist htrs hget_p γt p v aliasFuel hno hbot
  have hona_eq := evalOwnNoAddr_box_eq κ Φ hres_f hlist htrs hget_p γt v aliasFuel hno hbot
  have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
      iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
        ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
        val_valid T pc.env (.Ptr p'.ptr) rty'.ty) := by
    intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
  rw [hopl_eq, hona_eq]; simp only [hcon_eq]
  cases v with
  | box p' iv =>
    isplit
    · iintro ⟨%id, %sz, %al, %hp, Hpts, Hss, Hinner⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty) $$ Hpts
      iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
      isplitr [Hss Hinner]
      · iexists p', iv; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
        · iexact Hv
      · iexists id, sz, al; isplitr; · { ipureintro; exact hp }
        · iframe Hss Hinner
    · iintro ⟨%mv, Hpts, ⟨%p'', %_iv, ⟨%hv, %hmv⟩, _⟩, ⟨%id, %sz, %al, %hp, Hss, Hinner⟩⟩
      cases hv; subst hmv
      iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      · iframe Hpts Hss Hinner
  | _ =>
    dsimp only
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, _, %hf⟩; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem all_hasNoOuterUnsafeCell_of_attach {vs : List LLBCVal}
    (h : vs.attach.all (fun ⟨x, _⟩ => x.hasNoOuterUnsafeCell) = true) :
    vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
  rw [List.all_eq_true] at h ⊢
  intro w hw
  exact h ⟨w, hw⟩ (List.mem_attach vs ⟨w, hw⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_zip_of_getElem?_laws {α β : Type _} (xs : List α) (ys : List β) (i : Nat)
    (a : α) (b : β) (ha : xs[i]? = some a) (hb : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  rw [List.getElem?_eq_some_iff] at ha hb
  rcases ha with ⟨hia, rfl⟩; rcases hb with ⟨hib, rfl⟩
  have hlt : i < (xs.zip ys).length := by simp only [List.length_zip]; omega
  have hm := List.getElem_mem hlt
  simpa [List.getElem_zip] using hm

private theorem evalOwnPlace_rawPtr_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {pty : PolyTyDef}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok pty)
    (hptr : (∃ pointee, pty = .RawPtr pointee) ∨ (∃ pointee, pty = .DynMetadata pointee))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  rcases hptr with ⟨pointee, rfl⟩ | ⟨pointee, rfl⟩ <;>
  · unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%ptr, %hv, Hpts⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr ptr) rty'.ty) $$ Hpts
      iexists (.Ptr ptr); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iexists ptr; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
        · iexact Hv
      · iexists ptr; isplitr; · { ipureintro; exact hv }
        · iexact Hv
    · iintro ⟨%mv, Hpts, ⟨%ptr₁, ⟨%hv, %hmv⟩, _⟩, ⟨%ptr₂, %hv₂, _⟩⟩
      subst hmv; rw [hv] at hv₂; cases hv₂
      iexists ptr₁; isplitr; · { ipureintro; exact hv }
      · iexact Hpts

private theorem evalOwnPlace_empty_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok pty)
    (hempty : pty = .Never ∨ (∃ e, pty = .Slice e) ∨
      (∃ trId assoc isF isU, pty = .DynTrait trId assoc isF isU) ∨
      (∃ msg, pty = .Unsupported msg))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  rcases hempty with rfl | ⟨e, rfl⟩ | ⟨trId, assoc, isF, isU, rfl⟩ | ⟨msg, rfl⟩ <;>
  · have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
      conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]; dsimp only
      exact match_clean_val_place v hno hbot p _ _
    have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel = iprop(⌜False⌝) := by
      conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]; dsimp only
      exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
    have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel = iprop(⌜False⌝) := by
      intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
    rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse

private theorem evalOwnPlace_ptrMetadata_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {pointee : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.PtrMetadata pointee))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 64) := by
    conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]; dsimp only
    exact match_clean_val_place v hno hbot p _ _
  have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      iprop(∃ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 64) := by
    conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]; dsimp only
    exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
  have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 64 =
      concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel := by
    intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
  rw [hopl_eq, hona_eq]
  isplit
  · iintro ⟨%mv, Hpts, #Hc⟩
    iexists mv; isplitl [Hpts]; · iexact Hpts
    isplitr
    · rw [← hcon_eq mv]; iexact Hc
    · iexists mv; iexact Hc
  · iintro ⟨%mv, Hpts, Hc, _⟩
    iexists mv; isplitl [Hpts]; · iexact Hpts
    rw [hcon_eq mv]; iexact Hc

private theorem evalOwnPlace_pattern_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {base : PolyTyId} {pred : Option PrimPattern}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Pattern base pred))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | aliasFuel' + 1 =>
         iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
           concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (aliasFuel' + 1) ∗
           evalOwnNoAddr κ Φ (.poly base tyApps cArgs trArgs) γt v aliasFuel')) := by
    conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    exact match_clean_val_place v hno hbot p _ _
  have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | aliasFuel' + 1 => evalOwnNoAddr κ Φ (.poly base tyApps cArgs trArgs) γt v aliasFuel') := by
    conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    apply Eq.trans
    · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
    cases aliasFuel <;> dsimp only
  rw [hopl_eq, hona_eq]
  cases aliasFuel with
  | zero =>
    have hcon0 : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 0 = iprop(⌜False⌝) := by
      intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
    simp only [hcon0]; exact hfalse
  | succ af' => exact BIBase.BiEntails.rfl

private theorem evalOwnPlace_prim_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok pty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat)
    (hprim : match pty with
      | .Ref _ _ | .Box _ _ | .Array _ _ | .TypeVar _ _ | .TraitType _ _ _ _ _ | .Adt _ _ _ _ => False
      | _ => True) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  cases pty with
  | Ref _ _ | Box _ _ | Array _ _ | TypeVar _ _ | TraitType _ _ _ _ _ | Adt _ _ _ _ => exact False.elim hprim
  | Int it =>
    unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%n, %hv, Hpts⟩
      iexists (.Int n); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists n; ipureintro; exact ⟨hv.1, rfl, hv.2⟩ }
      · iexists n; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%n₁, %hv₁⟩, ⟨%n₂, %hv₂⟩⟩
      rcases hv₁ with ⟨hv1, rfl, hrep⟩
      rw [hv1] at hv₂; cases hv₂.1
      iexists n₁; isplitr; · { ipureintro; exact ⟨hv1, hrep⟩ }
      · iexact Hpts
  | Bool =>
    unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%b, %hv, Hpts⟩
      iexists (.Bool b); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists b; ipureintro; exact ⟨hv, rfl⟩ }
      · iexists b; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%b₁, %hv₁⟩, ⟨%b₂, %hv₂⟩⟩
      rw [hv₁.1] at hv₂; cases hv₂; rw [hv₁.2]
      iexists b₁; isplitr; · { ipureintro; exact hv₁.1 }
      · iexact Hpts
  | Char =>
    unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%c, %hv, Hpts⟩
      iexists (.Int (Int.ofNat c.toNat)); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists c; ipureintro; exact ⟨hv.1, rfl, hv.2⟩ }
      · iexists c; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%c₁, %hv₁⟩, ⟨%c₂, %hv₂⟩⟩
      rcases hv₁ with ⟨hv1, rfl, hrep⟩
      rw [hv1] at hv₂; cases hv₂.1
      iexists c₁; isplitr; · { ipureintro; exact ⟨hv1, hrep⟩ }
      · iexact Hpts
  | RawByte =>
    unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%b, %hv, Hpts⟩
      iexists (.Union [[b]]); isplitl [Hpts]; · iexact Hpts
      isplitr; · { iexists b; ipureintro; exact ⟨hv, rfl⟩ }
      · iexists b; ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%b₁, %hv₁⟩, ⟨%b₂, %hv₂⟩⟩
      rw [hv₁.1] at hv₂; cases hv₂; rw [hv₁.2]
      iexists b₁; isplitr; · { ipureintro; exact hv₁.1 }
      · iexact Hpts
  | FnDef =>
    unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%hv, Hpts⟩
      iexists (.Tuple []); isplitl [Hpts]; · iexact Hpts
      isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
      · ipureintro; exact hv
    · iintro ⟨%mv, Hpts, ⟨%hv, %hmv⟩, _⟩
      subst hmv; isplitr; · { ipureintro; exact hv }
      · iexact Hpts
  | FnPtr =>
    unfold evalOwnPlace evalOwnNoAddr concretizesApp
    rw [hres_f, hlist, htrs, hget_p]; dsimp only
    clean_outer_loan hno hbot; clean_outer_loan hno hbot
    isplit
    · iintro ⟨%ptr, %hv, Hpts⟩
      ihave ⟨Hpts, #Hv⟩ := (live_place_pts_extract_valid pc.env p (.own 1) (.Ptr (ptr.widen none)) rty'.ty) $$ Hpts
      iexists (.Ptr (ptr.widen none)); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iexists ptr; isplitr; · { ipureintro; exact ⟨hv, rfl⟩ }
        · iexact Hv
      · iexists ptr; isplitr; · { ipureintro; exact hv }
        · iexact Hv
    · iintro ⟨%mv, Hpts, ⟨%ptr₁, ⟨%hv, %hmv⟩, _⟩, ⟨%ptr₂, %hv₂, _⟩⟩
      subst hmv; rw [hv] at hv₂; cases hv₂
      iexists ptr₁; isplitr; · { ipureintro; exact hv }
      · iexact Hpts
  | RawPtr pointee =>
    exact evalOwnPlace_rawPtr_iff_ownVal κ Φ hres_f hlist htrs hget_p (Or.inl ⟨pointee, rfl⟩) γt p v hno hbot aliasFuel
  | DynMetadata pointee =>
    exact evalOwnPlace_rawPtr_iff_ownVal κ Φ hres_f hlist htrs hget_p (Or.inr ⟨pointee, rfl⟩) γt p v hno hbot aliasFuel
  | Never =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ hres_f hlist htrs hget_p (Or.inl rfl) γt p v hno hbot aliasFuel
  | Slice e =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ hres_f hlist htrs hget_p (Or.inr (Or.inl ⟨e, rfl⟩)) γt p v hno hbot aliasFuel
  | DynTrait trId assoc isF isU =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ hres_f hlist htrs hget_p
      (Or.inr (Or.inr (Or.inl ⟨trId, assoc, isF, isU, rfl⟩))) γt p v hno hbot aliasFuel
  | Unsupported msg =>
    exact evalOwnPlace_empty_iff_ownVal κ Φ hres_f hlist htrs hget_p
      (Or.inr (Or.inr (Or.inr ⟨msg, rfl⟩))) γt p v hno hbot aliasFuel
  | PtrMetadata _ =>
    exact evalOwnPlace_ptrMetadata_iff_ownVal κ Φ hres_f hlist htrs hget_p γt p v hno hbot aliasFuel
  | Pattern _ _ =>
    exact evalOwnPlace_pattern_iff_ownVal κ Φ hres_f hlist htrs hget_p γt p v hno hbot aliasFuel

private theorem evalOwnPlace_array_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    {rElem : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (hr_ty : rty'.ty = rElem.ty.Array mCount)
    (hlay_elem : rElem.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : Ty.Wf T pc.env.prog (rElem.ty.Array mCount))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat)
    (hstep_elem : ∀ vs, v = .array vs → ∀ k w, w ∈ vs →
      evalOwnPlace κ Φ (.poly elem tyApps cArgs trArgs) γt (placeOffset p ⟨k * elemSz.raw⟩) w 64 ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) mv rElem.ty ∗
          concretizesApp κ (.poly elem tyApps cArgs trArgs) w mv 64 ∗
          evalOwnNoAddr κ Φ (.poly elem tyApps cArgs trArgs) γt w 64)) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv (rElem.ty.Array mCount) ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  have hopl_eq := evalOwnPlace_array_eq κ Φ hres_f hlist htrs hget_p γt p v aliasFuel hno hbot
  have hona_eq := evalOwnNoAddr_array_eq κ Φ hres_f hlist htrs hget_p γt v aliasFuel hno hbot
  have hcon_eq := concretizesApp_array_eq κ hres_f hlist htrs hget_p v
  rw [hopl_eq, hona_eq]; simp only [hcon_eq _ aliasFuel]
  rw [hr_ty]
  cases v with
  | array vs =>
    dsimp only
    rw [hlay_elem]
    by_cases hlen : vs.length = mCount.toNat
    · have h_if : (vs.length == mCount.toNat) = true := beq_iff_eq.mpr hlen
      rw [h_if]; simp only [↓reduceIte]
      have har_iff := evalOwnPlaceArrayElems_iff_ownVal κ Φ (.poly elem tyApps cArgs trArgs)
        rElem.ty p elemSz 0 γt vs (hstep_elem vs rfl)
      have hsplit := fun mvs => live_place_pts_array_split (GF := GF) pc.env p (.own 1)
        mvs rElem.ty mCount elemSz elemAl hwf_arr hlay_elem
      isplit
      · iintro ⟨%id, %off, #Hm, Har⟩
        ihave Har' := har_iff.mp $$ Har
        icases Har' with ⟨%mvs, %hmvs, Hpts_e, Hc, Hna⟩
        ihave Hpts := (hsplit mvs).mpr $$ [Hm Hpts_e]
        · iexists id, off; isplitr; · iexact Hm
          isplitr; · { ipureintro; omega }
          · simp only [Nat.zero_add]; iexact Hpts_e
        iexists (.Tuple mvs); isplitl [Hpts]; · iexact Hpts
        isplitr [Hna]
        · isplitr; · { ipureintro; exact ⟨hlen, hmvs⟩ }
          · iexact Hc
        · isplitr; · { ipureintro; exact hlen }
          · iexact Hna
      · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
        cases mv with
        | Tuple mvs =>
          icases Hc with ⟨⟨_, %hmvs⟩, Hc⟩
          ihave Har := (hsplit mvs).mp $$ Hpts
          icases Har with ⟨%id, %off, #Hm, _, Hpts_e⟩
          iexists id, off; isplitr; · iexact Hm
          iapply har_iff.mpr
          iexists mvs; isplitr; · { ipureintro; exact hmvs }
          isplitl [Hpts_e]; · simp only [Nat.zero_add]; iexact Hpts_e
          · iframe Hc Hna
        | _ => icases Hc with %hf; cases hf
    · have hbf : (vs.length == mCount.toNat) = false := beq_false_of_ne hlen
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, Hc, %hf, _⟩; exact False.elim (hlen hf)
  | _ => dsimp only; exact hfalse

private theorem evalOwnPlace_adt_alias_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId}
    (hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hkind : adt.kind = .Alias inner)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (aliasFuel : Nat)
    (hrec : ∀ af', aliasFuel = af' + 1 →
      let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      evalOwnPlace κ Φ (.poly inner subApps mConsts' subTrArgs) γt p v af' ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
          concretizesApp κ (.poly inner subApps mConsts' subTrArgs) v mv af' ∗
          evalOwnNoAddr κ Φ (.poly inner subApps mConsts' subTrArgs) γt v af')) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel ∗
        evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | af' + 1 => evalOwnPlace κ Φ (.poly inner subApps mConsts' subTrArgs) γt p v af') := by
    conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    refine (match_clean_val_place v hno hbot p _ _).trans ?_
    rw [hadt, hct]; dsimp only; rw [hkind]
    cases aliasFuel <;> dsimp only
  have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | af' + 1 => evalOwnNoAddr κ Φ (.poly inner subApps mConsts' subTrArgs) γt v af') := by
    conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
    dsimp only
    apply Eq.trans
    · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
    rw [hadt, hct]; dsimp only; rw [hkind]
    cases aliasFuel <;> dsimp only
  have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
      (match aliasFuel with
       | 0 => iprop(⌜False⌝)
       | af' + 1 => concretizesApp κ (.poly inner subApps mConsts' subTrArgs) v mv af') := by
    intro mv
    conv => lhs; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
    dsimp only; rw [hadt]
    split
    · rename_i adt' mConsts'' rTraits'' hadt' hct'
      cases hadt'
      change resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts'', rTraits'') at hct'
      rw [hct] at hct'; cases hct'
      rw [hkind]; dsimp only
      cases aliasFuel <;> dsimp only
    · rename_i hne_ct
      exfalso; apply hne_ct adt mConsts' rTraits' rfl
      change resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits')
      exact hct
  rw [hopl_eq, hona_eq]; simp only [hcon_eq]
  cases aliasFuel with
  | zero => exact hfalse
  | succ af' => exact hrec af' rfl

private theorem evalOwnPlace_rec_ownPlace_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (hΦ : ∀ (t : TyApp) (rty : ResolvedTy),
      TyApp.TraitRefsWf T pc.env.prog t →
      TyApp.resolve? T pc κ t true 64 = .ok rty →
      ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesApp κ t v mv 64 ∗
            (Φ t).ownNoAddr γt v))
    (t : TyApp) (rty : ResolvedTy)
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hres : TyApp.resolve? T pc κ t true 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true) (aliasFuel : Nat) :
    evalOwnPlace κ Φ t γt p v aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesApp κ t v mv aliasFuel ∗
        evalOwnNoAddr κ Φ t γt v aliasFuel) := by
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗ ⌜False⌝ ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, %hf, _⟩; cases hf
  cases ht_eq : t with
  | base i =>
    rw [ht_eq] at htr hres
    unfold TyApp.resolve? at hres
    unfold evalOwnPlace concretizesApp evalOwnNoAddr
    cases hget : κ.tyArgs[i]? with
    | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      rw [hget] at hres; dsimp only at hres
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure, Except.ok.injEq] at hres
      subst hres
      exact I.ownPlace_iff_ownVal γt p v hno hbot huc
  | assoc c a =>
    rw [ht_eq] at htr hres
    unfold TyApp.resolve? at hres
    unfold evalOwnPlace concretizesApp evalOwnNoAddr
    cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      rw [hget] at hres; dsimp only at hres
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure, Except.ok.injEq] at hres
      subst hres
      exact I.ownPlace_iff_ownVal γt p v hno hbot huc
  | poly id tyApps cArgs trArgs =>
    rw [ht_eq] at htr hres
    cases hres_f : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ =>
      unfold evalOwnPlace concretizesApp evalOwnNoAddr
      rw [hres_f]; dsimp only; exact hfalse
    | ok rty' =>
      have hr_eq : rty' = rty := by
        have ht' := TyApp.resolve?_allowPo_mono pc κ hres_f
        rw [hres] at ht'; exact (Except.ok.inj ht').symm
      subst hr_eq
      have hres_f' := hres_f
      unfold TyApp.resolve? at hres_f'
      obtain ⟨rTys, hlist, hrest0⟩ := except_bind_ok_laws hres_f'
      obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_laws hrest0
      have hpoly' := hpoly
      unfold MiniRust.Poly.resolvePoly? at hpoly'
      obtain ⟨pty, hget_p, hrest⟩ := except_bind_ok_laws hpoly'
      have htr_poly := TyApp.traitRefsWf_poly.mp htr
      have hrTys_wf : ∀ r ∈ rTys, LLBC.Poly.ResolvedTyWf T pc.env.prog r :=
        TyApp.resolveList?_wf pc κ htr_poly.1 hlist
      have hrTrs_wf : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r :=
        TyApp.resolveTraitArgs?_wf pc κ htr_poly.2 htrs
      have hmonoWf : LLBC.Poly.MonoEnvWf T pc.env.prog
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
        ⟨hrTys_wf, hrTrs_wf⟩
      cases hpty : pty with
      | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _
      | Never | Slice _ | DynTrait _ _ _ _ | Unsupported _
      | PtrMetadata _ | Pattern _ _ =>
        rw [hpty] at hget_p
        exact evalOwnPlace_prim_iff_ownVal κ Φ hres_f hlist htrs hget_p γt p v hno hbot aliasFuel trivial
      | Ref mutbl inner =>
        rw [hpty] at hget_p
        exact evalOwnPlace_ref_iff_ownVal κ Φ hres_f hlist htrs hget_p γt p v hno hbot aliasFuel
      | Box inner alloc? =>
        rw [hpty] at hget_p
        exact evalOwnPlace_box_iff_ownVal κ Φ hres_f hlist htrs hget_p γt p v hno hbot aliasFuel
      | Array elem count =>
        rw [hpty] at hget_p hrest
        dsimp only at hrest
        obtain ⟨rElem, helem63, hrest1⟩ := except_bind_ok_laws hrest
        obtain ⟨mCount, _, hrest2⟩ := except_bind_ok_laws hrest1
        by_cases hneg : mCount < 0
        · simp [hneg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrest2
        · simp only [hneg, ↓reduceIte] at hrest2
          cases hl : Ty.layout? T (rElem.ty.Array mCount) with
          | none => rw [hl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
          | some lay =>
            rw [hl] at hrest2; dsimp only at hrest2
            cases hpl : rElem.pointee.layout with
            | Sized elemSz elemAl =>
              rw [hpl] at hrest2; dsimp only at hrest2
              cases huc_r : rElem.pointee.unsafe_cells with
              | Sized _ =>
                rw [huc_r] at hrest2
                simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest2
                have hr_ty : rty'.ty = rElem.ty.Array mCount := by rw [← hrest2]
                have htr_elem : TyApp.TraitRefsWf T pc.env.prog (.poly elem tyApps cArgs trArgs) := by
                  rw [TyApp.traitRefsWf_poly]; exact htr_poly
                have helem_res : TyApp.resolve? T pc κ (.poly elem tyApps cArgs trArgs) false 64 = .ok rElem := by
                  unfold TyApp.resolve?; rw [hlist]; dsimp only [bind, Except.bind]
                  rw [htrs]; exact hFuel.up63 helem63
                have helem_res_t : TyApp.resolve? T pc κ (.poly elem tyApps cArgs trArgs) true 64 = .ok rElem :=
                  TyApp.resolve?_allowPo_mono pc κ helem_res
                have hlay_elem : rElem.ty.layout? T = some (.Sized elemSz elemAl) := by
                  have hwf_e := TyApp.resolve?_wf pc κ htr_elem helem_res
                  rw [← hpl]; exact hwf_e.2
                have hwf_arr : Ty.Wf T pc.env.prog (rElem.ty.Array mCount) := by
                  rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).1
                refine evalOwnPlace_array_iff_ownVal κ Φ hres_f hlist htrs hget_p hr_ty hlay_elem hwf_arr
                  γt p v hno hbot aliasFuel ?_
                intro vs hv_eq k w hw
                have hlt : sizeOf w < sizeOf v := by
                  rw [hv_eq]
                  have hm := List.sizeOf_lt_of_mem hw
                  simp only [LLBCVal.array.sizeOf_spec]; omega
                have hno_vs : vs.any LLBCVal.hasOuterLoan = false := by
                  rw [hv_eq] at hno; simpa using hno
                have hbot_vs : vs.all LLBCVal.hasNoBot = true := by
                  rw [hv_eq] at hbot; simpa using hbot
                have huc_vs : vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
                  rw [hv_eq] at huc
                  unfold LLBCVal.hasNoOuterUnsafeCell at huc
                  exact all_hasNoOuterUnsafeCell_of_attach huc
                exact evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                  (.poly elem tyApps cArgs trArgs) rElem htr_elem helem_res_t γt
                  (placeOffset p ⟨k * elemSz.raw⟩) w
                  (hasOuterLoan_mem_of_list hw hno_vs)
                  (hasNoBot_mem_of_list hw hbot_vs)
                  (hasNoOuterUnsafeCell_mem_of_list hw huc_vs) 64
              | _ => rw [huc_r] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | _ => rw [hpl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      | TypeVar depth vid =>
        rw [hpty] at hget_p hrest
        dsimp only at hrest
        have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel =
            (if depth == 0 then
              match tyApps[vid]? with
              | some a => evalOwnPlace κ Φ a γt p v aliasFuel
              | none => iprop(⌜False⌝)
             else iprop(⌜False⌝)) := by
          conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
          dsimp only
          apply Eq.trans
          · exact match_clean_val_place v hno hbot p _ _
          by_cases hd : depth = 0
          · simp only [hd, beq_self_eq_true, ↓reduceIte]; cases tyApps[vid]? <;> rfl
          · simp [hd]
        have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel =
            (if depth == 0 then
              match tyApps[vid]? with
              | some a => evalOwnNoAddr κ Φ a γt v aliasFuel
              | none => iprop(⌜False⌝)
             else iprop(⌜False⌝)) := by
          conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
          dsimp only
          apply Eq.trans
          · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
          by_cases hd : depth = 0
          · simp only [hd, beq_self_eq_true, ↓reduceIte]; cases tyApps[vid]? <;> rfl
          · simp [hd]
        have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
            (if depth == 0 then
              match tyApps[vid]? with
              | some a => concretizesApp κ a v mv aliasFuel
              | none => iprop(⌜False⌝)
             else iprop(⌜False⌝)) := by
          intro mv
          conv => lhs; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
          dsimp only
          by_cases hd : depth = 0
          · simp only [hd, beq_self_eq_true, ↓reduceIte]; cases tyApps[vid]? <;> rfl
          · simp [hd]
        rw [hopl_eq, hona_eq]; simp only [hcon_eq]
        by_cases hd : depth = 0
        · subst hd
          simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at hrest ⊢
          cases harg : tyApps[vid]? with
          | none =>
            have hlen_r := resolveList?_length_laws κ tyApps true 64 rTys hlist
            have hrn : rTys[vid]? = none :=
              List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp harg; omega)
            rw [hrn] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some a =>
            have _hlt : sizeOf a < sizeOf t := by
              have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [ht_eq]; simp only [TyApp.poly.sizeOf_spec]; omega
            simp only
            cases hgetR : rTys[vid]? with
            | none => rw [hgetR] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
            | some r0 =>
              rw [hgetR] at hrest; dsimp only at hrest
              split at hrest
              · simp [Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at hrest
              · rename_i hnotpo
                simp only [Bool.not_false, Bool.and_true, Bool.not_eq_true] at hnotpo
                simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest
                cases hrest
                have hatrue : TyApp.resolve? T pc κ a true 64 = .ok rty' :=
                  resolveList?_zip_mem_resolve? κ tyApps rTys hlist a rty'
                    (mem_zip_of_getElem?_laws tyApps rTys vid a rty' harg hgetR)
                have htr_a : TyApp.TraitRefsWf T pc.env.prog a :=
                  htr_poly.1 a (List.mem_of_getElem? harg)
                exact evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ a rty' htr_a hatrue
                  γt p v hno hbot huc aliasFuel
        · have hne_d : (depth == 0) = false := by simp [hd]
          simp only [hne_d, Bool.false_eq_true, ↓reduceIte]
          exact hfalse
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        rw [hpty] at hget_p
        cases aliasFuel with
        | zero =>
          have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v 0 = iprop(⌜False⌝) := by
            conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
            dsimp only; exact match_clean_val_place v hno hbot p _ _
          have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v 0 = iprop(⌜False⌝) := by
            conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
            dsimp only; exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
          have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 0 = iprop(⌜False⌝) := by
            intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
          rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse
        | succ af' =>
          have hlt_af : af' < af' + 1 := Nat.lt_succ_self af'
          cases hresTT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
              trId assocId extraTys extraConsts extraTrs with
          | none =>
            have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v (af' + 1) =
                (if isPureScalarTy rty'.ty then
                  iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty'.ty ∗
                    concretizesResolvedTy T pc rty'.ty v mv)
                 else iprop(⌜False⌝)) := by
              conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_place v hno hbot p _ _).trans ?_
              rw [hresTT]
            have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v (af' + 1) =
                (if isPureScalarTy rty'.ty then
                  iprop(∃ mv, concretizesResolvedTy T pc rty'.ty v mv)
                 else iprop(⌜False⌝)) := by
              conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _).trans ?_
              rw [hresTT]
            have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (af' + 1) =
                (if isPureScalarTy rty'.ty then concretizesResolvedTy T pc rty'.ty v mv
                 else iprop(⌜False⌝)) := by
              intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
              dsimp only; rw [hresTT]
            rw [hopl_eq, hona_eq]; simp only [hcon_eq]
            by_cases hpure : isPureScalarTy rty'.ty = true
            · simp only [hpure, ↓reduceIte]
              isplit
              · iintro ⟨%mv, Hpts, #Hc⟩
                iexists mv; isplitl [Hpts]; · iexact Hpts
                isplitr; · iexact Hc
                · iexists mv; iexact Hc
              · iintro ⟨%mv, Hpts, Hc, _⟩
                iexists mv; iframe Hpts Hc
            · have hpure_f : isPureScalarTy rty'.ty = false := Bool.eq_false_iff.mpr hpure
              simp only [hpure_f, Bool.false_eq_true, ↓reduceIte]
              exact hfalse
          | some a =>
            have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v (af' + 1) =
                iprop(⌜TyApp.resolve? T pc κ a false 64 = .ok rty'⌝ ∗
                  evalOwnPlace κ Φ a γt p v af') := by
              conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_place v hno hbot p _ _).trans ?_
              rw [hresTT]
            have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v (af' + 1) =
                iprop(⌜TyApp.resolve? T pc κ a false 64 = .ok rty'⌝ ∗
                  evalOwnNoAddr κ Φ a γt v af') := by
              conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              refine (match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _).trans ?_
              rw [hresTT]
            have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (af' + 1) =
                iprop(⌜TyApp.resolve? T pc κ a false 64 = .ok rty'⌝ ∗
                  concretizesApp κ a v mv af') := by
              intro mv; conv => lhs; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]
              dsimp only; rw [hresTT]
            rw [hopl_eq, hona_eq]; simp only [hcon_eq]
            have htr_a : TyApp.TraitRefsWf T pc.env.prog a :=
              resolveTraitTypeApp?_traitRefsWf pc hrTys_wf hrTrs_wf htr_poly.1 htr_poly.2 hresTT
            isplit
            · iintro ⟨%ha, Hopl⟩
              have ha_t := TyApp.resolve?_allowPo_mono pc κ ha
              have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ a rty' htr_a ha_t
                γt p v hno hbot huc af'
              ihave ⟨%mv, Hpts, Hc, Hna⟩ := ih.mp $$ Hopl
              iexists mv; isplitl [Hpts]; · iexact Hpts
              isplitl [Hc]
              · isplitr; · { ipureintro; exact ha }; iexact Hc
              · isplitr; · { ipureintro; exact ha }; iexact Hna
            · iintro ⟨%mv, Hpts, ⟨%ha, Hc⟩, ⟨_, Hna⟩⟩
              have ha_t := TyApp.resolve?_allowPo_mono pc κ ha
              have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ a rty' htr_a ha_t
                γt p v hno hbot huc af'
              isplitr; · { ipureintro; exact ha }
              iapply ih.mpr
              iexists mv; iframe Hpts Hc Hna
      | Adt declId tArgs cArgs' trArgs' =>
        rw [hpty] at hget_p hrest
        cases hadt : findAdt? pc.bundle declId with
        | error _ =>
          have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
            conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
            dsimp only
            apply Eq.trans
            · exact match_clean_val_place v hno hbot p _ _
            rw [hadt]
          have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel = iprop(⌜False⌝) := by
            conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
            dsimp only
            apply Eq.trans
            · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
            rw [hadt]
          have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel = iprop(⌜False⌝) := by
            intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]; dsimp only
            rw [hadt]
          rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse
        | ok adt =>
          cases hct : resolveConstsAndTraitsLocal T pc.bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
          | error _ =>
            have hopl_eq : evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
              conv => lhs; unfold evalOwnPlace; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              apply Eq.trans
              · exact match_clean_val_place v hno hbot p _ _
              rw [hadt, hct]
            have hona_eq : evalOwnNoAddr κ Φ (.poly id tyApps cArgs trArgs) γt v aliasFuel = iprop(⌜False⌝) := by
              conv => lhs; unfold evalOwnNoAddr; rw [hres_f, hlist, htrs, hget_p]
              dsimp only
              apply Eq.trans
              · exact match_clean_val_noAddr v hno hbot (iprop(⌜False⌝) : IProp GF) _
              rw [hadt, hct]
            have hcon_eq : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel = iprop(⌜False⌝) := by
              intro mv; unfold concretizesApp; rw [hres_f, hlist, htrs, hget_p]; dsimp only
              rw [hadt]
              split
              · rename_i adt' mConsts'' rTraits'' hadt' hct'
                cases hadt'
                change resolveConstsAndTraitsLocal T pc.bundle
                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
                  .ok (mConsts'', rTraits'') at hct'
                rw [hct] at hct'; cases hct'
              · rfl
            rw [hopl_eq, hona_eq]; simp only [hcon_eq]; exact hfalse
          | ok cr =>
            rcases cr with ⟨mConsts', rTraits'⟩
            let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
            let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
            have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s := by
              intro s hs; simp only [subApps, List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; exact htr
            have htr_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr :=
              resolveConstsAndTraitsLocal_traitsWf _ hmonoWf cArgs' trArgs' mConsts' rTraits' hct
            have htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta :=
              buildTraitArgs_traitRefsWf htr_poly.1 htr_poly.2 htr_rt
            have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
              resolveTraitArgs?_buildTraitArgs κ htrs hct
            cases hkind : adt.kind with
            | Alias inner =>
              refine evalOwnPlace_adt_alias_iff_ownVal κ Φ hres_f hlist htrs hget_p hadt hct hkind
                γt p v hno hbot aliasFuel ?_
              intro af' haf_eq
              have hlt_af : af' < aliasFuel := by omega
              dsimp only at hrest
              obtain ⟨adt'', hadt'', hrest1⟩ := except_bind_ok_laws hrest
              have hadtEq : adt'' = adt := by rw [hadt] at hadt''; exact (Except.ok.inj hadt'').symm
              cases hadtEq
              obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_laws hrest1
              obtain ⟨mConsts63, hmC, hrest3⟩ := except_bind_ok_laws hrest2
              obtain ⟨rTraits63, hforTr, hrest4⟩ := except_bind_ok_laws hrest3
              rw [hkind] at hrest4; dsimp only at hrest4
              have hct63 : resolveConstsAndTraitsLocal T pc.bundle
                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
                  .ok (mConsts63, rTraits63) := by
                unfold resolveConstsAndTraitsLocal resolveConstsAndTraits
                simp only [bind, Except.bind, Pure.pure, Except.pure] at hmC hforTr ⊢
                rw [hmC]; dsimp only; rw [hforTr]
              rw [hct] at hct63; cases hct63
              obtain ⟨rSub, hsubEq, hsubList⟩ := forIn_zipIdx_to_resolveList_laws hFuel κ hlist htrs adt tArgs 0 [] rTys63 hforT
              simp only [List.nil_append] at hsubEq; subst hsubEq
              have hinner_f : TyApp.resolve? T pc κ (.poly inner subApps mConsts' subTrArgs) false 64 = .ok rty' := by
                unfold TyApp.resolve?; rw [hsubList]; dsimp only [bind, Except.bind]
                rw [hsubTrs]; exact hFuel.up63 hrest4
              have hinner_t := TyApp.resolve?_allowPo_mono pc κ hinner_f
              have htr_inner : TyApp.TraitRefsWf T pc.env.prog (.poly inner subApps mConsts' subTrArgs) := by
                rw [TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
              exact evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                (.poly inner subApps mConsts' subTrArgs) rty' htr_inner hinner_t
                γt p v hno hbot huc af'
            | _ =>
              have hna : ∀ inner, adt.kind ≠ .Alias inner := by
                intro inner hk; rw [hkind] at hk; cases hk
              refine evalOwnPlace_adt_nonAlias_iff_ownVal hFuel hSemWf κ Φ hΦ
                htr hres_f hlist htrs hget_p hpoly hadt hct hna γt p v hno hbot huc aliasFuel ?_ ?_
              · intro fields rTys63 rFields sizedFields head vs hbox_f huc_f hkind_s
                  hsub_list hmap hr_ty hv_eq hlen_sf_rf hfield_tys hlen_f
                let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                refine evalOwnPlaceFieldList_iff_ownVal κ Φ fieldApps p sizedFields γt vs ?_
                intro i hi1 hi2 hi3
                have hi_f : i < fields.length := by simpa [fieldApps] using hi1
                have hi_r : i < rFields.length := by omega
                have hfa_i : fieldApps[i]'hi1 = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by
                  simp [fieldApps]
                have hm_res := mapM_resolvePoly_getElem
                  { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields hmap
                have hsf_eq : (sizedFields[i]'hi2).2 = (rFields[i]'hi_r).ty := hfield_tys i hi_r hi2
                have hres_fi : TyApp.resolve? T pc κ (fieldApps[i]'hi1) false 64 = .ok (rFields[i]'hi_r) := by
                  rw [hfa_i]; unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                  rw [hsubTrs]; exact hm_res.2 i hi_f hi_r
                have hres_fi_t := TyApp.resolve?_allowPo_mono pc κ hres_fi
                have htr_fi : TyApp.TraitRefsWf T pc.env.prog (fieldApps[i]'hi1) := by
                  rw [hfa_i, TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
                have hlt : sizeOf (vs[i]'hi3) < sizeOf v := by
                  rw [hv_eq]
                  have hm := List.sizeOf_lt_of_mem (List.getElem_mem hi3)
                  simp only [LLBCVal.tuple.sizeOf_spec]; omega
                have hno_vs : vs.any LLBCVal.hasOuterLoan = false := by
                  rw [hv_eq] at hno; simpa using hno
                have hbot_vs : vs.all LLBCVal.hasNoBot = true := by
                  rw [hv_eq] at hbot; simpa using hbot
                have huc_vs : vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
                  rw [hv_eq] at huc
                  unfold LLBCVal.hasNoOuterUnsafeCell at huc
                  exact all_hasNoOuterUnsafeCell_of_attach huc
                have hw_m := List.getElem_mem hi3
                have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                  (fieldApps[i]'hi1) (rFields[i]'hi_r) htr_fi hres_fi_t γt
                  (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3)
                  (hasOuterLoan_mem_of_list hw_m hno_vs)
                  (hasNoBot_mem_of_list hw_m hbot_vs)
                  (hasNoOuterUnsafeCell_mem_of_list hw_m huc_vs) 64
                rw [hsf_eq]; exact ih
              · intro variants rTys63 vmap dt disc size align d vs vn vd vFields
                  var vSized vHead rFs hbox_f huc_f hkind_e hsub_list hr_ty hv_eq
                  hvf hvg hvt hmap_rFs hlen_vs_rf hfield_tys hlen_vf
                let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                refine evalOwnPlaceFieldList_iff_ownVal κ Φ vFieldApps p vSized γt vs ?_
                intro i hi1 hi2 hi3
                have hi_f : i < vFields.length := by simpa [vFieldApps] using hi1
                have hi_r : i < rFs.length := by omega
                have hfa_i : vFieldApps[i]'hi1 = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by
                  simp [vFieldApps]
                have hm_res := mapM_resolvePoly_getElem
                  { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } vFields rFs hmap_rFs
                have hsf_eq : (vSized[i]'hi2).2 = (rFs[i]'hi_r).ty := hfield_tys i hi_r hi2
                have hres_fi : TyApp.resolve? T pc κ (vFieldApps[i]'hi1) false 64 = .ok (rFs[i]'hi_r) := by
                  rw [hfa_i]; unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]
                  rw [hsubTrs]; exact hm_res.2 i hi_f hi_r
                have hres_fi_t := TyApp.resolve?_allowPo_mono pc κ hres_fi
                have htr_fi : TyApp.TraitRefsWf T pc.env.prog (vFieldApps[i]'hi1) := by
                  rw [hfa_i, TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
                have hlt : sizeOf (vs[i]'hi3) < sizeOf v := by
                  rw [hv_eq]
                  have hm := List.sizeOf_lt_of_mem (List.getElem_mem hi3)
                  simp only [LLBCVal.variant.sizeOf_spec]; omega
                have hno_vs : vs.any LLBCVal.hasOuterLoan = false := by
                  rw [hv_eq] at hno; simpa using hno
                have hbot_vs : vs.all LLBCVal.hasNoBot = true := by
                  rw [hv_eq] at hbot; simpa using hbot
                have huc_vs : vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
                  rw [hv_eq] at huc
                  unfold LLBCVal.hasNoOuterUnsafeCell at huc
                  exact all_hasNoOuterUnsafeCell_of_attach huc
                have hw_m := List.getElem_mem hi3
                have ih := evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ
                  (vFieldApps[i]'hi1) (rFs[i]'hi_r) htr_fi hres_fi_t γt
                  (placeOffset p (vSized[i]'hi2).1) (vs[i]'hi3)
                  (hasOuterLoan_mem_of_list hw_m hno_vs)
                  (hasNoBot_mem_of_list hw_m hbot_vs)
                  (hasNoOuterUnsafeCell_mem_of_list hw_m huc_vs) 64
                rw [hsf_eq]; exact ih
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; exact hlt)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

private theorem limitPreserving_ownPlace_iff_ownVal
    (κ : InstCtx T GF pc sem) :
    LimitPreserving (fun (Φ : TyApp → SemTyPreds GF) =>
      ∀ (t : TyApp) (rty : ResolvedTy),
        TyApp.TraitRefsWf T pc.env.prog t →
        TyApp.resolve? T pc κ t true 64 = .ok rty →
        ∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
          v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ t v mv 64 ∗
              (Φ t).ownNoAddr γt v)) := by
  refine LimitPreserving.ext (P := fun (Φ : TyApp → SemTyPreds GF) =>
    ∀ (t : TyApp) (rty : ResolvedTy) (_ : TyApp.TraitRefsWf T pc.env.prog t)
      (_ : TyApp.resolve? T pc κ t true 64 = .ok rty)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (_ : v.hasOuterLoan = false) (_ : v.hasNoBot = true) (_ : v.hasNoOuterUnsafeCell = true),
      ((Φ t).ownPlace γt p v ⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv 64 ∗
          (Φ t).ownNoAddr γt v)) ∧
      (iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv 64 ∗
          (Φ t).ownNoAddr γt v) ⊢@{IProp GF}
        (Φ t).ownPlace γt p v)) ?_ ?_
  · intro Φ
    constructor
    · intro h t rty htr hres γt p v hno hbot huc
      exact ⟨(h t rty htr hres γt p v hno hbot huc).1, (h t rty htr hres γt p v hno hbot huc).2⟩
    · intro h t rty htr hres γt p v hno hbot huc
      exact ⟨(h t rty htr hres γt p v hno hbot huc).mp, (h t rty htr hres γt p v hno hbot huc).mpr⟩
  · refine LimitPreserving.forall _ fun t =>
      LimitPreserving.forall _ fun rty =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun γt =>
      LimitPreserving.forall _ fun p =>
      LimitPreserving.forall _ fun v =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ =>
      LimitPreserving.forall _ fun _ => ?_
    have hne1 : OFE.NonExpansive (fun (Φ : TyApp → SemTyPreds GF) => (Φ t).ownPlace γt p v) :=
      ⟨fun _ _ _ h => (SemTyPreds.dist_iff.mp (h t)).2.2.1 γt p v⟩
    have hne2 : OFE.NonExpansive (fun (Φ : TyApp → SemTyPreds GF) =>
        iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
          concretizesApp κ t v mv 64 ∗ (Φ t).ownNoAddr γt v)) :=
      ⟨fun _ _ _ h => exists_ne fun _ =>
        sep_ne.ne .rfl (sep_ne.ne .rfl ((SemTyPreds.dist_iff.mp (h t)).2.1 γt v))⟩
    haveI := hne1
    haveI := hne2
    exact LimitPreserving.and
      (BI.LimitPreserving.entails _ _)
      (BI.LimitPreserving.entails _ _)

theorem evalTyAppPreds_ownPlace_iff_ownVal_allowPo
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hres : TyApp.resolve? T pc κ t true 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true) :
    (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesApp κ t v mv 64 ∗
        (evalTyAppPreds κ t).ownNoAddr γt v) := by
  have hall : ∀ (t : TyApp) (rty : ResolvedTy),
      TyApp.TraitRefsWf T pc.env.prog t →
      TyApp.resolve? T pc κ t true 64 = .ok rty →
      ∀ (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            concretizesApp κ t v mv 64 ∗
            (evalTyAppPreds κ t).ownNoAddr γt v) := by
    refine OFE.ContractiveHom.fixpoint_ind (Function.toContractiveHom (evalStep κ))
      (fun Φ => ∀ (t : TyApp) (rty : ResolvedTy),
        TyApp.TraitRefsWf T pc.env.prog t →
        TyApp.resolve? T pc κ t true 64 = .ok rty →
        ∀ γt p v, v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (Φ t).ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesApp κ t v mv 64 ∗
              (Φ t).ownNoAddr γt v))
      (fun _ => default)
      (fun _ _ _ _ _ _ _ _ _ _ => by
        isplit
        · iintro H; iexfalso; iexact H
        · iintro ⟨%mv, _, _, H⟩; iexact H)
      (fun Φ hΦ t rty htr hres γt p v hno hbot huc =>
        evalOwnPlace_rec_ownPlace_iff_ownVal hFuel hSemWf κ Φ hΦ t rty htr hres γt p v hno hbot huc 64)
      (limitPreserving_ownPlace_iff_ownVal κ)
  exact hall t rty htr hres γt p v hno hbot huc

theorem evalTyAppPreds_ownPlace_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true) :
    (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesApp κ t v mv 64 ∗
        (evalTyAppPreds κ t).ownNoAddr γt v) :=
  evalTyAppPreds_ownPlace_iff_ownVal_allowPo hFuel hSemWf κ htr
    (TyApp.resolve?_allowPo_mono pc κ hres) γt p v hno hbot huc

theorem ownValPlace_iff_ownVal
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true) :
    ownValPlace κ γt p pty v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesPoly κ pty v mv ∗
        ownValNoAddr κ γt pty v) := by
  apply evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ
    (TyApp.traitRefsWf_ofPoly κ pty) _ γt p v hno hbot huc
  rw [TyApp.resolve?_ofPoly pc κ pty false 64]
  exact hres

end OwnPlaceIffOwnVal

end LLBC
