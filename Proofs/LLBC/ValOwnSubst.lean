import Proofs.LLBC.ValOwnSubstCore

/-!
# Polymorphic `CallWP`-Ready Substitution Corollaries (`LLBC/ValOwnSubst.lean`)

`TyApp.ofPoly_subst`, `ownValPlace_subst`, `ownValNoAddr_subst`, `shrValPlace_subst`,
`*_subst_of_aliasDepthLe`, and the `*_subst_of_noAlias` specializations, built on the
step-indexed transport in `ValOwnSubstCore.lean` and the depth bound in
`ValOwnSubstDepth.lean`.
-/
namespace LLBC

local stepindex Nat

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Polymorphic `CallWP`-Ready Corollaries -/

section CallWPCorollaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

theorem TyApp.ofPoly_subst {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (pty : PolyTyId) :
    (TyApp.ofPoly κ_callee pty).subst tySub cSub trSub assocSub =
      .poly pty tySub κ_callee.constArgs trSub := by
  unfold TyApp.ofPoly
  rw [TyApp.subst_poly]
  congr 1
  · apply List.ext_getElem
    · simp [htyLen]
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, TyApp.subst]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  · apply List.ext_getElem
    · simp [htrLen]
    · intro c h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, TyApp.substTraitArg_clause]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem ownValPlace_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), kArg ≤ af → af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownPlace
        γt p v := by
  unfold ownValPlace
  have heq := evalTyAppPreds_subst_ownPlace pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty htyPreds htrLen htr hassoc hassocPreds
    htrAssoc htrAssocPreds (TyApp.ofPoly κ_callee pty) γt p v
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

theorem ownValNoAddr_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), kArg ≤ af → af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (v : LLBCVal) :
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownNoAddr
        γt v := by
  unfold ownValNoAddr
  have heq := evalTyAppPreds_subst_ownNoAddr pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty htyPreds htrLen htr hassoc hassocPreds
    htrAssoc htrAssocPreds (TyApp.ofPoly κ_callee pty) γt v
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

theorem shrValPlace_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), kArg ≤ af → af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).shrPlace
        γt q p v := by
  unfold shrValPlace
  have heq := evalTyAppPreds_subst_shrPlace pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty htyPreds htrLen htr hassoc hassocPreds
    htrAssoc htrAssocPreds (TyApp.ofPoly κ_callee pty) γt q p v
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

private theorem aliasDepthLe_preds_lift
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (kArg structFuel : Nat) (hkArg : kArg ≤ 64)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyDepth : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    (∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af) ∧
    (∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), kArg ≤ af → af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True) := by
  refine ⟨?_, ?_⟩
  · intro i I a af hlo _ h1 h2
    rw [htyPreds i I a h1 h2,
      evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe κ_caller
        (htyDepth a (List.mem_of_getElem? h2)) af hkArg hlo]
  · intro c aid hc
    have hs := hassocPreds c aid hc
    cases ha : assocSub c aid with
    | none => rw [ha] at hs; exact hs
    | some a =>
      rw [ha] at hs
      obtain ⟨I, hI, hp⟩ := hs
      refine ⟨I, hI, fun af hlo _ => ?_⟩
      rw [hp, evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe κ_caller
        (hassocDepth c aid a hc ha) af hkArg hlo]

theorem evalTyAppPreds_subst_of_aliasDepthLe
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyDepth : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (t : TyApp)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    evalTyAppPreds κ_callee t =
      evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub) := by
  obtain ⟨hty', hassoc'⟩ := aliasDepthLe_preds_lift pc κ_caller κ_callee tySub trSub assocSub
    kArg structFuel (by omega) htyPreds htyDepth hassocPreds hassocDepth
  exact evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty hty' htrLen htr hassoc hassoc'
    htrAssoc htrAssocPreds t hbd hcov hconc hdepth

theorem ownValPlace_subst_of_aliasDepthLe
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyDepth : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownPlace
        γt p v := by
  obtain ⟨hty', hassoc'⟩ := aliasDepthLe_preds_lift pc κ_caller κ_callee tySub trSub assocSub
    kArg structFuel (by omega) htyPreds htyDepth hassocPreds hassocDepth
  exact ownValPlace_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty hty' htrLen htr hassoc hassoc'
    htrAssoc htrAssocPreds pty hdepth γt p v

theorem ownValNoAddr_subst_of_aliasDepthLe
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyDepth : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (v : LLBCVal) :
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownNoAddr
        γt v := by
  obtain ⟨hty', hassoc'⟩ := aliasDepthLe_preds_lift pc κ_caller κ_callee tySub trSub assocSub
    kArg structFuel (by omega) htyPreds htyDepth hassocPreds hassocDepth
  exact ownValNoAddr_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty hty' htrLen htr hassoc hassoc'
    htrAssoc htrAssocPreds pty hdepth γt v

theorem shrValPlace_subst_of_aliasDepthLe
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyDepth : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).shrPlace
        γt q p v := by
  obtain ⟨hty', hassoc'⟩ := aliasDepthLe_preds_lift pc κ_caller κ_callee tySub trSub assocSub
    kArg structFuel (by omega) htyPreds htyDepth hassocPreds hassocDepth
  exact shrValPlace_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    kCallee kArg structFuel hk htyLen hty hty' htrLen htr hassoc hassoc'
    htrAssoc htrAssocPreds pty hdepth γt q p v

/-- Alias-free (`kCallee = kArg = 0`) specialization of `evalTyAppPreds_subst_of_aliasDepthLe`.
    Note: `kCallee = 0` excludes callee signature types containing `.Pattern`, `.Alias`,
    `.TraitType`, or non-contractive custom ADTs (and `evalAliasDepthLe` excludes `Box`/`&mut`-
    recursive generic ADTs; see `TyApp.evalAliasDepthLe`). For `.Pattern`/`.Alias`/`.TraitType`
    or non-contractive ADTs, use `evalTyAppPreds_subst_of_aliasDepthLe` with `kCallee ≥ 1`. -/
theorem evalTyAppPreds_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (t : TyApp)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true) :
    evalTyAppPreds κ_callee t =
      evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub) :=
  evalTyAppPreds_subst_of_aliasDepthLe pc κ_caller κ_callee tySub cSub trSub assocSub
    0 0 64 (Nat.zero_le 64) htyLen hty htyPreds htyNoAlias htrLen htr hassoc hassocPreds
    hassocNoAlias
    (fun c ta aid hc hta => by
      have h1 := htrAssoc c ta aid hc hta
      cases ta with
      | clause _ => exact h1
      | concrete r assocTys =>
        dsimp only at h1 ⊢
        cases hm : (assocTys.find? (·.1 == aid)).map (·.2) with
        | none => simp only [hm] at h1 ⊢; exact h1
        | some a =>
          simp only [hm] at h1 ⊢
          exact ⟨h1.1, h1.2.1, fun nst v mv af _ hhi => h1.2.2 nst v mv af hhi⟩)
    (fun c ta aid hc hta => by
      have h1 := htrAssocPreds c ta aid hc hta
      cases ta with
      | clause _ => exact h1
      | concrete r assocTys =>
        dsimp only at h1 ⊢
        cases hm : (assocTys.find? (·.1 == aid)).map (·.2) with
        | none => simp only [hm] at h1 ⊢; exact h1
        | some a =>
          simp only [hm] at h1 ⊢
          exact ⟨fun nst γt v af _ hhi => h1.1 nst γt v af hhi,
            fun nst γt p v af _ hhi => h1.2.1 nst γt p v af hhi,
            fun nst γt q p v af _ hhi => h1.2.2 nst γt q p v af hhi⟩)
    t hbd hcov hconc hdepth

/-- Alias-free (`kCallee = kArg = 0`) specialization of `ownValPlace_subst_of_aliasDepthLe`.
    Excludes `.Pattern`, `.Alias`, `.TraitType`, and non-contractive custom ADTs at `kCallee = 0`
    (use `ownValPlace_subst_of_aliasDepthLe` with `kCallee ≥ 1` for those). -/
theorem ownValPlace_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownPlace
        γt p v := by
  unfold ownValPlace
  have heq := evalTyAppPreds_subst_of_noAlias pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty htyPreds htyNoAlias htrLen htr hassoc hassocPreds hassocNoAlias
    htrAssoc htrAssocPreds (TyApp.ofPoly κ_callee pty)
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  have heqP := BIBase.BiEntails.of_eq (congrArg (fun P => P.ownPlace γt p v) heq)
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heqP

/-- Alias-free (`kCallee = kArg = 0`) specialization of `ownValNoAddr_subst_of_aliasDepthLe`.
    Excludes `.Pattern`, `.Alias`, `.TraitType`, and non-contractive custom ADTs at `kCallee = 0`
    (use `ownValNoAddr_subst_of_aliasDepthLe` with `kCallee ≥ 1` for those). -/
theorem ownValNoAddr_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (v : LLBCVal) :
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownNoAddr
        γt v := by
  unfold ownValNoAddr
  have heq := evalTyAppPreds_subst_of_noAlias pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty htyPreds htyNoAlias htrLen htr hassoc hassocPreds hassocNoAlias
    htrAssoc htrAssocPreds (TyApp.ofPoly κ_callee pty)
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  have heqP := BIBase.BiEntails.of_eq (congrArg (fun P => P.ownNoAddr γt v) heq)
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heqP

/-- Alias-free (`kCallee = kArg = 0`) specialization of `shrValPlace_subst_of_aliasDepthLe`.
    Excludes `.Pattern`, `.Alias`, `.TraitType`, and non-contractive custom ADTs at `kCallee = 0`
    (use `shrValPlace_subst_of_aliasDepthLe` with `kCallee ≥ 1` for those). -/
theorem shrValPlace_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub,
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) 0
      (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).shrPlace
        γt q p v := by
  unfold shrValPlace
  have heq := evalTyAppPreds_subst_of_noAlias pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty htyPreds htyNoAlias htrLen htr hassoc hassocPreds hassocNoAlias
    htrAssoc htrAssocPreds (TyApp.ofPoly κ_callee pty)
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  have heqP := BIBase.BiEntails.of_eq (congrArg (fun P => P.shrPlace γt q p v) heq)
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heqP

end CallWPCorollaries

end LLBC
